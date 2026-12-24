/- The order of basic blocks chosen by CompCert backend/Linearizeaux.ml for
   ARM, as in LCC/Backend/Linearizeaux.lean. It is an untrusted heuristic:
   Linearize checks its result. Each traversal has a fuel computed from the
   size of the code. -/
import LCC.ARM.Linearize

namespace LCC.ARM
namespace Linearizeaux

/-- `Linearizeaux.IntSet`: a set of nodes.  The OCaml keys by
    `P.to_int pc`; `PTree` keyed by the positive itself is equivalent. -/
abbrev IntSet := PTree.t Unit

namespace IntSet
def empty : IntSet := PTree.empty Unit
def mem (pc : LTL.Node) (s : IntSet) : Bool := (PTree.get pc s).isSome
def add (pc : LTL.Node) (s : IntSet) : IntSet := PTree.set pc () s
end IntSet

/-! ## Join points -/

/-- State of `Linearizeaux.join_points`: the `reached` and `reached_twice`
    references. -/
structure JoinState : Type where
  reached : IntSet
  reached_twice : IntSet

/-- A finite bound for the worklist traversal used by `join_points`.  Each
    CFG node contributes one possible work item plus its outgoing edges; the
    extra factor also covers malformed blocks and repeated edge entries. -/
private def traversalFuel (f : LTL.Function) : Nat :=
  1 + 8 * (PTree.elements f.fn_code).foldl
    (fun n (_pc, b) => n + 1 + (LTL.successors_block b).length) 0

/-- Fuelled worklist form of `traverse`/`traverse_succs`.  The sets in
    `JoinState` make the order of worklist processing irrelevant to the
    resulting join-point set, while the explicit fuel makes termination
    kernel-checkable even for malformed cyclic input. -/
private def join_traverse_fuel : Nat → LTL.Function → List LTL.Node →
    JoinState → JoinState
  | 0, _, _, st => st
  | _fuel + 1, _, [], st => st
  | fuel + 1, f, pc :: work, st =>
      if IntSet.mem pc st.reached then
        if !IntSet.mem pc st.reached_twice then
          join_traverse_fuel fuel f work
            { st with reached_twice := IntSet.add pc st.reached_twice }
        else
          join_traverse_fuel fuel f work st
      else
        let st := { st with reached := IntSet.add pc st.reached }
        match PTree.get pc f.fn_code with
        | none => join_traverse_fuel fuel f work st
        | some b =>
            join_traverse_fuel fuel f
              (LTL.successors_block b ++ work) st

/-- `Linearizeaux.join_points`: reachable nodes with more than one
    predecessor. -/
def join_points (f : LTL.Function) : IntSet :=
  (join_traverse_fuel (traversalFuel f) f [f.fn_entrypoint]
    ⟨IntSet.empty, IntSet.empty⟩).reached_twice

/-! ## Basic blocks -/

/-- A block annotated with the minimum PC (as a natural) of its nodes. -/
abbrev Block := Nat × List LTL.Node

/-- State of `Linearizeaux.basic_blocks`: the `blocks` and `visited`
    references. -/
structure BlockState : Type where
  blocks : List Block
  visited : IntSet

/-- `end_block` inside `Linearizeaux.basic_blocks`: record the block just
    discovered (`blk` is kept in reverse order during construction). -/
def end_block (st : BlockState) (blk : List LTL.Node) (minpc : Nat) :
    BlockState :=
  { st with blocks := (minpc, blk.reverse) :: st.blocks }

/-- The OCaml `max_int` seed for the running minimum PC. -/
def max_int : Nat := 2 ^ 62 - 1

/-! The block walk is mutually recursive in the source.  Every worker call
    consumes one unit of the shared finite fuel; the public wrappers below
    preserve the original APIs. -/

private def blockFuel (f : LTL.Function) : Nat :=
  1 + 16 * (PTree.elements f.fn_code).foldl
    (fun n (_pc, b) => n + 1 + b.length + (LTL.successors_block b).length) 0

mutual
  private def start_block_fuel (fuel : Nat) (f : LTL.Function) (joins : IntSet)
      (st : BlockState) (pc : LTL.Node) : BlockState :=
    match fuel with
    | 0 => st
    | fuel + 1 =>
        if !IntSet.mem pc st.visited then
          in_block_fuel fuel f joins
            { st with visited := IntSet.add pc st.visited } [] max_int pc
        else st

  private def start_blocks_fuel (fuel : Nat) (f : LTL.Function) (joins : IntSet)
      (st : BlockState) : List LTL.Node → BlockState
    | [] => st
    | pc :: l =>
        match fuel with
        | 0 => st
        | fuel + 1 =>
            start_blocks_fuel fuel f joins
              (start_block_fuel fuel f joins st pc) l

  private def in_block_fuel (fuel : Nat) (f : LTL.Function) (joins : IntSet)
      (st : BlockState) (blk : List LTL.Node) (minpc : Nat) (pc : LTL.Node) :
      BlockState :=
    match fuel with
    | 0 => st
    | fuel + 1 =>
        let blk := pc :: blk
        let minpc := min pc.toNat minpc
        match PTree.get pc f.fn_code with
        | none => end_block st blk minpc
        | some b => do_instr_list_fuel fuel f joins st blk minpc b

  private def do_instr_list_fuel (fuel : Nat) (f : LTL.Function)
      (joins : IntSet) (st : BlockState) (blk : List LTL.Node)
      (minpc : Nat) : LTL.Block → BlockState
    | b =>
        match fuel with
        | 0 => st
        | fuel + 1 =>
            match b with
            | [] => end_block st blk minpc
            | .Lbranch s :: _ => next_in_block_fuel fuel f joins st blk minpc s
            | .Ltailcall _ _ :: _ => end_block st blk minpc
            | .Lcond _ _ ifso ifnot :: _ =>
                let st := end_block st blk minpc
                let st := start_block_fuel fuel f joins st ifso
                start_block_fuel fuel f joins st ifnot
            | .Ljumptable _ tbl :: _ =>
                start_blocks_fuel fuel f joins (end_block st blk minpc) tbl
            | .Lreturn :: _ => end_block st blk minpc
            | _ :: b' => do_instr_list_fuel fuel f joins st blk minpc b'

  private def next_in_block_fuel (fuel : Nat) (f : LTL.Function)
      (joins : IntSet) (st : BlockState) (blk : List LTL.Node)
      (minpc : Nat) (pc : LTL.Node) : BlockState :=
    match fuel with
    | 0 => st
    | fuel + 1 =>
        if IntSet.mem pc joins then
          start_block_fuel fuel f joins (end_block st blk minpc) pc
        else in_block_fuel fuel f joins st blk minpc pc
end

/-- `Linearizeaux.basic_blocks`: cut the reachable code into basic blocks,
    each annotated with the minimum PC of its nodes. -/
def basic_blocks (f : LTL.Function) (joins : IntSet) : List Block :=
  (start_block_fuel (blockFuel f) f joins
    ⟨[], IntSet.empty⟩ f.fn_entrypoint).blocks

/-- `Linearizeaux.flatten_blocks`: flatten the blocks in decreasing order of
    their minimum PC. -/
def flatten_blocks (blks : List Block) : List LTL.Node :=
  (blks.mergeSort fun b1 b2 => b1.1 ≥ b2.1).flatMap Prod.snd

/-- `Linearizeaux.enumerate_aux`.  Like the OCaml, the reachability map is
    unused: only nodes reachable from the entry point are visited. -/
def enumerate_aux (f : LTL.Function) (_reach : PMap.t Bool) : List LTL.Node :=
  flatten_blocks (basic_blocks f (join_points f))

end Linearizeaux
end LCC.ARM
