/-
  LCC — Lean C Compiler
  Port of CompCert `backend/Linearizeaux.ml`: the basic-block enumeration
  behind `Linearize.enumerate_aux`.

  UNVERIFIED GLUE.  The enumeration is fully validated by `Linearize`
  (`check_reachable` / `nodeset_of_list`); it is supplied through the
  `EnumerationOracle` typeclass, whose instance is at the end of this file.

  The OCaml uses mutable `IntSet` references and recursion over the CFG.  The
  Lean port threads explicit state (`PTree.t Unit` sets keyed by node) and
  uses `partial def` for the CFG traversals, exactly as the OCaml recursion is
  not structurally bounded.
-/
import LCC.Backend.Linearize

namespace LCC
namespace Linearizeaux

/-- `Linearizeaux.IntSet`: a set of nodes.  The OCaml keys by
    `P.to_int pc`; `PTree` keyed by the positive itself is equivalent. -/
abbrev IntSet := PTree.t Unit

namespace IntSet
def empty : IntSet := PTree.empty Unit
def mem (pc : LTL.node) (s : IntSet) : Bool := (PTree.get pc s).isSome
def add (pc : LTL.node) (s : IntSet) : IntSet := PTree.set pc () s
end IntSet

/-! ## Join points -/

/-- State of `Linearizeaux.join_points`: the `reached` and `reached_twice`
    references. -/
structure JoinState : Type where
  reached : IntSet
  reached_twice : IntSet

mutual
  /-- `traverse` inside `Linearizeaux.join_points`. -/
  partial def join_traverse (f : LTL.Function) (st : JoinState)
      (pc : LTL.node) : JoinState :=
    if IntSet.mem pc st.reached then
      if !IntSet.mem pc st.reached_twice then
        { st with reached_twice := IntSet.add pc st.reached_twice }
      else st
    else
      let st := { st with reached := IntSet.add pc st.reached }
      match PTree.get pc f.fn_code with
      | none => st
      | some b => join_traverse_succs f st (LTL.successors_block b)

  /-- `traverse_succs` inside `Linearizeaux.join_points`. -/
  partial def join_traverse_succs (f : LTL.Function) (st : JoinState) :
      List LTL.node → JoinState
    | [] => st
    | pc :: l => join_traverse_succs f (join_traverse f st pc) l
end

/-- `Linearizeaux.join_points`: reachable nodes with more than one
    predecessor. -/
def join_points (f : LTL.Function) : IntSet :=
  (join_traverse f ⟨IntSet.empty, IntSet.empty⟩ f.fn_entrypoint).reached_twice

/-! ## Basic blocks -/

/-- A block annotated with the minimum PC (as a natural) of its nodes. -/
abbrev Block := Nat × List LTL.node

/-- State of `Linearizeaux.basic_blocks`: the `blocks` and `visited`
    references. -/
structure BlockState : Type where
  blocks : List Block
  visited : IntSet

/-- `end_block` inside `Linearizeaux.basic_blocks`: record the block just
    discovered (`blk` is kept in reverse order during construction). -/
def end_block (st : BlockState) (blk : List LTL.node) (minpc : Nat) :
    BlockState :=
  { st with blocks := (minpc, blk.reverse) :: st.blocks }

/-- The OCaml `max_int` seed for the running minimum PC. -/
def max_int : Nat := 2 ^ 62 - 1

mutual
  /-- `start_block` inside `Linearizeaux.basic_blocks`: `pc` is the function
      entry point, a join point, or the successor of a conditional test. -/
  partial def start_block (f : LTL.Function) (joins : IntSet)
      (st : BlockState) (pc : LTL.node) : BlockState :=
    if !IntSet.mem pc st.visited then
      in_block f joins { st with visited := IntSet.add pc st.visited }
        [] max_int pc
    else st

  /-- `start_block` iterated over a list (`List.iter start_block tbl`). -/
  partial def start_blocks (f : LTL.Function) (joins : IntSet)
      (st : BlockState) : List LTL.node → BlockState
    | [] => st
    | pc :: l => start_blocks f joins (start_block f joins st pc) l

  /-- `in_block` inside `Linearizeaux.basic_blocks`: add `pc` to the block
      and check its successors.  A missing block (the OCaml `assert false`)
      simply ends the current block. -/
  partial def in_block (f : LTL.Function) (joins : IntSet) (st : BlockState)
      (blk : List LTL.node) (minpc : Nat) (pc : LTL.node) : BlockState :=
    let blk := pc :: blk
    let minpc := min pc.toNat minpc
    match PTree.get pc f.fn_code with
    | none => end_block st blk minpc
    | some b => do_instr_list f joins st blk minpc b

  /-- `do_instr_list` inside `in_block`.  An empty instruction list (the OCaml
      `assert false`) ends the current block. -/
  partial def do_instr_list (f : LTL.Function) (joins : IntSet)
      (st : BlockState) (blk : List LTL.node) (minpc : Nat) :
      LTL.bblock → BlockState
    | [] => end_block st blk minpc
    | .Lbranch s :: _ => next_in_block f joins st blk minpc s
    | .Ltailcall _ _ :: _ => end_block st blk minpc
    | .Lcond _ _ ifso ifnot :: _ =>
        let st := end_block st blk minpc
        let st := start_block f joins st ifso
        start_block f joins st ifnot
    | .Ljumptable _ tbl :: _ =>
        start_blocks f joins (end_block st blk minpc) tbl
    | .Lreturn :: _ => end_block st blk minpc
    | _ :: b' => do_instr_list f joins st blk minpc b'

  /-- `next_in_block` inside `Linearizeaux.basic_blocks`: at a join point end
      the block and start a new one, otherwise extend the block. -/
  partial def next_in_block (f : LTL.Function) (joins : IntSet)
      (st : BlockState) (blk : List LTL.node) (minpc : Nat) (pc : LTL.node) :
      BlockState :=
    if IntSet.mem pc joins then
      start_block f joins (end_block st blk minpc) pc
    else in_block f joins st blk minpc pc
end

/-- `Linearizeaux.basic_blocks`: cut the reachable code into basic blocks,
    each annotated with the minimum PC of its nodes. -/
def basic_blocks (f : LTL.Function) (joins : IntSet) : List Block :=
  (start_block f joins ⟨[], IntSet.empty⟩ f.fn_entrypoint).blocks

/-- `Linearizeaux.flatten_blocks`: flatten the blocks in decreasing order of
    their minimum PC. -/
def flatten_blocks (blks : List Block) : List LTL.node :=
  (blks.mergeSort fun b1 b2 => b1.1 ≥ b2.1).flatMap Prod.snd

/-- `Linearizeaux.enumerate_aux`.  Like the OCaml, the reachability map is
    unused: only nodes reachable from the entry point are visited. -/
def enumerate_aux (f : LTL.Function) (_reach : PMap.t Bool) : List LTL.node :=
  flatten_blocks (basic_blocks f (join_points f))

/-- CompCert's basic-block enumeration as the `Linearize` oracle. -/
instance instEnumerationOracle : Linearize.EnumerationOracle where
  enumerateAux := enumerate_aux

end Linearizeaux
end LCC
