/-
  LCC — Lean C Compiler
  Port of CompCert `backend/XTL.ml` / `XTL.mli` — the XTL intermediate
  language used by the (unverified) register allocator.

  XTL is LTL with an unlimited supply of typed pseudo-registers (`V r ty`)
  living side by side with fixed locations (`L l`).  The allocator turns
  RTL into XTL, colours the XTL variables, and finally emits LTL; the result
  is checked by the verified validator in `LCC.Backend.Allocation`.

  Modelling of OCaml mutability:
  - `XTL.ml` keeps a global counter `next_temp` and a `twin_table`
    hashtable for fresh registers.  Both live in `XTL.TempState`, threaded
    through the state monad `XTL.TempM := StateM TempState`.  `reset_temps`
    is `set initTemps`.
  - `VSet` (`Set.Make` over `var` with polymorphic `compare`) is
    `Std.TreeSet Var` ordered by `instOrdVar`, which reproduces OCaml's
    polymorphic comparison exactly (see the section before `VSet`), so the
    iteration order — which decides the order in which interference-graph
    nodes are created — is CompCert's.
  - `transform_basic_blocks` is generic in the transfer function's monad,
    because the only client (`Regalloc.spill_function`) allocates temps.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeSet
import LCC.Backend.RTL
import LCC.Backend.Locations
import LCC.Backend.Kildall
import LCC.X86.Machregs

namespace LCC

-- Structural orderings and hashes for the components of XTL variables
-- (OCaml uses polymorphic `compare`/`Hashtbl.hash`, which are structural
-- too).  These are only used by the allocator's data structures.
deriving instance Ord, Hashable for Pos
deriving instance Ord, Hashable for Typ
deriving instance Ord, Hashable for Mreg
deriving instance Ord, Hashable for Slot
deriving instance Ord, Hashable for Loc

namespace XTL

open Typ

/-! ## Syntax -/

/-- `XTL.var`: a typed pseudo-register or a fixed location. -/
inductive Var : Type where
  | V (r : reg) (ty : Typ)
  | L (l : loc)
  deriving DecidableEq, Repr, Hashable

/-- Coq/OCaml-style lower-case alias. -/
abbrev var := Var

/-- `XTL.node`. -/
abbrev node := Pos

/-- `XTL.instruction`. -/
inductive Instruction : Type where
  | Xmove (src dst : var)
  | Xreload (src dst : var)
  | Xspill (src dst : var)
  | Xparmove (srcs dsts : List var) (itmp ftmp : var)
  | Xop (op : Operation) (args : List var) (res : var)
  | Xload (chunk : MemoryChunk) (addr : Addressing) (args : List var) (dst : var)
  | Xstore (chunk : MemoryChunk) (addr : Addressing) (args : List var) (src : var)
  | Xcall (sg : Signature) (ros : Sum var Ident) (args res : List var)
  | Xtailcall (sg : Signature) (ros : Sum var Ident) (args : List var)
  | Xbuiltin (ef : ExternalFunction) (args : List (BuiltinArg var))
      (res : BuiltinRes var)
  | Xbranch (s : node)
  | Xcond (cond : Condition) (args : List var) (ifso ifnot : node)
  | Xjumptable (arg : var) (tbl : List node)
  | Xreturn (args : List var)
  deriving DecidableEq

/-- `XTL.block`: terminated by one of `Xbranch`, `Xcond`, `Xjumptable`,
    `Xtailcall` or `Xreturn`. -/
abbrev block := List Instruction

/-- `XTL.code`: mapping node → block. -/
abbrev code := PTree.t block

/-- `XTL.xfunction`. -/
structure xfunction : Type where
  fn_sig : Signature
  fn_stacksize : Int
  fn_code : code
  fn_entrypoint : node

instance : Inhabited xfunction :=
  ⟨{ fn_sig := signature_main, fn_stacksize := 0,
     fn_code := PTree.empty _, fn_entrypoint := .xH }⟩

/-! ## Variables -/

/-- `XTL.typeof`. -/
def typeof : var → Typ
  | .V _ ty => ty
  | .L l => Loc.type l

/-- `XTL.vloc`. -/
def vloc (l : loc) : var := .L l

/-- `XTL.vlocs`. -/
def vlocs (ll : List loc) : List var := ll.map vloc

/-- `XTL.vmreg`. -/
def vmreg (mr : mreg) : var := .L (.R mr)

/-- `XTL.vmregs`. -/
def vmregs (mrl : List mreg) : List var := mrl.map vmreg

/-- `XTL.vlocpairs`. -/
def vlocpairs : List (Rpair loc) → List var
  | [] => []
  | .One l :: ll => .L l :: vlocpairs ll
  | .Twolong l1 l2 :: ll => .L l1 :: .L l2 :: vlocpairs ll

/-- `XTL.is_stack_reg`. -/
def is_stack_reg : var → Bool
  | .L (.R r) => LCC.is_stack_reg r
  | _ => false

/-! ## OCaml's polymorphic `compare` on variables

  `Regalloc.ml` builds `VSet` as `Set.Make(struct type t = var
  let compare = compare end)`, i.e. with OCaml's *structural* polymorphic
  comparison, and the iteration order of those sets decides the order in
  which `add_interfs_*` creates the interference-graph nodes.  Structural
  comparison is not the numeric one: constant constructors compare as
  their index and always sort before blocks, and two blocks compare first
  on their tag (the constructor's index among the non-constant ones) and
  then field by field.  For a Coq `positive` that gives
  `xH < xI _ < xO _` — `xI` is declared first in `BinNums.v` — so the
  order is a bit-reversed one, nothing like `Pos.compare`.  Likewise a
  Coq `Z` orders as `Z0 < Zpos _ < Zneg _`.  `Mreg`, `Slot` and `Typ` have
  only constant constructors, so their derived `Ord` (declaration order)
  is already the right one. -/

/-- OCaml's polymorphic `compare` on a Coq `positive`. -/
def posCompare : Pos → Pos → Ordering
  | .xH,   .xH   => .eq
  | .xH,   _     => .lt
  | _,     .xH   => .gt
  | .xI p, .xI q => posCompare p q
  | .xI _, .xO _ => .lt
  | .xO _, .xI _ => .gt
  | .xO p, .xO q => posCompare p q

/-- OCaml's polymorphic `compare` on the Coq `positive`s denoted by two
    strictly positive natural numbers. -/
def posNatCompare (m n : Nat) : Ordering :=
  if m ≤ 1 then (if n ≤ 1 then .eq else .lt)
  else if n ≤ 1 then .gt
  else
    match m % 2 == 1, n % 2 == 1 with
    | true,  false => .lt
    | false, true  => .gt
    | _,     _     => posNatCompare (m / 2) (n / 2)
decreasing_by all_goals exact Nat.div_lt_self (by omega) (by omega)

/-- OCaml's polymorphic `compare` on a Coq `Z` (represented here by an
    `Int`): `Z0 < Zpos _ < Zneg _`. -/
def zCompare (a b : Int) : Ordering :=
  if a == 0 then (if b == 0 then .eq else .lt)
  else if b == 0 then .gt
  else if a > 0 then
    (if b > 0 then posNatCompare a.toNat b.toNat else .lt)
  else
    (if b > 0 then .gt else posNatCompare (-a).toNat (-b).toNat)

/-- OCaml's polymorphic `compare` on a `Locations.loc`. -/
def locCompare : loc → loc → Ordering
  | .R r₁, .R r₂ => compare r₁ r₂
  | .R _, .S .. => .lt
  | .S .., .R _ => .gt
  | .S sl₁ o₁ ty₁, .S sl₂ o₂ ty₂ =>
      (compare sl₁ sl₂).then ((zCompare o₁ o₂).then (compare ty₁ ty₂))

/-- OCaml's polymorphic `compare` on an `XTL.var`: `V` is the tag-0 block
    and `L` the tag-1 one, so every `V` sorts before every `L`. -/
instance instOrdVar : Ord Var where
  compare
    | .V r₁ ty₁, .V r₂ ty₂ => (posCompare r₁ r₂).then (compare ty₁ ty₂)
    | .V _ _, .L _ => .lt
    | .L _, .V _ _ => .gt
    | .L l₁, .L l₂ => locCompare l₁ l₂

/-! ## Sets of variables (`XTL.VSet`) -/

/-- `XTL.VSet.t`: ordered sets of variables. -/
abbrev VSet := Std.TreeSet Var

namespace VSet

def empty : VSet := Std.TreeSet.empty
def mem (v : Var) (s : VSet) : Bool := s.contains v
def add (v : Var) (s : VSet) : VSet := s.insert v
def remove (v : Var) (s : VSet) : VSet := s.erase v
def union (s₁ s₂ : VSet) : VSet := s₂.foldl (fun acc v => acc.insert v) s₁
def is_empty (s : VSet) : Bool := s.isEmpty
def equal (s₁ s₂ : VSet) : Bool :=
  s₁.size == s₂.size && s₁.all (fun v => s₂.contains v)
/-- Elements in increasing order (`VSet.elements` / the order of `VSet.iter`). -/
def elements (s : VSet) : List Var := s.toList
def fold (f : Var → A → A) (s : VSet) (init : A) : A :=
  s.foldl (fun acc v => f v acc) init
def of_list (l : List Var) : VSet := Std.TreeSet.ofList l

end VSet

/-- `Regalloc.VSetLat` (defined next to its use in OCaml, hosted here so
    the solver instance is available to every client).  The `Prop`
    components are trivial: the allocator only needs the executable
    `beq`/`bot`/`lub` and never reasons about the lattice. -/
instance instSemiLatticeVSet : SemiLattice VSet where
  eq _ _ := True
  eq_refl _ := trivial
  eq_sym _ _ _ := trivial
  eq_trans _ _ _ _ _ := trivial
  beq := VSet.equal
  beq_correct _ _ _ := trivial
  ge _ _ := True
  ge_refl _ _ _ := trivial
  ge_trans _ _ _ _ _ := trivial
  bot := VSet.empty
  ge_bot _ := trivial
  lub := VSet.union
  ge_lub_left _ _ := trivial
  ge_lub_right _ _ := trivial

/-! ## Generation of fresh registers and fresh register variables -/

/-- The mutable state of `XTL.ml`: `next_temp` and `twin_table`. -/
structure TempState where
  next_temp : Pos := .xH
  twin_table : Std.HashMap Pos Pos := {}

/-- Initial state (`reset_temps`). -/
def initTemps : TempState := {}

/-- State monad threading the fresh-register supply. -/
abbrev TempM := StateM TempState

/-- `XTL.reset_temps`. -/
def reset_temps : TempM Unit := set initTemps

/-- `XTL.new_reg`. -/
def new_reg : TempM reg :=
  modifyGet fun st => (st.next_temp, { st with next_temp := st.next_temp.succ })

/-- `XTL.new_temp`. -/
def new_temp (ty : Typ) : TempM var := do
  let r ← new_reg
  return .V r ty

/-- `XTL.twin_reg`: the other 32-bit half of a split 64-bit register. -/
def twin_reg (r : reg) : TempM reg := do
  let st ← get
  match st.twin_table.get? r with
  | some t => return t
  | none =>
      let t ← new_reg
      modify fun st => { st with twin_table := st.twin_table.insert r t }
      return t

/-! ## Successors (for dataflow analysis) -/

/-- `XTL.successors_block`.  The OCaml raises on an unterminated block; the
    port returns `[]`. -/
def successors_block : block → List node
  | .Xbranch s :: _ => [s]
  | .Xtailcall _ _ _ :: _ => []
  | .Xcond _ _ s1 s2 :: _ => [s1, s2]
  | .Xjumptable _ tbl :: _ => tbl
  | .Xreturn _ :: _ => []
  | _ :: blk => successors_block blk
  | [] => []

/-! ## Type checking for XTL

  `XTL.type_function` raises `Type_error_at pc`; the port returns
  `Except node Unit`. -/

/-- `XTL.set_var_type`. -/
def set_var_type (v : var) (ty : Typ) : Except Unit Unit :=
  if typeof v = ty then .ok () else .error ()

/-- `XTL.set_vars_type`. -/
def set_vars_type : List var → List Typ → Except Unit Unit
  | [], [] => .ok ()
  | v1 :: vl, ty1 :: tyl => do set_var_type v1 ty1; set_vars_type vl tyl
  | _, _ => .error ()

/-- `XTL.unify_var_type`. -/
def unify_var_type (v1 v2 : var) : Except Unit Unit :=
  if typeof v1 = typeof v2 then .ok () else .error ()

/-- `XTL.type_builtin_arg`. -/
def type_builtin_arg : BuiltinArg var → Typ → Except Unit Unit
  | .BA v, ty => set_var_type v ty
  | .BA_splitlong a1 a2, _ => do
      type_builtin_arg a1 Tint; type_builtin_arg a2 Tint
  | .BA_addptr a1 a2, _ => do
      type_builtin_arg a1 Tptr; type_builtin_arg a2 Tptr
  | _, _ => .ok ()

/-- `XTL.type_builtin_args`. -/
def type_builtin_args : List (BuiltinArg var) → List Typ → Except Unit Unit
  | [], [] => .ok ()
  | a :: al, ty :: tyl => do type_builtin_arg a ty; type_builtin_args al tyl
  | _, _ => .error ()

/-- `XTL.type_builtin_res`. -/
def type_builtin_res : BuiltinRes var → Typ → Except Unit Unit
  | .BR v, ty => set_var_type v ty
  | .BR_splitlong a1 a2, _ => do
      type_builtin_res a1 Tint; type_builtin_res a2 Tint
  | _, _ => .ok ()

/-- `List.iter2` on two lists of equal length; mismatched lengths raise
    `Invalid_argument` in OCaml, here a type error. -/
private def iter2 (f : var → var → Except Unit Unit) :
    List var → List var → Except Unit Unit
  | [], [] => .ok ()
  | a :: al, b :: bl => do f a b; iter2 f al bl
  | _, _ => .error ()

/-- `XTL.type_instr`. -/
def type_instr : Instruction → Except Unit Unit
  | .Xmove src dst | .Xspill src dst | .Xreload src dst =>
      unify_var_type src dst
  | .Xparmove srcs dsts itmp ftmp => do
      iter2 unify_var_type srcs dsts
      set_var_type itmp Tint
      set_var_type ftmp Tfloat
  | .Xop op args res => do
      let (targs, tres) := type_of_operation op
      set_vars_type args targs
      set_var_type res tres
  | .Xload chunk addr args dst => do
      set_vars_type args (type_of_addressing addr)
      set_var_type dst (type_of_chunk chunk)
  | .Xstore chunk addr args src => do
      set_vars_type args (type_of_addressing addr)
      set_var_type src (type_of_chunk chunk)
  | .Xcall _ (.inl v) _ _ => set_var_type v Tint
  | .Xcall _ (.inr _) _ _ => .ok ()
  | .Xtailcall _ (.inl v) _ => set_var_type v Tint
  | .Xtailcall _ (.inr _) _ => .ok ()
  | .Xbuiltin ef args res => do
      let sg := ef_sig ef
      type_builtin_args args (proj_sig_args sg)
      type_builtin_res res (proj_sig_res sg)
  | .Xbranch _ => .ok ()
  | .Xcond cond args _ _ => set_vars_type args (type_of_condition cond)
  | .Xjumptable arg _ => set_var_type arg Tint
  | .Xreturn _ => .ok ()

/-- `XTL.type_block`. -/
def type_block (blk : block) : Except Unit Unit :=
  blk.forM type_instr

/-- `XTL.type_function`: `.error pc` plays the role of `Type_error_at pc`. -/
def type_function (f : xfunction) : Except node Unit :=
  PTree.fold
    (fun acc pc blk =>
      match acc with
      | .error e => .error e
      | .ok () =>
          match type_block blk with
          | .ok () => .ok ()
          | .error () => .error pc)
    f.fn_code (.ok ())

/-! ## A generic framework for transforming extended basic blocks -/

/-- `XTL.basic_blocks_map`: mapping pc → number of predecessors (the
    entry point is given 2 so that it always starts a block). -/
def basic_blocks_map (f : xfunction) : PMap.t Nat :=
  let add_successor (map : PMap.t Nat) (s : node) : PMap.t Nat :=
    PMap.set s (1 + PMap.get s map) map
  let add_successors_block (map : PMap.t Nat) (blk : block) : PMap.t Nat :=
    (successors_block blk).foldl add_successor map
  PTree.fold1 add_successors_block f.fn_code
    (PMap.set f.fn_entrypoint 2 (PMap.init 0))

section TransformBasicBlocks

variable {m : Type → Type} [Monad m] {σ : Type}

/-- Fuelled worker for `transform_block`.  The OCaml implementation follows
    single-predecessor chains; predecessor counts ensure that a reachable
    chain cannot visit more CFG nodes than occur in `f.fn_code`.  Making that
    bound explicit replaces the non-structural recursive escape with a
    kernel-checked definition. -/
private def transform_block_fuel [Inhabited (m (PTree.t block))]
    (fuel : Nat) (f : xfunction) (bbmap : PMap.t Nat)
    (transf : node → block → σ → m (block × σ))
    (st : σ) (newcode : PTree.t block) (pc : node) (bb : block) :
    m (PTree.t block) :=
  match fuel with
  | 0 => pure newcode
  | fuel + 1 => do
      let (bb', st') ← transf pc bb st
      -- Record new code after transformation
      let newcode' := PTree.set pc bb' newcode
      -- Propagate outgoing state to all successors
      (successors_block bb).foldlM
        (fun newcode s =>
          if PMap.get s bbmap ≠ 1 then pure newcode
          else
            match PTree.get s f.fn_code with
            | none => pure newcode
            | some bb =>
                transform_block_fuel fuel f bbmap transf st' newcode s bb)
        newcode'

/-- `transform_block` / `transform_successor` from
    `XTL.transform_basic_blocks`, following the chain of single-predecessor
    successors.  The public OCaml-shaped signature is retained; the finite
    CFG supplies the worker's termination bound. -/
def transform_block [Inhabited (m (PTree.t block))]
    (f : xfunction) (bbmap : PMap.t Nat)
    (transf : node → block → σ → m (block × σ))
    (st : σ) (newcode : PTree.t block) (pc : node) (bb : block) :
    m (PTree.t block) :=
  transform_block_fuel ((PTree.elements f.fn_code).length + 1)
    f bbmap transf st newcode pc bb

/-- `XTL.transform_basic_blocks`.  First arg is the transfer function
    `(node, block, state before) → (transformed block, state after)`,
    second arg is the "top" state used at extended-basic-block heads. -/
def transform_basic_blocks [Inhabited (m (PTree.t block))]
    (transf : node → block → σ → m (block × σ)) (top : σ)
    (f : xfunction) : m xfunction := do
  let bbmap := basic_blocks_map f
  let blocks := PTree.elements f.fn_code
  -- The termination bound of `transform_block`, computed once for the whole
  -- function: enumerating the code again at every extended-basic-block head
  -- made this pass quadratic in the number of blocks.
  let fuel := blocks.length + 1
  -- Iterate over all extended basic block heads
  let newcode ← blocks.foldlM
    (fun newcode (pcbb : node × block) =>
      if PMap.get pcbb.1 bbmap ≥ 2
      then transform_block_fuel fuel f bbmap transf top newcode pcbb.1 pcbb.2
      else pure newcode)
    (PTree.empty block)
  return { f with fn_code := newcode }

end TransformBasicBlocks

/-! ## Focused parity guards -/

section Tests

private def testPos (n : Nat) : Pos := Pos.ofNat n

private def branchLoopJoinFunction : xfunction :=
  { fn_sig := signature_main
    fn_stacksize := 0
    fn_code :=
      PTree.set (testPos 1) [.Xcond (.Ccomp .Ceq) [] (testPos 2) (testPos 3)] <|
      PTree.set (testPos 2) [.Xbranch (testPos 4)] <|
      PTree.set (testPos 3) [.Xbranch (testPos 4)] <|
      PTree.set (testPos 4) [.Xcond (.Ccomp .Ceq) [] (testPos 1) (testPos 5)] <|
      PTree.set (testPos 5) [.Xreturn []] (PTree.empty _)
    fn_entrypoint := testPos 1 }

private def branchLoopJoinCounts : List Nat :=
  let counts := basic_blocks_map branchLoopJoinFunction
  [testPos 1, testPos 2, testPos 3, testPos 4, testPos 5].map fun pc =>
    PMap.get pc counts

#guard branchLoopJoinCounts == [3, 1, 1, 2, 1]

private def traceTransform (pc : node) (bb : block) (st : Nat) :
    StateM (List (Pos × Nat)) (block × Nat) := do
  modify fun trace => trace ++ [(pc, st)]
  return (bb, st + 1)

private instance : Inhabited (StateM (List (Pos × Nat)) (PTree.t block)) :=
  ⟨fun trace => (PTree.empty _, trace)⟩

private def branchLoopJoinTrace : List (Pos × Nat) :=
  let action := transform_basic_blocks traceTransform 0 branchLoopJoinFunction
  (Id.run (action.run [])).2

#guard branchLoopJoinTrace ==
  [(testPos 4, 0), (testPos 5, 1), (testPos 1, 0),
   (testPos 2, 1), (testPos 3, 1)]

#guard VSet.elements (VSet.of_list
  [.V (testPos 2) .Tint, .V (testPos 3) .Tint, .V (testPos 1) .Tint]) ==
  [.V (testPos 1) .Tint, .V (testPos 3) .Tint, .V (testPos 2) .Tint]

end Tests

end XTL
end LCC
