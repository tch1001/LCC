/-
  LCC — Lean C Compiler
  Port of backend/Splitting.ml (OCaml, unverified in CompCert too):
  live range splitting over RTL, the first phase of the register allocator.

  Modelling of OCaml mutability:
  - `live_range` records with a `mutable kind` (a union-find structure) are
    stored in `SplitState.ranges : Array LiveRange` and referred to by index
    (`LiveRange` ↔ `Nat`).  Physical equality `==` on records becomes index
    equality; `Link` holds an index.  `repr` performs path compression
    exactly as the OCaml does, hence it is monadic.
  - `live_range_cache` (a `Hashtbl` keyed by `(pc, r)`) is a
    `Std.HashMap (Pos × Pos) Nat` in the same state.
  - `XTL.new_reg` is reached through `liftTemp`, which threads the
    `XTL.TempState` component of the state.
  - `LRMap.lub` unifies live ranges *as a side effect*, so CompCert's
    `Backward_Dataflow_Solver(LRMap)(NodeSetBackward)` cannot be
    instantiated with the pure `SemiLattice` solver of `LCC.Backend.Kildall`.
    We re-implement the (small) Kildall iteration monadically in
    `Splitting.Solver`, reusing `make_predecessors`, `exit_points` and
    `NodeSetBackward` from `Kildall.lean`.  The Coq solver returns `None`
    after a fuel bound (`PrimIter`); the OCaml then `assert false`s.
    Ours iterates to the fixpoint with the same explicit fuel bound and always
    returns a map, preserving the state effects of live-range unification.
-/
import LCC.Backend.XTL
import LCC.Backend.Liveness

namespace LCC
namespace Splitting

open RTL

/-! ## Live ranges as unification variables -/

/-- `Splitting.live_range_kind`. -/
inductive LiveRangeKind : Type where
  | Link (lr : Nat)
  | Var
  | Reg (r : reg)
  deriving Repr, Inhabited

/-- `Splitting.live_range`: `source` and a mutable `kind`. -/
structure LiveRange : Type where
  source : reg
  kind : LiveRangeKind
  deriving Repr, Inhabited

/-- Live ranges are referred to by their index in `SplitState.ranges`. -/
abbrev LR := Nat

/-- The mutable state of `Splitting.ml`. -/
structure SplitState : Type where
  ranges : Array LiveRange := #[]
  /-- `Splitting.live_range_cache`. -/
  live_range_cache : Std.HashMap (Pos × Pos) LR := {}
  temps : XTL.TempState := {}

abbrev SplitM := StateM SplitState

/-- Run an `XTL.TempM` computation on the fresh-register component. -/
def liftTemp (m : XTL.TempM α) : SplitM α :=
  modifyGet fun st =>
    let (a, t) := Id.run (m.run st.temps)
    (a, { st with temps := t })

/-- `Splitting.new_range`. -/
def new_range (r : reg) : SplitM LR :=
  modifyGet fun st =>
    (st.ranges.size, { st with ranges := st.ranges.push { source := r, kind := .Var } })

def getRange (lr : LR) : SplitM LiveRange := do
  return (← get).ranges.getD lr default

def setKind (lr : LR) (k : LiveRangeKind) : SplitM Unit :=
  modify fun st =>
    if h : lr < st.ranges.size then
      { st with ranges := st.ranges.set lr { st.ranges[lr] with kind := k } }
    else st

/-! `Splitting.repr`, with path compression.  A well-formed union-find graph
    has strictly shorter links at each recursive step.  The explicit bound is
    the current range-table size, so malformed direct states still have a
    total, deterministic result. -/
private def repr_fuel (fuel : Nat) (lr : LR) : SplitM LR := do
  match fuel with
  | 0 => return lr
  | fuel + 1 =>
      match (← getRange lr).kind with
      | .Link lr' =>
          let lr'' ← repr_fuel fuel lr'
          setKind lr (.Link lr'')
          return lr''
      | _ => return lr

def repr (lr : LR) : SplitM LR := do
  repr_fuel ((← get).ranges.size + 1) lr

/-- `Splitting.same_range`. -/
def same_range (lr1 lr2 : LR) : SplitM Bool := do
  if lr1 == lr2 then return true   -- quick test for speed
  return (← repr lr1) == (← repr lr2)  -- the real test

/-- `Splitting.unify`.  The `assert false` case (two `Reg` ranges) is a no-op. -/
def unify (lr1 lr2 : LR) : SplitM Unit := do
  let lr1 ← repr lr1
  let lr2 ← repr lr2
  if lr1 != lr2 then
    match (← getRange lr1).kind, (← getRange lr2).kind with
    | .Var, _ => setKind lr1 (.Link lr2)
    | _, .Var => setKind lr2 (.Link lr1)
    | _, _ => pure ()

/-- `Splitting.reg_for`. -/
def reg_for (lr : LR) : SplitM reg := do
  let lr ← repr lr
  match (← getRange lr).kind with
  | .Link _ => liftTemp XTL.new_reg   -- `assert false` in OCaml
  | .Reg r => return r
  | .Var =>
      let r ← liftTemp XTL.new_reg
      setKind lr (.Reg r)
      return r

/-! ## The `LRMap` lattice (`Splitting.LRMap`)

  Live range inference is a variant on liveness analysis.  At each PC and
  for each register, liveness analysis determines whether the reg is live
  or not.  Live range inference associates a live range to the reg if it
  is live, and no live range if it is dead. -/

/-- `Splitting.RMap` (`Map.Make(P)`). -/
abbrev RMap := PTree.t

namespace LRMap

/-- `LRMap.t`: live register → live range. -/
abbrev t := RMap LR

/-- `LRMap.bot`. -/
def bot : t := PTree.empty _

/-- Bindings in `Map.Make(P)` order, i.e. increasing numeric register order.
    A `PTree`'s structural traversal order is different for sparse keys. -/
def elements (m : t) : List (Pos × LR) :=
  -- Keys are converted to `Nat` once per binding rather than twice per
  -- comparison.  They are distinct, so the sorted list is the same.
  let keyed := (PTree.elements m).map fun (kl : Pos × LR) => (kl.1.toNat, kl)
  (keyed.mergeSort fun a b => decide (a.1 ≤ b.1)).map Prod.snd

/-- `LRMap.beq` (`RMap.equal same_range`).

    The two maps are walked in `PTree.elements` order, which like the
    numeric order of `Map.Make(P)` is a function of the key set alone, so
    the result — equal key sets and pairwise `same_range` — is that of the
    sorted walk without sorting both maps at every propagation step.  The
    only effect of `same_range` is path compression inside `repr`, which
    changes no representative and hence nothing that `unify`, `reg_for` or a
    later `same_range` can observe. -/
def beq (m1 m2 : t) : SplitM Bool := do
  let rec go : List (Pos × LR) → List (Pos × LR) → SplitM Bool
    | [], [] => return true
    | (k1, l1) :: r1, (k2, l2) :: r2 => do
        if k1 != k2 then return false
        if !(← same_range l1 l2) then return false
        go r1 r2
    | _, _ => return false
  go (PTree.elements m1) (PTree.elements m2)

/-- `LRMap.lub_opt_range`: unify when both present, prefer the left. -/
def lub_opt_range (olr1 olr2 : Option LR) : SplitM (Option LR) := do
  match olr1, olr2 with
  | some lr1, some lr2 => unify lr1 lr2; return olr1
  | some _, none => return olr1
  | none, _ => return olr2

/-- `LRMap.lub` (`RMap.merge lub_opt_range m1 m2`).

    The reference OCaml 5.4.0 `Map.merge` recursively constructs
    `concat_or_join (merge left) key (f key ...) (merge right)`.  Its
    right-to-left argument evaluation therefore invokes the effectful
    `lub_opt_range` callbacks in descending key order.  Bindings present
    only on the left have no effects, so traversing the numerically ordered
    right-map bindings in reverse reproduces all observable unifications. -/
def lub_desc (m1 : t) (desc : List (Pos × LR)) : SplitM t :=
  desc.foldlM
    (fun acc (kl : Pos × LR) => do
      let old := PTree.get kl.1 acc
      match ← lub_opt_range old (some kl.2) with
      | some lr =>
          -- `lub_opt_range` keeps the left range when there is one, and
          -- storing it again would only copy the path to an unchanged leaf.
          if old.isSome then return acc else return PTree.set kl.1 lr acc
      | none => return acc)
    m1

/-- `lub m1 m2`, with the bindings of `m2` already in descending key order
    (`lub_desc`): the solver joins one `out` map into several predecessors
    and sorts it once. -/
def lub (m1 m2 : t) : SplitM t :=
  lub_desc m1 (elements m2).reverse

end LRMap

/-! ## A cache of live ranges associated to `(pc, used reg)` pairs -/

/-- `Splitting.live_range_for`. -/
def live_range_for (pc : Pos) (r : reg) : SplitM LR := do
  match (← get).live_range_cache.get? (pc, r) with
  | some lr => return lr
  | none =>
      let lr ← new_range r
      modify fun st =>
        { st with live_range_cache := st.live_range_cache.insert (pc, r) lr }
      return lr

/-! ## The transfer function -/

/-- `Splitting.reg_live`. -/
def reg_live (pc : Pos) (r : reg) (map : LRMap.t) : SplitM LRMap.t := do
  match PTree.get r map with
  | some _ => return map                             -- already live
  | none => return PTree.set r (← live_range_for pc r) map  -- becomes live

/-- `Splitting.reg_list_live` (`List.fold_right`). -/
def reg_list_live (pc : Pos) : List reg → LRMap.t → SplitM LRMap.t
  | [], map => return map
  | r :: rl, map => do reg_live pc r (← reg_list_live pc rl map)

/-- `Splitting.reg_dead`. -/
def reg_dead (r : reg) (map : LRMap.t) : LRMap.t := PTree.remove r map

/-- `Splitting.transfer`. -/
def transfer (f : RTL.Function) (pc : Pos) (after : LRMap.t) : SplitM LRMap.t := do
  match PTree.get pc f.fn_code with
  | none => return LRMap.bot
  | some i =>
      let across :=
        match instr_defs i with
        | none => after
        | some r => reg_dead r after
      reg_list_live pc (instr_uses i) across

/-! ## The live range analysis

  A monadic copy of `Kildall.Backward_Dataflow_Solver(LRMap)(NodeSetBackward)`
  (`Splitting.Solver`); see the header. -/

namespace Solver

instance : Inhabited (PMap.t LRMap.t) := ⟨(LRMap.bot, PTree.empty _)⟩

/-- `Kildall.Dataflow_Solver.state` (without the ghost `visited`). -/
structure State : Type where
  aval : PTree.t LRMap.t
  worklist : NodeSetBackward

/-- `Kildall.Dataflow_Solver.abstr_value`. -/
def abstr_value (n : Pos) (s : State) : LRMap.t :=
  (PTree.get n s.aval).getD LRMap.bot

/-- `Kildall.Dataflow_Solver.propagate_succ`. -/
def propagate_succ (s : State) (out : LRMap.t)
    (outDesc : Thunk (List (Pos × LR))) (n : Pos) : SplitM State := do
  match PTree.get n s.aval with
  | none =>
      return { aval := PTree.set n out s.aval, worklist := NodeSet.add n s.worklist }
  | some oldl =>
      let l ← LRMap.lub_desc oldl outDesc.get
      if ← LRMap.beq oldl l then return s
      else return { aval := PTree.set n l s.aval, worklist := NodeSet.add n s.worklist }

/-- `Kildall.Dataflow_Solver.propagate_succ_list`.  `outDesc` is `out` in the
    descending key order that `LRMap.lub` traverses; it is sorted at most
    once for all the nodes of the list, and not at all when every one of
    them is visited for the first time. -/
def propagate_succ_list (s : State) (out : LRMap.t) (l : List Pos) :
    SplitM State :=
  let outDesc : Thunk (List (Pos × LR)) :=
    Thunk.mk fun _ => (LRMap.elements out).reverse
  l.foldlM (fun s n => propagate_succ s out outDesc n) s

/-- `Kildall.Dataflow_Solver.step` on the reversed graph. -/
def step (preds : PTree.t (List Pos)) (transf : Pos → LRMap.t → SplitM LRMap.t)
    (s : State) : SplitM (Sum (PMap.t LRMap.t) State) := do
  match NodeSet.pick s.worklist with
  | none => return .inl (LRMap.bot, s.aval)
  | some (n, rem) =>
      match PTree.get n preds with
      | none => return .inr { s with worklist := rem }
      | some l =>
          let out ← transf n (abstr_value n s)
          return .inr (← propagate_succ_list { s with worklist := rem } out l)

/-! `Kildall.Dataflow_Solver.fixpoint_from` (`PrimIter.iterate`).  The source
    OCaml loop is unbounded but CompCert's corresponding Coq iterator uses
    `PrimIter.num_iterations`; explicit Nat fuel gives the same totalized
    contract here while retaining the state effects of live-range unification. -/
private def fixpoint_from_fuel (fuel : Nat) (preds : PTree.t (List Pos))
    (transf : Pos → LRMap.t → SplitM LRMap.t) (s : State) :
    SplitM (PMap.t LRMap.t) := do
  match fuel with
  | 0 => return (LRMap.bot, s.aval)
  | fuel + 1 =>
      match ← step preds transf s with
      | .inl res => return res
      | .inr s' => fixpoint_from_fuel fuel preds transf s'

def fixpoint_from (preds : PTree.t (List Pos))
    (transf : Pos → LRMap.t → SplitM LRMap.t) (s : State) :
    SplitM (PMap.t LRMap.t) :=
  fixpoint_from_fuel PrimIter.num_iterations preds transf s

/-- `Kildall.Backward_Dataflow_Solver.fixpoint`. -/
def fixpoint (code : PTree.t Instruction) (transf : Pos → LRMap.t → SplitM LRMap.t) :
    SplitM (PMap.t LRMap.t) :=
  fixpoint_from (make_predecessors code successors_instr) transf
    { aval := PTree.empty _,
      worklist := BackwardDataflowSolver.exit_points (sigma := NodeSetBackward)
        code successors_instr }

end Solver

/-- `Splitting.analysis`. -/
def analysis (f : RTL.Function) : SplitM (PMap.t LRMap.t) :=
  Solver.fixpoint f.fn_code (transfer f)

/-! ## Produce renamed registers for each instruction -/

/-- `Splitting.ren_reg`. -/
def ren_reg (map : LRMap.t) (r : reg) : SplitM reg := do
  match PTree.get r map with
  | some lr => reg_for lr
  | none => liftTemp XTL.new_reg

/-- `Splitting.ren_regs`. -/
def ren_regs (map : LRMap.t) (rl : List reg) : SplitM (List reg) :=
  rl.mapM (ren_reg map)

/-- `Splitting.ren_ros` (`sum_left_map`). -/
def ren_ros (map : LRMap.t) : Sum reg Ident → SplitM (Sum reg Ident)
  | .inl r => do return .inl (← ren_reg map r)
  | .inr id => return .inr id

/-- Monadic `AST.map_builtin_arg`. -/
def ren_builtin_arg (f : reg → SplitM reg) : BuiltinArg reg → SplitM (BuiltinArg reg)
  | .BA x => do return .BA (← f x)
  | .BA_int n => return .BA_int n
  | .BA_long n => return .BA_long n
  | .BA_float n => return .BA_float n
  | .BA_single n => return .BA_single n
  | .BA_loadstack chunk ofs => return .BA_loadstack chunk ofs
  | .BA_addrstack ofs => return .BA_addrstack ofs
  | .BA_loadglobal chunk id ofs => return .BA_loadglobal chunk id ofs
  | .BA_addrglobal id ofs => return .BA_addrglobal id ofs
  | .BA_splitlong hi lo => do
      -- right-to-left, as OCaml evaluates constructor arguments
      let lo' ← ren_builtin_arg f lo
      return .BA_splitlong (← ren_builtin_arg f hi) lo'
  | .BA_addptr a1 a2 => do
      let a2' ← ren_builtin_arg f a2
      return .BA_addptr (← ren_builtin_arg f a1) a2'

/-- Monadic `AST.map_builtin_res`. -/
def ren_builtin_res (f : reg → SplitM reg) : BuiltinRes reg → SplitM (BuiltinRes reg)
  | .BR x => do return .BR (← f x)
  | .BR_none => return .BR_none
  | .BR_splitlong hi lo => do
      let lo' ← ren_builtin_res f lo
      return .BR_splitlong (← ren_builtin_res f hi) lo'

/-- `Splitting.ren_instr`.

    Fresh XTL registers are numbered in the order `reg_for` demands them,
    so this function has to follow OCaml's **right-to-left** evaluation of
    constructor arguments: in `Iop(op, ren_regs before args, ren_reg after
    res, s)` the result is renamed *before* the arguments.  Getting this
    backwards permutes the whole XTL numbering, and hence — through
    `Hashtbl.hash` in `IRC.initialNodePartition` — the colouring. -/
def ren_instr (f : RTL.Function) (maps : PMap.t LRMap.t) (pc : Pos)
    (i : Instruction) : SplitM Instruction := do
  let after := PMap.get pc maps
  let before ← transfer f pc after
  match i with
  | .Inop s => return .Inop s
  | .Iop op args res s => do
      let res' ← ren_reg after res
      return .Iop op (← ren_regs before args) res' s
  | .Iload chunk addr args dst s => do
      let dst' ← ren_reg after dst
      return .Iload chunk addr (← ren_regs before args) dst' s
  | .Istore chunk addr args src s => do
      let src' ← ren_reg before src
      return .Istore chunk addr (← ren_regs before args) src' s
  | .Icall sg ros args res s => do
      let res' ← ren_reg after res
      let args' ← ren_regs before args
      return .Icall sg (← ren_ros before ros) args' res' s
  | .Itailcall sg ros args => do
      let args' ← ren_regs before args
      return .Itailcall sg (← ren_ros before ros) args'
  | .Ibuiltin ef args res s => do
      let res' ← ren_builtin_res (ren_reg after) res
      return .Ibuiltin ef (← args.mapM (ren_builtin_arg (ren_reg before))) res' s
  | .Icond cond args s1 s2 =>
      return .Icond cond (← ren_regs before args) s1 s2
  | .Ijumptable arg tbl =>
      return .Ijumptable (← ren_reg before arg) tbl
  | .Ireturn none => return .Ireturn none
  | .Ireturn (some arg) => return .Ireturn (some (← ren_reg before arg))

/-- Monadic `PTree.map`.

    `PTree.map'` builds `Node111 (map' f l …) (f (prev i) x) (map' f r …)`,
    and OCaml evaluates the arguments of a constructor **right to left**, so
    the effects run in the order *right subtree, node, left subtree* — the
    exact reverse of `PTree.elements`, which is the in-order traversal. -/
def mapCodeM (g : Pos → Instruction → SplitM Instruction) (c : PTree.t Instruction) :
    SplitM (PTree.t Instruction) :=
  (PTree.elements c).reverse.foldlM
    (fun acc (pi : Pos × Instruction) => do return PTree.set pi.1 (← g pi.1 pi.2) acc)
    (PTree.empty _)

/-- `Splitting.rename_function` (body, within `SplitM`). -/
def rename_function' (f : RTL.Function) : SplitM RTL.Function := do
  modify fun st => { st with live_range_cache := {} }   -- Hashtbl.clear
  let maps ← analysis f
  let before_entrypoint ← transfer f f.fn_entrypoint (PMap.get f.fn_entrypoint maps)
  -- OCaml evaluates record fields right to left, so `fn_code` — the
  -- `PTree.map` that renames the body — runs *before* `fn_params`.
  let code ← mapCodeM (ren_instr f maps) f.fn_code
  let params ← ren_regs before_entrypoint f.fn_params
  return { fn_sig := f.fn_sig,
           fn_params := params,
           fn_stacksize := f.fn_stacksize,
           fn_code := code,
           fn_entrypoint := f.fn_entrypoint }

/-- `Splitting.rename_function`, exported over the fresh-register supply of
    `XTL` only (live ranges and the cache are local to one call). -/
def rename_function (f : RTL.Function) : XTL.TempM RTL.Function :=
  modifyGet fun temps =>
    let (f', st) := Id.run ((rename_function' f).run { temps := temps })
    (f', st.temps)

/-! ## Focused parity guards -/

section Tests

private def testPos (n : Nat) : Pos := Pos.ofNat n

/-- A branch whose arms rejoin before a back edge to the entry, with a
    separate return edge from the join. -/
private def branchLoopJoinFunction : RTL.Function :=
  let a := testPos 10
  let b := testPos 11
  let c := testPos 12
  { fn_sig := signature_main
    fn_params := [a, b]
    fn_stacksize := 0
    fn_code :=
      PTree.set (testPos 1) (.Icond (.Ccomp .Ceq) [a, b] (testPos 2) (testPos 3)) <|
      PTree.set (testPos 2) (.Iop .Omove [a] c (testPos 4)) <|
      PTree.set (testPos 3) (.Iop .Omove [b] c (testPos 4)) <|
      PTree.set (testPos 4) (.Icond (.Ccomp .Ceq) [c, a] (testPos 1) (testPos 5)) <|
      PTree.set (testPos 5) (.Ireturn (some c)) (PTree.empty _)
    fn_entrypoint := testPos 1 }

private def branchLoopJoinLiveShape : Bool :=
  let action : SplitM (PMap.t LRMap.t) := analysis branchLoopJoinFunction
  let (maps, _) := Id.run (action.run {})
  let regsAt (pc : Pos) := LRMap.elements (PMap.get pc maps) |>.map Prod.fst
  regsAt (testPos 1) == [testPos 10, testPos 11] &&
  regsAt (testPos 2) == [testPos 10, testPos 11, testPos 12] &&
  regsAt (testPos 3) == [testPos 10, testPos 11, testPos 12] &&
  regsAt (testPos 4) == [testPos 10, testPos 11, testPos 12] &&
  regsAt (testPos 5) == []

#guard branchLoopJoinLiveShape

/-- Two overlapping bindings share their left live range.  Descending
    callback order makes the lower-key right range the final representative;
    ascending order would incorrectly leave the higher-key range there. -/
private def lubRepresentativeOrder : Nat × Nat × Nat :=
  let action : SplitM (Nat × Nat × Nat) := do
    let shared ← new_range (testPos 20)
    let low ← new_range (testPos 21)
    let high ← new_range (testPos 22)
    let left :=
      PTree.set (testPos 1) shared <|
      PTree.set (testPos 2) shared (PTree.empty _)
    let right :=
      PTree.set (testPos 1) low <|
      PTree.set (testPos 2) high (PTree.empty _)
    let _ ← LRMap.lub left right
    return (← repr shared, ← repr low, ← repr high)
  (Id.run (action.run {})).1

#guard lubRepresentativeOrder == (1, 1, 1)

end Tests

end Splitting
end LCC
