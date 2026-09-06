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

/-- `LRMap.beq` (`RMap.equal same_range`). -/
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

/-- `LRMap.lub` (`RMap.merge lub_opt_range m1 m2`). -/
def lub (m1 m2 : t) : SplitM t :=
  (PTree.elements m2).foldlM
    (fun acc (kl : Pos × LR) => do
      match ← lub_opt_range (PTree.get kl.1 acc) (some kl.2) with
      | some lr => return PTree.set kl.1 lr acc
      | none => return acc)
    m1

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
def propagate_succ (s : State) (out : LRMap.t) (n : Pos) : SplitM State := do
  match PTree.get n s.aval with
  | none =>
      return { aval := PTree.set n out s.aval, worklist := NodeSet.add n s.worklist }
  | some oldl =>
      let l ← LRMap.lub oldl out
      if ← LRMap.beq oldl l then return s
      else return { aval := PTree.set n l s.aval, worklist := NodeSet.add n s.worklist }

/-- `Kildall.Dataflow_Solver.propagate_succ_list`. -/
def propagate_succ_list (s : State) (out : LRMap.t) : List Pos → SplitM State
  | [] => return s
  | n :: rem => do propagate_succ_list (← propagate_succ s out n) out rem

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
      return .BA_splitlong (← ren_builtin_arg f hi) (← ren_builtin_arg f lo)
  | .BA_addptr a1 a2 => do
      return .BA_addptr (← ren_builtin_arg f a1) (← ren_builtin_arg f a2)

/-- Monadic `AST.map_builtin_res`. -/
def ren_builtin_res (f : reg → SplitM reg) : BuiltinRes reg → SplitM (BuiltinRes reg)
  | .BR x => do return .BR (← f x)
  | .BR_none => return .BR_none
  | .BR_splitlong hi lo => do
      return .BR_splitlong (← ren_builtin_res f hi) (← ren_builtin_res f lo)

/-- `Splitting.ren_instr`.  Evaluation order (uses renamed before the
    result) follows the OCaml right-to-left tuple evaluation only up to the
    fresh-register numbering; the resulting code is equivalent. -/
def ren_instr (f : RTL.Function) (maps : PMap.t LRMap.t) (pc : Pos)
    (i : Instruction) : SplitM Instruction := do
  let after := PMap.get pc maps
  let before ← transfer f pc after
  match i with
  | .Inop s => return .Inop s
  | .Iop op args res s =>
      return .Iop op (← ren_regs before args) (← ren_reg after res) s
  | .Iload chunk addr args dst s =>
      return .Iload chunk addr (← ren_regs before args) (← ren_reg after dst) s
  | .Istore chunk addr args src s =>
      return .Istore chunk addr (← ren_regs before args) (← ren_reg before src) s
  | .Icall sg ros args res s =>
      return .Icall sg (← ren_ros before ros) (← ren_regs before args)
        (← ren_reg after res) s
  | .Itailcall sg ros args =>
      return .Itailcall sg (← ren_ros before ros) (← ren_regs before args)
  | .Ibuiltin ef args res s =>
      return .Ibuiltin ef (← args.mapM (ren_builtin_arg (ren_reg before)))
        (← ren_builtin_res (ren_reg after) res) s
  | .Icond cond args s1 s2 =>
      return .Icond cond (← ren_regs before args) s1 s2
  | .Ijumptable arg tbl =>
      return .Ijumptable (← ren_reg before arg) tbl
  | .Ireturn none => return .Ireturn none
  | .Ireturn (some arg) => return .Ireturn (some (← ren_reg before arg))

/-- Monadic `PTree.map`, visiting keys in increasing order. -/
def mapCodeM (g : Pos → Instruction → SplitM Instruction) (c : PTree.t Instruction) :
    SplitM (PTree.t Instruction) :=
  (PTree.elements c).foldlM
    (fun acc (pi : Pos × Instruction) => do return PTree.set pi.1 (← g pi.1 pi.2) acc)
    (PTree.empty _)

/-- `Splitting.rename_function` (body, within `SplitM`). -/
def rename_function' (f : RTL.Function) : SplitM RTL.Function := do
  modify fun st => { st with live_range_cache := {} }   -- Hashtbl.clear
  let maps ← analysis f
  let before_entrypoint ← transfer f f.fn_entrypoint (PMap.get f.fn_entrypoint maps)
  let params ← ren_regs before_entrypoint f.fn_params
  let code ← mapCodeM (ren_instr f maps) f.fn_code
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

end Splitting
end LCC
