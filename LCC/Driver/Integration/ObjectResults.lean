/-
  Two semantics of the unit that Elab produced: `Objects`, and `Objects.Temp`
  where functions can return structures. With the second one the driver's
  pass for structure passing is part of the check of the transformations.
-/
import LCC.Driver.Integration.ObjectTyped
import LCC.Cparser.ObjectTempDriver

namespace LCC.Integration

open Cparser Driver.FrontendHook Diagnostics
open Cparser.CSemantics (Objects.Model Objects.Behaves Objects.Temp.Behaves)

/-- The value and the events of a unit at a budget. With `temps`, functions
    can return structures. -/
def unitRun (temps : Bool) (X : Objects.Model) (n : Nat) (p : C.program) : Option (Int32 × Trace) :=
  match temps with
  | true => CSemantics.Objects.Temp.runLinked X n p
  | false => CSemantics.Objects.runLinked X n p

def UnitBehaves (temps : Bool) (X : Objects.Model) (p : C.program) (t : Trace) (r : Int32) : Prop :=
  match temps with
  | true => Objects.Temp.Behaves X p t r
  | false => Objects.Behaves X p t r

theorem unitBehaves_iff {temps : Bool} {X : Objects.Model} {p : C.program} {t : Trace} {r : Int32} :
    UnitBehaves temps X p t r ↔ ∃ n, unitRun temps X n p = some (r, t) := by
  cases temps <;> exact Iff.rfl

variable {opts : Pipeline.Options} {name text : String} {c : Capture}

/-- As `objectPasses`, for units with functions that return structures.
    `late` is for units with `a[i] = f()`, whose external functions have to be local. -/
def resultPasses (opts : Pipeline.Options) (name : String) (c : Capture) (late : Bool := true) : Bool :=
  match Diag.run ((Elab.elab_file c.parsed).run (elabInput opts.flags name))
      (DiagState.reset { opts.diagnostics with messages := #[] }) with
  | .error _ => false
  | .ok (_, d) => checkResultTransforms opts.flags initialEnvironment.1 c.tr.elabState c.typed d (late := late)

/-- The check of the driver's transformations for one of the two semantics. -/
def unitPasses (temps : Bool) (opts : Pipeline.Options) (name : String) (c : Capture) (late : Bool := true) : Bool :=
  match temps with
  | true => resultPasses opts name c late
  | false => objectPasses opts name c

/-- The events and the result of the elaborated unit are those of the unit
    given to C2C, whose semantics is always `Objects`. -/
theorem Execution.unit_runs (h : Execution opts name text c) {temps late : Bool}
    (passes : unitPasses temps opts name c late) {X : Objects.Model} (hX : X.Natural) (hl : late = true → X.Local)
    {t : Trace} {r : Int32} (run : UnitBehaves temps X c.typed t r) : Objects.Behaves X c.tr.cAst t r := by
  cases temps with
  | false => exact h.object_linked passes hX run
  | true =>
      obtain ⟨_, _, _, _, _, _, helab, _, _, transform, _⟩ := h
      simp only [unitPasses, resultPasses, helab] at passes
      cases late with
      | true => exact transformWithDebug_results_local_behaves transform passes hX (hl rfl) run
      | false => exact transformWithDebug_results_behaves transform passes hX run

theorem Execution.unit_linked (h : Execution opts name text c) {temps : Bool}
    (passes : unitPasses temps opts name c) {X : Objects.Model} (hX : X.Natural) (hl : X.Local) {t : Trace} {r : Int32}
    (run : UnitBehaves temps X c.typed t r) : Objects.Behaves X c.tr.cAst t r :=
  h.unit_runs passes hX (fun _ => hl) run

end LCC.Integration
