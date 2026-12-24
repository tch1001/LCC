/-
  Units with structure results through the real transformation driver. The
  source semantics is `Objects.Temp`, where a call with a structure result
  gets a new object. The unit that the driver gives to C2C has no such calls,
  so its semantics is `Objects`. The check rebuilds the pure pass trace and
  compares its last unit with the normal form of the unit from Elab. It does
  not evaluate either unit.
-/
import LCC.Cparser.ObjectDriverProof
import LCC.Cparser.ObjectTempProof

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

/-- `N` has the atoms of tags and fields. -/
def checkResultTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) (N : Objects.Names := {}) (late : Bool := false) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => Objects.Temp.validate p t.result.program N late
  | .error _ => false

variable {flags : Clflags} {initial : Cparser.Env.Initial} {es : Elab.ElabState}
  {p : C.program} {ds ds' : DiagState} {out : TransformResult} {N : Objects.Names} {late : Bool}

/-- The check speaks about the unit of the very run that gave `out`. -/
theorem checkResultTransforms_validate
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N late) :
    Objects.Temp.validate p out.program N late := by
  rw [← traceTransforms_erase] at hr
  unfold checkResultTransforms at hc
  split at hc
  · rename_i t d ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have he := Except.ok.inj hr
    change (t.result, d) = (out, ds') at he
    cases he
    exact hc
  · contradiction

/-- A defined run of the unit from Elab, where calls may have structure
    results, is the run of the unit that the driver gives to C2C: the same
    value after the same events, at the same or any larger budget. -/
theorem transformWithDebug_results_linked
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N) {X : Objects.Model} (hX : X.Natural)
    {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace} (h : Objects.Temp.runLinked X n p N = some r) :
    Objects.runLinked X n' out.program N = some r :=
  Objects.Temp.validate_runLinked hX (checkResultTransforms_validate hr hc) hn h

/-- The same statement without budgets. -/
theorem transformWithDebug_results_behaves
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N) {X : Objects.Model} (hX : X.Natural)
    {t : Trace} {r : Int32} (h : Objects.Temp.Behaves X p t r N) :
    Objects.Behaves X out.program t r N :=
  Objects.Temp.validate_behaves hX (checkResultTransforms_validate hr hc) h

/-- With `late`, the check covers `a[i] = f()` and `*p = f()` for structures.
    The driver finds the place after the call. The external functions have to
    be local: their logs show what they read and write. -/
theorem transformWithDebug_results_local
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N late) {X : Objects.Model} (hX : X.Natural)
    {calm : Objects.Calm} (hl : X.Local calm) {n n' : Nat} (hn : n ≤ n') {r : Int32 × Trace}
    (h : Objects.Temp.runLinked X n p N = some r) : Objects.runLinked X n' out.program N = some r :=
  Objects.Temp.validateLate_runLinked hX (fun _ => hl) (checkResultTransforms_validate hr hc) hn h

theorem transformWithDebug_results_local_behaves
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N late) {X : Objects.Model} (hX : X.Natural)
    {calm : Objects.Calm} (hl : X.Local calm) {t : Trace} {r : Int32} (h : Objects.Temp.Behaves X p t r N) :
    Objects.Behaves X out.program t r N :=
  Objects.Temp.validateLate_behaves hX (fun _ => hl) (checkResultTransforms_validate hr hc) h

/-- If the unit from Elab has a behavior, the unit that the driver gives to C2C has
    this one and no other. -/
theorem transformWithDebug_results_exact
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N late) {X : Objects.Model} (hX : X.Natural)
    {calm : Objects.Calm} (hl : X.Local calm) {t t' : Trace} {r r' : Int32}
    (h : Objects.Temp.Behaves X p t r N) : Objects.Behaves X out.program t' r' N ↔ t' = t ∧ r' = r := by
  have h := transformWithDebug_results_local_behaves hr hc hX hl h
  exact ⟨fun h' => h'.unique hX h, by rintro ⟨rfl, rfl⟩; exact h⟩

end LCC.Driver.FrontendHook
