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
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) (N : Objects.Names := {}) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => Objects.Temp.validate p t.result.program N
  | .error _ => false

variable {flags : Clflags} {initial : Cparser.Env.Initial} {es : Elab.ElabState}
  {p : C.program} {ds ds' : DiagState} {out : TransformResult} {N : Objects.Names}

/-- The check speaks about the unit of the very run that gave `out`. -/
theorem checkResultTransforms_validate
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N) :
    Objects.Temp.validate p out.program N := by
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

end LCC.Driver.FrontendHook
