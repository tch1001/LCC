/-
  Preservation of ScalarSemantics by the real transformation driver. The
  check rebuilds the pure pass trace and compares each stage with the
  unit from Elab. It does not evaluate either unit.
-/
import LCC.Cparser.CallDriverProof
import LCC.Cparser.ScalarTransform

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

namespace TransformTrace

/-- Every stage agrees with the unit from Elab, and the last one is in
    the static fragment, which the comparison alone does not show. -/
def checkScalars (t : TransformTrace) (p : C.program) : Bool :=
  t.callStages.all (Scalars.validate p) && Scalars.shape t.result.program

theorem checkScalars_run {t : TransformTrace} {p : C.program} (hc : t.checkScalars p)
    {n : Nat} {r : Int32} (h : Scalars.runProgram n p = some r) :
    ∀ q ∈ t.callStages, Scalars.runProgram n q = some r := by
  rw [checkScalars, Bool.and_eq_true] at hc
  exact fun q hq => Scalars.validate_run (List.all_eq_true.mp hc.1 q hq) h

end TransformTrace

def checkScalarTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => t.checkScalars p
  | .error _ => false

variable {flags : Clflags} {initial : Cparser.Env.Initial} {es : Elab.ElabState}
  {p : C.program} {ds ds' : DiagState} {out : TransformResult}

/-- The check speaks about the trace of the very run that gave `out`. -/
theorem checkScalarTransforms_trace
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      t.checkScalars p := by
  rw [← traceTransforms_erase] at hr
  unfold checkScalarTransforms at hc
  split at hc
  · rename_i t d ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have he := Except.ok.inj hr
    change (t.result, d) = (out, ds') at he
    cases he
    exact ⟨t, ht, rfl, hc⟩
  · contradiction

/-- A defined result of the unit from Elab is the result of the unit that
    the driver gives to C2C, at the same budget. -/
theorem transformWithDebug_scalars_run
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) {n : Nat} {r : Int32}
    (h : Scalars.runProgram n p = some r) : Scalars.runProgram n out.program = some r := by
  obtain ⟨t, _, rfl, hc⟩ := checkScalarTransforms_trace hr hc
  exact TransformTrace.checkScalars_run hc h _ (by simp [TransformTrace.callStages])

/-- The same statement without budgets. -/
theorem transformWithDebug_scalars
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) {r : Int32} (h : Scalars.Returns p r) :
    Scalars.Returns out.program r := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, transformWithDebug_scalars_run hr hc h⟩

/-- The unit given to C2C is in the static fragment. -/
theorem transformWithDebug_scalars_shape
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) : Scalars.shape out.program := by
  obtain ⟨t, _, rfl, hc⟩ := checkScalarTransforms_trace hr hc
  rw [TransformTrace.checkScalars, Bool.and_eq_true] at hc
  exact hc.2

/-- The unit given to C2C has no blocks and no local declarations. -/
theorem transformWithDebug_scalars_lowered
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) : Scalars.lowered out.program := by
  obtain ⟨t, _, rfl, hc⟩ := checkScalarTransforms_trace hr hc
  rw [TransformTrace.checkScalars, Bool.and_eq_true, List.all_eq_true] at hc
  exact Scalars.validate_lowered (hc.1 _ (by simp [TransformTrace.callStages]))

/-- Every intermediate unit has the result, not only the last one. -/
theorem transformWithDebug_scalars_stages
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkScalarTransforms flags initial es p ds) {n : Nat} {r : Int32}
    (h : Scalars.runProgram n p = some r) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      ∀ q ∈ t.callStages, Scalars.runProgram n q = some r := by
  obtain ⟨t, ht, he, hc⟩ := checkScalarTransforms_trace hr hc
  exact ⟨t, ht, he, TransformTrace.checkScalars_run hc h⟩

end LCC.Driver.FrontendHook
