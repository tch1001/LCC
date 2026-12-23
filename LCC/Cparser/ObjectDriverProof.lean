/-
  Preservation of the semantics of objects by the real transformation
  driver. The check rebuilds the pure pass trace and compares each stage
  with the unit from Elab. It does not evaluate either unit.
-/
import LCC.Cparser.CallDriverProof
import LCC.Cparser.ObjectTransform

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

namespace TransformTrace

/-- Every stage agrees with the unit from Elab. -/
def checkObjects (t : TransformTrace) (p : C.program) (N : Objects.Names := {}) : Bool :=
  t.callStages.all fun q => Objects.validate p q N

theorem checkObjects_run {t : TransformTrace} {p : C.program} {N : Objects.Names}
    (hc : t.checkObjects p N) {n n' : Nat} (hn : n ≤ n') {r : Int32}
    (h : Objects.runProgram n p N = some r) :
    ∀ q ∈ t.callStages, Objects.runProgram n' q N = some r :=
  fun q hq => Objects.validate_run (List.all_eq_true.mp hc q hq) hn h

end TransformTrace

/-- `N` has the atoms of tags and fields. -/
def checkObjectTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) (N : Objects.Names := {}) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => t.checkObjects p N
  | .error _ => false

variable {flags : Clflags} {initial : Cparser.Env.Initial} {es : Elab.ElabState}
  {p : C.program} {ds ds' : DiagState} {out : TransformResult} {N : Objects.Names}

/-- The check speaks about the trace of the very run that gave `out`. -/
theorem checkObjectTransforms_trace
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkObjectTransforms flags initial es p ds N) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      t.checkObjects p N := by
  rw [← traceTransforms_erase] at hr
  unfold checkObjectTransforms at hc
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
    the driver gives to C2C, at the same or any larger budget. -/
theorem transformWithDebug_objects_run
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkObjectTransforms flags initial es p ds N) {n n' : Nat} (hn : n ≤ n') {r : Int32}
    (h : Objects.runProgram n p N = some r) : Objects.runProgram n' out.program N = some r := by
  obtain ⟨t, _, rfl, hc⟩ := checkObjectTransforms_trace hr hc
  exact TransformTrace.checkObjects_run hc hn h _ (by simp [TransformTrace.callStages])

/-- The same statement without budgets. -/
theorem transformWithDebug_objects
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkObjectTransforms flags initial es p ds N) {r : Int32} (h : Objects.Returns p r N) :
    Objects.Returns out.program r N := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, transformWithDebug_objects_run hr hc (Nat.le_refl n) h⟩

/-- Every intermediate unit has the result, not only the last one. -/
theorem transformWithDebug_objects_stages
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkObjectTransforms flags initial es p ds N) {n n' : Nat} (hn : n ≤ n') {r : Int32}
    (h : Objects.runProgram n p N = some r) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      ∀ q ∈ t.callStages, Objects.runProgram n' q N = some r := by
  obtain ⟨t, ht, he, hc⟩ := checkObjectTransforms_trace hr hc
  exact ⟨t, ht, he, TransformTrace.checkObjects_run hc hn h⟩

end LCC.Driver.FrontendHook
