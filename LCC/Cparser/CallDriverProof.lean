/-
  Preservation of units with calls by the real transformation driver. The
  check rebuilds the pure pass trace and compares each stage with the
  unit from Elab. It does not evaluate either unit.
-/
import LCC.Cparser.TransformDriverProof
import LCC.Cparser.CallTransform

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

namespace TransformTrace

/-- The outputs of Unblock, SwitchNorm, PackedStructs, StructPassing and
    Rename. A disabled pass repeats its input. -/
def callStages (t : TransformTrace) : List C.program :=
  [t.unblocked, t.switched, t.packed, t.passed, t.result.program]

def checkCalls (t : TransformTrace) (p : C.program) : Bool :=
  t.callStages.all (Calls.Proof.validate p)

theorem checkCalls_bound {t : TransformTrace} {p : C.program} (hc : t.checkCalls p)
    {n : Nat} {r : Int32} (h : Calls.runProgram n p = some r) :
    ∀ q ∈ t.callStages, ∀ m ≥ Calls.Proof.targetFuel p n, Calls.runProgram m q = some r :=
  fun q hq => Calls.Proof.validate_bound (List.all_eq_true.mp hc q hq) h

end TransformTrace

def checkCallTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => t.checkCalls p
  | .error _ => false

variable {flags : Clflags} {initial : Cparser.Env.Initial} {es : Elab.ElabState}
  {p : C.program} {ds ds' : DiagState} {out : TransformResult}

/-- The check speaks about the trace of the very run that gave `out`. -/
theorem checkCallTransforms_trace
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkCallTransforms flags initial es p ds) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      t.checkCalls p := by
  rw [← traceTransforms_erase] at hr
  unfold checkCallTransforms at hc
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
    the driver gives to C2C, at every budget above an explicit bound. -/
theorem transformWithDebug_calls_bound
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkCallTransforms flags initial es p ds) {n : Nat} {r : Int32}
    (h : Calls.runProgram n p = some r) :
    ∀ m ≥ Calls.Proof.targetFuel p n, Calls.runProgram m out.program = some r := by
  obtain ⟨t, _, rfl, hc⟩ := checkCallTransforms_trace hr hc
  exact TransformTrace.checkCalls_bound hc h _ (by simp [TransformTrace.callStages])

/-- The same statement without budgets. -/
theorem transformWithDebug_calls
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkCallTransforms flags initial es p ds) {r : Int32} (h : Calls.Derives p r) :
    Calls.Derives out.program r := by
  obtain ⟨n, h⟩ := Calls.derives_iff.mp h
  exact Calls.derives_iff.mpr ⟨_, transformWithDebug_calls_bound hr hc h _ (Nat.le_refl _)⟩

/-- Every intermediate unit has the result, not only the last one. -/
theorem transformWithDebug_calls_stages
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkCallTransforms flags initial es p ds) {n : Nat} {r : Int32}
    (h : Calls.runProgram n p = some r) :
    ∃ t, traceTransforms flags initial es p ds = .ok (t, ds') ∧ t.result = out ∧
      ∀ q ∈ t.callStages, ∀ m ≥ Calls.Proof.targetFuel p n, Calls.runProgram m q = some r := by
  obtain ⟨t, ht, he, hc⟩ := checkCallTransforms_trace hr hc
  exact ⟨t, ht, he, TransformTrace.checkCalls_bound hc h⟩

end LCC.Driver.FrontendHook
