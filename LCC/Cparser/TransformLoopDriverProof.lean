/-
  Validation at every stage of the real frontend transformation trace.
  All stages use the original block-structured typed unit as their source.
-/
import LCC.Cparser.TransformDriverProof
import LCC.Cparser.TransformLoopProof

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

def TransformTrace.checkLoops (t : TransformTrace) (p : C.program) : Bool :=
  LoopProof.validate p t.unblocked &&
  LoopProof.validate p t.switched &&
  LoopProof.validate p t.packed &&
  LoopProof.validate p t.passed &&
  LoopProof.validate p t.result.program

def checkLoopTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => t.checkLoops p
  | .error _ => false

/-- All five actual intermediates have the same terminating observation,
    for every sufficiently large evaluation fuel at the stage in question. -/
theorem TransformTrace.checkLoops_bound {t : TransformTrace} {p : C.program}
    {f : Nat} {v : Int32} (hc : t.checkLoops p) (hv : TypedLoops.runProgram f p = some v) :
    ∀ q ∈ [t.unblocked, t.switched, t.packed, t.passed, t.result.program],
      ∀ n ≥ LoopProof.targetFuel p f, Loops.runProgram n q = some v := by
  simp only [TransformTrace.checkLoops, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hu, hs⟩, hp⟩, ha⟩, hr⟩ := hc
  intro q hq
  apply LoopProof.validate_bound _ hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem TransformTrace.checkLoops_sound {t : TransformTrace} {p : C.program}
    {f : Nat} {v : Int32} (hc : t.checkLoops p) (hv : TypedLoops.runProgram f p = some v) :
    ∀ q ∈ [t.unblocked, t.switched, t.packed, t.passed, t.result.program],
      ∃ k, ∀ n ≥ k, Loops.runProgram n q = some v :=
  fun q hq => ⟨LoopProof.targetFuel p f, TransformTrace.checkLoops_bound hc hv q hq⟩

theorem transformWithDebug_loop_bound {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : DiagState} {out : TransformResult}
    {f : Nat} {v : Int32}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkLoopTransforms flags initial es p ds)
    (hv : TypedLoops.runProgram f p = some v) :
    ∀ n ≥ LoopProof.targetFuel p f, Loops.runProgram n out.program = some v := by
  rw [← traceTransforms_erase] at hr
  unfold checkLoopTransforms at hc
  split at hc
  · rename_i t ds₁ ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have ho : t.result = out := congrArg Prod.fst (Except.ok.inj hr)
    rw [← ho]
    exact TransformTrace.checkLoops_bound hc hv _ (by simp)
  · contradiction

theorem transformWithDebug_loop_converges {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : DiagState} {out : TransformResult}
    {f : Nat} {v : Int32}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkLoopTransforms flags initial es p ds)
    (hv : TypedLoops.runProgram f p = some v) :
    ∃ k, ∀ n ≥ k, Loops.runProgram n out.program = some v :=
  ⟨LoopProof.targetFuel p f, transformWithDebug_loop_bound hr hc hv⟩

theorem transformWithDebug_loop_validated {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : DiagState} {out : TransformResult}
    {f : Nat} {v : Int32}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkLoopTransforms flags initial es p ds)
    (hv : TypedLoops.runProgram f p = some v) :
    ∃ n, Loops.runProgram n out.program = some v := by
  obtain ⟨k, hk⟩ := transformWithDebug_loop_converges hr hc hv
  exact ⟨k, hk k (Nat.le_refl _)⟩

end LCC.Driver.FrontendHook
