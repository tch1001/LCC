/-
  LCC — Lean C Compiler
  A per-pass certificate for the exact driver path, including its diagnostics
  and its debug scope events. This companion does not alter the driver.
-/
import LCC.Driver.FrontendHook
import LCC.Cparser.TransformProof

namespace LCC.Driver.FrontendHook
open Cparser Cparser.Diagnostics Cparser.CSemantics

/-- Results at all five stages following elaboration. An optional disabled
    pass leaves its input unchanged. -/
structure TransformTrace where
  unblocked : C.program
  switched : C.program
  packed : C.program
  passed : C.program
  result : TransformResult

def TransformTrace.check (t : TransformTrace) (p : C.program) : Bool :=
  TransformProof.validate p t.unblocked &&
  TransformProof.validate t.unblocked t.switched &&
  TransformProof.validate t.switched t.packed &&
  TransformProof.validate t.packed t.passed &&
  TransformProof.validate t.passed t.result.program

theorem TransformTrace.check_sound {t : TransformTrace} {p : C.program}
    (h : t.check p) :
    evalProgram p = evalProgram t.unblocked ∧
    evalProgram t.unblocked = evalProgram t.switched ∧
    evalProgram t.switched = evalProgram t.packed ∧
    evalProgram t.packed = evalProgram t.passed ∧
    evalProgram t.passed = evalProgram t.result.program := by
  simp only [TransformTrace.check, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hu, hs⟩, hp⟩, ha⟩, hr⟩
  exact ⟨TransformProof.validate_eq hu, TransformProof.validate_eq hs,
    TransformProof.validate_eq hp, TransformProof.validate_eq ha, TransformProof.validate_eq hr⟩

private def checked {α : Type} (pass : C.program → α) (p : C.program) : Diag α := do
  let q := pass p
  check_errors
  pure q

private def normalize (mode : Bool) (p : C.program) : Diag C.program := do
  let q ← SwitchNorm.program mode p
  check_errors
  pure q

/-- Trace the same actions in the same order as the driver. In particular
    the Unblock configuration uses the actual post-Elab gensym, and the two
    optional passes go on from the counter of the pass before them. -/
def traceTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) : Diag TransformTrace := do
  let ((u, events), g) := Unblock.programWithGensym
    { initial := Cparser.Env.initial initial, initialGensym := es.gensym,
      option_g := flags.option_g } p
  check_errors
  let sw ← normalize flags.option_funstructured_switch u
  let (pk, g) ← if flags.option_fpacked_structs then
      checked (PackedStructs.programWithGensym {} g) sw
    else pure (sw, g)
  let sp ← if flags.option_fstruct_passing then
      checked (StructPassing.programWithConfig { initialGensym := g }) pk
    else pure pk
  let renamed ← checked Rename.program sp
  pure ⟨u, sw, pk, sp, ⟨renamed, events⟩⟩

/-- Erasing the intermediate programs preserves all diagnostic failures and
    the complete output of every successful production transformation. -/
theorem traceTransforms_erase (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) :
    TransformTrace.result <$> traceTransforms flags initial es p =
      transformWithDebug flags initial es p := by
  unfold traceTransforms transformWithDebug
  cases hp : flags.option_fpacked_structs <;> cases ha : flags.option_fstruct_passing <;>
    simp only [Bool.false_eq_true, if_false, if_true, map_bind, map_pure] <;>
  rfl

/-- Re-run the pure passes, checking every intermediate boundary. Abort and
    any unsupported symbolic tree reject the certificate. -/
def checkTransforms (flags : Clflags) (initial : Cparser.Env.Initial)
    (es : Elab.ElabState) (p : C.program) (ds : DiagState) : Bool :=
  match traceTransforms flags initial es p ds with
  | .ok (t, _) => t.check p
  | .error _ => false

theorem transformWithDebug_validated {flags : Clflags} {initial : Cparser.Env.Initial}
    {es : Elab.ElabState} {p : C.program} {ds ds' : DiagState} {out : TransformResult}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkTransforms flags initial es p ds = true) :
    evalProgram p = evalProgram out.program := by
  rw [← traceTransforms_erase] at hr
  unfold checkTransforms at hc
  split at hc
  · rename_i t ds₁ ht
    change Except.map (fun r => (TransformTrace.result r.1, r.2))
      (traceTransforms flags initial es p ds) = .ok (out, ds') at hr
    rw [ht] at hr
    have ho : t.result = out := congrArg Prod.fst (Except.ok.inj hr)
    rcases TransformTrace.check_sound hc with ⟨hu, hs, hp, ha, he⟩
    rw [← ho, hu, hs, hp, ha, he]
  · contradiction

end LCC.Driver.FrontendHook
