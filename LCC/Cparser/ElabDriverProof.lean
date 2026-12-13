/-
  Discharge the initial-environment obligations using the actual
  driver's builtin list, by kernel reduction.
-/
import LCC.Cparser.ElabFileSound
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof

inductive DirectProgram : List definition → Prop where
  | main {nm param block l ss n} :
      DirectBody [] ss n →
      n+3 ≤ 64 * ((reprStr (Main.source nm param block l ss)).length + 2) →
      DirectProgram [Main.source nm param block l ss]

namespace Main

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem builtinFresh : Fresh (Env.initial Driver.FrontendHook.initialEnvironment.1) := by
  constructor <;> rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem builtinMain : Env.is_builtin Driver.FrontendHook.initialEnvironment.1 "main" = false := by
  rfl

end Main

/-- The driver sets the initial builtin environment. The other fields,
    including debug settings, are unrestricted. A successful file run on
    this grammar automatically satisfies the validator and agrees on
    partial return observations. -/
theorem DirectProgram.elab_file_sound {src} (source : DirectProgram src)
    {st : Elab.ElabState} (initial : st.initial = Driver.FrontendHook.initialEnvironment.1)
    {ds ds' p final}
    (ok : Diagnostics.Diag.run (StateT.run (Elab.elab_file src) st) ds = .ok ((p, final), ds')) :
    TypedProgram src p ∧ validate src p = true ∧ evalProgram src = CSemantics.evalProgram p := by
  cases source with
  | main body bound =>
      exact Main.file_sound _ _ _ _ st (initial.symm ▸ Main.builtinFresh)
        (initial.symm ▸ Main.builtinMain) body bound ok

/-- Direct success, exact stamp consumption, the sole debug cleanup
    event, typing and value agreement. There is no run-success premise.
    Equality in the diagnostic monad covers all incoming buffers. -/
theorem DirectProgram.elab_file {src} (source : DirectProgram src)
    {st : Elab.ElabState} (initial : st.initial = Driver.FrontendHook.initialEnvironment.1) :
    ∃ p final, StateT.run (Elab.elab_file src) st = pure (p, final) ∧
      final.cleanupRemovalEvents = [.globalDeclaration ⟨"__func__", st.gensym.next + 3⟩] ∧
      final.gensym.next = st.gensym.next + 3 ∧
      TypedProgram src p ∧ evalProgram src = CSemantics.evalProgram p := by
  cases source with
  | main body bound =>
      exact Main.file_run _ _ _ _ st (initial.symm ▸ Main.builtinFresh)
        (initial.symm ▸ Main.builtinMain) body bound

private theorem clean_checkpoint {ds : Diagnostics.DiagState} (clean : ds.num_errors = 0) :
    Diagnostics.Diag.run Diagnostics.check_errors ds = .ok ((), ds) := by
  unfold Diagnostics.Diag.run Diagnostics.check_errors
  simp only [StateT.run_bind, StateT.run_get, pure_bind, clean, Nat.lt_irrefl, ↓reduceIte]
  rfl

/-- With no prior errors, the checked entry point produces exactly the
    defined source observation. When execution is undefined, the file
    still elaborates but there is no certified return value. -/
theorem DirectProgram.checked_iff {src} (source : DirectProgram src)
    {st : Elab.ElabState} (initial : st.initial = Driver.FrontendHook.initialEnvironment.1)
    {ds : Diagnostics.DiagState} (clean : ds.num_errors = 0) (v : Int32) :
    (∃ p, checkedElab src st ds = some (p, v)) ↔ evalProgram src = some v := by
  constructor
  · rintro ⟨p, accepted⟩
    exact (checkedElab_sound accepted).2.2.1
  · intro value
    obtain ⟨p, final, result, _, _, typed, _⟩ := source.elab_file initial
    refine ⟨p, checkedElab_iff.mpr ⟨⟨final, ds, ds, ?_, clean_checkpoint clean⟩, typed, value⟩⟩
    rw [result]
    rfl

end LCC.Cparser.ElabProof
