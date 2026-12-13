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

end LCC.Cparser.ElabProof
