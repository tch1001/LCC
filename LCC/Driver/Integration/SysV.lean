/-
  The checked compiler can also use the SysV options and produce a
  platform-specific listing. Relate the exact text to the ordinary
  preprocessed adapter, which uses the default allocator profile.
-/
import LCC.Driver.Integration.Language
import LCC.X86.PlatformSource

namespace LCC.Integration

open Cparser

variable {sys : X86_64.System} {env : Preprocess.Env} {name source : String}
    {o : Output} {fuel : Nat}

/-- Explicitly exclude Windows and non-default register reservations.
    The latter would select an allocator different from the adapter's. -/
def compileSysV (sys : X86_64.System) (fuel : Nat) (env : Preprocess.Env)
    (name source : String) : Option Output := do
  if X86_64.win64 sys then none else
  let o ← compileUnit (X86_64.options sys) fuel env name source
  if o.trees.tr.c2cState.pragmaMetadata.reserved_registers.isEmpty then some o else none

theorem compileSysV_sound [ExternalCalls]
    (h : compileSysV sys fuel env name source = some o) :
    sys ≠ .cygwin ∧ SourceReturns env name source o.result ∧
    TypedResult o.trees o.result o.program ∧
    ∃ text p ds, Preprocess.Translates env source text ∧
      X86_64.compilePreprocessed (.x86_64 sys) name text =
        .ok ⟨o.trees.tr, ds, ⟨p, o.assembly (X86_64.options sys)⟩⟩ ∧
      expand (X86_64.options sys) o.trees.tr p = .ok o.program ∧
      AsmexpandProof.check fuel p o.program := by
  unfold compileSysV at h
  split at h <;> try contradiction
  rename_i hw
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i hr
  cases h
  obtain ⟨text, hp, e, he, hc⟩ := compileUnit_iff.mp hu
  have typed := compileTyped_sound hc
  have eval := (ElabProof.validate_sound he).2.trans typed.before
  have obs : observe env name source = some o.result := by
    simp [observe, hp, e.2.2.1, Except.toOption, eval]
  have alloc : allocator o.trees.tr = IRC.defaultConfig := by
    simp only [List.isEmpty_iff] at hr
    simp [allocator, Pipeline.allocatorOptions, hr, IRC.defaultConfig]
  obtain ⟨_, p, ht, ha, hv⟩ := compileExpanded_iff.mp (compileTyped_iff.mp hc).2.2
  let ds := Driver.FrontendHook.diagnosticLines (.ok (o.trees.tr, o.trees.diagnostics))
  refine ⟨by intro bad; subst sys; contradiction, .of_observe obs, typed,
    text, p, ds, Preprocess.run_sound hp, ?_, ha, hv⟩
  have frontendOk : Driver.FrontendHook.run {flags := (X86_64.options sys).flags}
      name text = .ok (o.trees.tr, o.trees.diagnostics) := e.1
  rw [traceResult, alloc] at ht
  unfold expand at ha
  simp only [X86_64.compilePreprocessed, hw, frontendOk,
    X86_64.compileCsyntax, ht, Pipeline.finish_csyntax, ha]
  rfl

end LCC.Integration
