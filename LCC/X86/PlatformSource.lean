/-
  LCC — Lean C Compiler
  Preprocessed-source counterpart of PlatformCompiler.compileCsyntax.
  Linux, BSD and macOS share the x86-64 SysV entry point. The platform
  selection is used for both the frontend flags and the backend.
-/
import LCC.X86.PlatformCompiler

namespace LCC.X86_64

structure SysVUnit where
  translation : Driver.FrontendHook.Translation
  diagnostics : List String
  output : Output

/-- Compile an already preprocessed unit with the ordinary frontend and
    backend. Host preprocessing, tool invocation and linking stay outside
    this pure API. A Win64 unit must use a separate ABI path. -/
def compilePreprocessed (t : Target) (filename text : String) : Except String SysVUnit := do
  let .x86_64 sys := t | throw "expected an x86-64 SysV target"
  if win64 sys then throw "Cygwin requires the Win64 calling convention"
  let tr := Driver.FrontendHook.run {flags := (options sys).flags} filename text
  let .ok (u, _) := tr | throw (String.join (Driver.FrontendHook.diagnosticLines tr))
  let output ← compileCsyntax sys u.csyntax u.c2cState.atoms u.c2cState.decl_atom
  return ⟨u, Driver.FrontendHook.diagnosticLines tr, output⟩

theorem compilePreprocessed_spec {t : Target} {filename text : String} {u : SysVUnit}
    (h : compilePreprocessed t filename text = .ok u) :
    ∃ sys ds, t = .x86_64 sys ∧ sys ≠ .cygwin ∧
      Driver.FrontendHook.run {flags := (options sys).flags} filename text =
        .ok (u.translation, ds) ∧
      u.diagnostics = Driver.FrontendHook.diagnosticLines (.ok (u.translation, ds)) ∧
      compileCsyntax sys u.translation.csyntax u.translation.c2cState.atoms
        u.translation.c2cState.decl_atom = .ok u.output := by
  unfold compilePreprocessed at h
  split at h <;> try contradiction
  rename_i sys
  split at h <;> try contradiction
  rename_i hw
  dsimp only [bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i tr ds hs
  split at h <;> try contradiction
  rename_i out ho
  obtain rfl := Except.ok.inj h
  exact ⟨sys, ds, rfl, by intro e; subst sys; contradiction, hs,
    congrArg Driver.FrontendHook.diagnosticLines hs, ho⟩

/-- Successful preprocessed-source invocation identifies the exact
    frontend result and normal pipeline rendering. Semantic simulation
    runs from that Csyntax program to pre-expansion Asm. -/
theorem compilePreprocessed_correct [ExternalCalls] {t : Target} {filename text : String}
    {u : SysVUnit} [Cstrategy.StrategyDecisions (Csem.globalenv u.translation.csyntax)]
    (h : compilePreprocessed t filename text = .ok u) :
    (∃ sys ds, t = .x86_64 sys ∧ sys ≠ .cygwin ∧
      Driver.FrontendHook.run {flags := (options sys).flags} filename text =
        .ok (u.translation, ds) ∧
      Pipeline.compile_csyntax u.translation.csyntax u.translation.c2cState.atoms
        (options sys) u.translation.c2cState.decl_atom = .ok u.output.text) ∧
    Smallstep.BackwardSimulation
      (Csem.semantics u.translation.csyntax) (Asm.semantics u.output.program) := by
  obtain ⟨sys, ds, ht, hw, hf, _, hc⟩ := compilePreprocessed_spec h
  obtain ⟨_, hp, hsim⟩ := compileCsyntax_correct _ _ _ _ _ hc
  exact ⟨⟨sys, ds, ht, hw, hf, hp⟩, hsim⟩

end LCC.X86_64
