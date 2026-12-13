/-
  Deploy the checked stack lowering followed by the validated backend.
  This path accepts only the deployed target and matching configuration.
-/
import LCC.Target.Cminorgen
import LCC.Target.Backend

namespace LCC.Target.Cminorgen

variable [CompilerOptions] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle] [Allocation.RegallocOracle]

def compileFor (t : Target) (cfg : Configuration.Config) (requested : Option String)
    (p : Csharpminor.program) : Res Asm.program := do
  let q ← translProgram t p
  Cminor.compileFor t cfg requested q

theorem compileFor_iff [Compiler.CompilerPrinters] (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : Csharpminor.program) (out : Asm.program) :
    compileFor t cfg requested p = .ok out ↔
      t = built ∧ cfg.target? = some t ∧ (∀ name ∈ requested, name ∈ t.names) ∧
      ∃ q, LCC.Cminorgen.transl_program p = .ok q ∧ Compiler.transf_cminor_program q = .ok out := by
  constructor
  · intro h
    obtain ⟨q, hq, hc⟩ := Res.bind_inversion h
    obtain ⟨rfl, hcfg, hn, ho⟩ := (Cminor.compileFor_iff ..).mp hc
    exact ⟨rfl, hcfg, hn, q, hq, ho⟩
  · rintro ⟨rfl, hcfg, hn, q, hq, ho⟩
    simp only [compileFor, translProgram_built, hq, Res.bind_def, Res.bind]
    exact (Cminor.compileFor_iff ..).mpr ⟨rfl, hcfg, hn, ho⟩

variable [ExternalCalls] {t : Target} {cfg : Configuration.Config} {requested : Option String}
  {p : Csharpminor.program} {out : Asm.program}

theorem compileFor_simulation (hc : compileFor t cfg requested p = .ok out) :
    Smallstep.ForwardSimulation (Csharpminor.semantics p) (Asm.semantics out) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  obtain ⟨rfl, _⟩ := (Cminor.compileFor_iff ..).mp ho
  exact Smallstep.compose_forward_simulations (translProgram_correct hq)
    (Cminor.compileFor_simulation ho)

theorem execute_compiled {input : Cminor.VolatileInput} {fuel : Nat} {tr : Trace}
    {n : Int32} {m : Mem} (hr : execute t p input fuel = .ok (some (tr, n, m)))
    (hc : compileFor t cfg requested p = .ok out) :
    ProgramBehaves (Asm.semantics out) (.Terminates tr n) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  simp only [execute, hq, Res.bind_def, Res.bind, Res.pure_def, Res.ok.injEq] at hr
  exact Cminor.execute_compiled hr ho

end LCC.Target.Cminorgen
