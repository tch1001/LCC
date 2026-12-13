/-
  Clight (before local simplification) to the target Cminor interpreter
  or the guarded compiler. The deployed endpoint is exactly the ordinary
  compiler's Clight entry point.
-/
import LCC.Target.SimplLocals
import LCC.Target.CshmgenBackend

namespace LCC.Target.SimplLocals

variable [CompilerOptions]

theorem transfProgram_correct [ExternalCalls] {p q : Clight.program}
    (h : transfProgram built p = .ok q) :
    Smallstep.ForwardSimulation (Clight.semantics1 p) (Clight.semantics2 q) := by
  rw [transfProgram_built] at h
  exact SimplLocalsproof.transf_program_correct p q (SimplLocalsproof.match_transf_program h)

def execute (t : Target) (p : Clight.program) (input : Cminor.VolatileInput)
    (fuel : Nat) : Res (Option (Trace × Int32 × Mem)) := do
  let q ← transfProgram t p
  Cshmgen.execute t q input fuel

theorem execute_sound {t : Target} {p : Clight.program} {input : Cminor.VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem} (other : LCC.Cminor.genv → Cminor.Effects)
    (h : execute t p input fuel = .ok (some (tr,n,m))) :
    ∃ q r s, transfProgram t p = .ok q ∧ Cshmgen.translProgram t q = .ok r ∧
      Cminorgen.translProgram t r = .ok s ∧
      ProgramBehaves (Cminor.standardSemantics t other s) (.Terminates tr n) := by
  obtain ⟨q,hq,he⟩ := Res.bind_inversion h
  obtain ⟨r,s,hr,hs,hb⟩ := Cshmgen.execute_sound other he
  exact ⟨q,r,s,hq,hr,hs,hb⟩

variable [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

def compileFor (t : Target) (cfg : Configuration.Config) (requested : Option String)
    (p : Clight.program) : Res Asm.program := do
  let q ← transfProgram t p
  Cshmgen.compileFor t cfg requested q

theorem compileFor_iff [Compiler.CompilerPrinters] (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : Clight.program) (out : Asm.program) :
    compileFor t cfg requested p = .ok out ↔
      t = built ∧ cfg.target? = some t ∧ (∀ name ∈ requested, name ∈ t.names) ∧
        Compiler.transf_clight_program p = .ok out := by
  constructor
  · intro h
    obtain ⟨q, hq, hc⟩ := Res.bind_inversion h
    obtain ⟨rfl, hcfg, hn, r, s, hr, hs, ho⟩ := (Cshmgen.compileFor_iff ..).mp hc
    rw [transfProgram_built] at hq
    refine ⟨rfl, hcfg, hn, ?_⟩
    simp only [Compiler.transf_clight_program, Compiler.print, Compiler.time,
      hq, hr, hs, ho, Res.bind_def, Res.bind]
  · rintro ⟨rfl, hcfg, hn, ho⟩
    obtain ⟨q, hq, hr⟩ := Res.bind_inversion ho
    obtain ⟨r, hr, hs⟩ := Res.bind_inversion hr
    obtain ⟨s, hs, he⟩ := Res.bind_inversion hs
    simp only [Compiler.print, Compiler.time] at hq hr hs
    simp only [compileFor, transfProgram_built, hq, Res.bind_def, Res.bind]
    exact (Cshmgen.compileFor_iff ..).mpr ⟨rfl, hcfg, hn, r, s, hr, hs, he⟩

variable [ExternalCalls] {t : Target} {cfg : Configuration.Config} {requested : Option String}
  {p : Clight.program} {out : Asm.program}

theorem compileFor_simulation (hc : compileFor t cfg requested p = .ok out) :
    Smallstep.ForwardSimulation (Clight.semantics1 p) (Asm.semantics out) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  obtain ⟨rfl, _⟩ := (Cshmgen.compileFor_iff ..).mp ho
  exact Smallstep.compose_forward_simulations (transfProgram_correct hq)
    (Cshmgen.compileFor_simulation ho)

theorem execute_compiled {input : Cminor.VolatileInput} {fuel : Nat} {tr : Trace}
    {n : Int32} {m : Mem} (hr : execute t p input fuel = .ok (some (tr, n, m)))
    (hc : compileFor t cfg requested p = .ok out) :
    ProgramBehaves (Asm.semantics out) (.Terminates tr n) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  simp only [execute, hq, Res.bind_def, Res.bind] at hr
  exact Cshmgen.execute_compiled hr ho

end LCC.Target.SimplLocals
