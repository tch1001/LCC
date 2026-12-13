/-
  Csyntax to Cminor execution and the guarded compiler. At the deployed
  target a successful interpreter result also gives a source behavior,
  subject to the ordinary C safety hypothesis. This result does not
  require the register allocator or other backend oracles to succeed.
-/
import LCC.Target.SimplExpr
import LCC.Target.SimplLocalsBackend

namespace LCC.Target.SimplExpr

open LCC.SimplExpr (FreshIdentOracle)
open Smallstep

variable [FreshIdentOracle]

theorem translProgram_correct [ExternalCalls] {p : Csyntax.program} {q : Clight.program}
    (h : translProgram built p = .ok q) :
    ForwardSimulation (Cstrategy.semantics p) (Clight.semantics1 q) := by
  rw [translProgram_built] at h
  exact SimplExprproof.transl_program_correct p q (SimplExprproof.transf_program_match h)

variable [CompilerOptions]

def lower (t : Target) (p : Csyntax.program) : Res LCC.Cminor.program := do
  let a ← translProgram t p
  let b ← SimplLocals.transfProgram t a
  let c ← Cshmgen.translProgram t b
  Cminorgen.translProgram t c

def execute (t : Target) (p : Csyntax.program) (input : Cminor.VolatileInput)
    (fuel : Nat) : Res (Option (Trace × Int32 × Mem)) := do
  let q ← lower t p
  return Cminor.executeStandard t q input fuel

theorem execute_sound {t : Target} {p : Csyntax.program} {input : Cminor.VolatileInput}
    {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem} (other : LCC.Cminor.genv → Cminor.Effects)
    (h : execute t p input fuel = .ok (some (tr,n,m))) :
    ∃ q, lower t p = .ok q ∧
      ProgramBehaves (Cminor.standardSemantics t other q) (.Terminates tr n) := by
  obtain ⟨q,hq,he⟩ := Res.bind_inversion h
  exact ⟨q,hq,Cminor.executeStandard_sound other (Res.ok.inj he)⟩

section Source
variable [ExternalCalls] {p : Csyntax.program} {q : LCC.Cminor.program}

theorem lower_forward (h : lower built p = .ok q) :
    ForwardSimulation (Cstrategy.semantics p) (LCC.Cminor.semantics q) := by
  obtain ⟨a, ha, hs⟩ := Res.bind_inversion h
  obtain ⟨b, hb, hs⟩ := Res.bind_inversion hs
  obtain ⟨c, hc, hq⟩ := Res.bind_inversion hs
  rw [← Cminor.standardSemantics_built]
  exact compose_forward_simulations (translProgram_correct ha)
    (compose_forward_simulations (SimplLocals.transfProgram_correct hb)
      (compose_forward_simulations (Cshmgen.translProgram_correct hc)
        (Cminorgen.translProgram_correct hq)))

variable [Cstrategy.StrategyDecisions (Csem.globalenv p)]

theorem lower_backward (h : lower built p = .ok q) :
    BackwardSimulation (Csem.semantics p) (LCC.Cminor.semantics q) := by
  have hd := LCC.Cminor.semantics_determinate q
  have hs : StronglyReceptive (Cstrategy.semantics p) := by
    obtain ⟨hr, ht⟩ := Cstrategy.semantics_strongly_receptive p
    exact ⟨hr, fun s t s' he => ht s t s' he⟩
  have hf := factor_forward_simulation (lower_forward h) hd.sd_traces
  have hb := forward_to_backward_simulation _ _ hf (atomic_receptive hs) hd
  have hsrc := factor_backward_simulation (Cstrategy.strategy_simulation p)
    (Csem.semantics_single_events p) hs.ssr_well_behaved
  exact compose_backward_simulation hd.sd_traces hsrc hb

variable {input : Cminor.VolatileInput} {fuel : Nat} {tr : Trace} {n : Int32} {m : Mem}

theorem execute_source (h : execute built p input fuel = .ok (some (tr,n,m))) :
    ∃ beh, ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates tr n) := by
  obtain ⟨r,hr,hb⟩ := execute_sound Cminor.effectsBuilt h
  rw [Cminor.standardSemantics_built] at hb
  exact backward_simulation_behavior_improves (lower_backward hr) hb

theorem execute_safe (h : execute built p input fuel = .ok (some (tr,n,m)))
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh) :
    ProgramBehaves (Csem.semantics p) (.Terminates tr n) := by
  obtain ⟨r,hr,hb⟩ := execute_sound Cminor.effectsBuilt h
  rw [Cminor.standardSemantics_built] at hb
  exact backward_simulation_same_safe_behavior (lower_backward hr) hsafe hb

end Source

variable [SelectOp.SymbolRelocationOracle] [Selection.IfConversionHeuristic]
  [RTLgen.BranchPredictionOracle] [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

def compileFor (t : Target) (cfg : Configuration.Config) (requested : Option String)
    (p : Csyntax.program) : Res Asm.program := do
  let q ← lower t p
  Cminor.compileFor t cfg requested q

theorem compileFor_iff [Compiler.CompilerPrinters] (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : Csyntax.program) (out : Asm.program) :
    compileFor t cfg requested p = .ok out ↔
      t = built ∧ cfg.target? = some t ∧ (∀ name ∈ requested, name ∈ t.names) ∧
        Compiler.transf_c_program p = .ok out := by
  constructor
  · intro h
    obtain ⟨q,hq,hc⟩ := Res.bind_inversion h
    obtain ⟨rfl,hcfg,hn,ho⟩ := (Cminor.compileFor_iff ..).mp hc
    obtain ⟨a,ha,hs⟩ := Res.bind_inversion hq
    obtain ⟨b,hb,hs⟩ := Res.bind_inversion hs
    obtain ⟨c,hc,hq⟩ := Res.bind_inversion hs
    rw [translProgram_built] at ha
    rw [SimplLocals.transfProgram_built] at hb
    rw [Cshmgen.translProgram_built] at hc
    rw [Cminorgen.translProgram_built] at hq
    refine ⟨rfl,hcfg,hn,?_⟩
    simp only [Compiler.transf_c_program, Compiler.transf_clight_program,
      Compiler.time, Compiler.print, ha, hb, hc, hq, ho, Res.bind_def, Res.bind]
  · rintro ⟨rfl, hcfg, hn, ho⟩
    simp only [Compiler.transf_c_program, Compiler.transf_clight_program,
      Compiler.time, Compiler.print] at ho
    obtain ⟨a,ha,hs⟩ := Res.bind_inversion ho
    obtain ⟨b,hb,hs⟩ := Res.bind_inversion hs
    obtain ⟨c,hc,hs⟩ := Res.bind_inversion hs
    obtain ⟨q,hq,ho⟩ := Res.bind_inversion hs
    simp only [compileFor, lower, translProgram_built, SimplLocals.transfProgram_built,
      Cshmgen.translProgram_built, Cminorgen.translProgram_built, ha, hb, hc, hq,
      Res.bind_def, Res.bind]
    exact (Cminor.compileFor_iff ..).mpr ⟨rfl, hcfg, hn, ho⟩

theorem compileFor_unsupported (t : Target) (cfg : Configuration.Config)
    (requested : Option String) (p : Csyntax.program) (ht : t ≠ built) :
    ∃ err, compileFor t cfg requested p = .error err := by
  cases he : compileFor t cfg requested p with
  | error e => exact ⟨e, rfl⟩
  | ok q => exact False.elim (ht ((compileFor_iff ..).mp he).1)

variable [ExternalCalls] {t : Target} {cfg : Configuration.Config} {requested : Option String}
  {p : Csyntax.program} {out : Asm.program}

theorem compileFor_simulation [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hc : compileFor t cfg requested p = .ok out) :
    BackwardSimulation (Csem.semantics p) (Asm.semantics out) := by
  obtain ⟨_, _, _, h⟩ := (compileFor_iff ..).mp hc
  exact Compiler.transf_c_program_correct p out h

theorem execute_compiled {input : Cminor.VolatileInput} {fuel : Nat} {tr : Trace}
    {n : Int32} {m : Mem} (hr : execute t p input fuel = .ok (some (tr, n, m)))
    (hc : compileFor t cfg requested p = .ok out) :
    ProgramBehaves (Asm.semantics out) (.Terminates tr n) := by
  obtain ⟨q, hq, ho⟩ := Res.bind_inversion hc
  simp only [execute, hq, Res.bind_def, Res.bind, Res.pure_def, Res.ok.injEq] at hr
  exact Cminor.execute_compiled hr ho

end LCC.Target.SimplExpr
