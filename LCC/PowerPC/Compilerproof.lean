/- Composition of the guarded Csyntax path and PowerPC decode-and-run result. -/
import LCC.PowerPC.Compiler
import LCC.PowerPC.Programproof
import LCC.Cfrontend.SimplExprproof
import LCC.Cfrontend.SimplLocalsproof
import LCC.Cfrontend.Cshmgenproof
import LCC.Cfrontend.Cminorgenproof

namespace LCC.PowerPC.Compiler

open Smallstep Asm

private theorem success_eq {α : Type} {x : Res α} {a : α} (h : success x = some a) :
    x = .ok a := by
  cases x <;> simp [success] at * <;> assumption

variable [ExternalCalls] [CompilerOptions] [SimplExpr.FreshIdentOracle]

theorem lower_correct (p : Csyntax.program) (q : Cminor.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (h : lower p = some q) :
    BackwardSimulation (Csem.semantics p) (Cminor.semantics q) := by
  simp only [lower, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, h₄⟩ := h
  have hf : ForwardSimulation (Cstrategy.semantics p) (Cminor.semantics q) := by
    apply compose_forward_simulations (SimplExprproof.transl_program_correct p p₁
      (SimplExprproof.transf_program_match (success_eq h₁)))
    apply compose_forward_simulations (SimplLocalsproof.transf_program_correct p₁ p₂
      (SimplLocalsproof.match_transf_program (success_eq h₂)))
    apply compose_forward_simulations (Cshmgenproof.transl_program_correct p₂ p₃
      (Cshmgenproof.transf_program_match (success_eq h₃)))
    exact Cminorgenproof.transl_program_correct p₃ q
      (Cminorgenproof.transf_program_match (success_eq h₄))
  have hr : StronglyReceptive (Cstrategy.semantics p) := by
    obtain ⟨recp, traces⟩ := Cstrategy.semantics_strongly_receptive p
    exact ⟨recp, fun s t s' hstep => traces s t s' hstep⟩
  have hd := Cminor.semantics_determinate q
  have hs := factor_backward_simulation (Cstrategy.strategy_simulation p)
    (Csem.semantics_single_events p) hr.ssr_well_behaved
  have hb := forward_to_backward_simulation _ _
    (factor_forward_simulation hf hd.sd_traces) (atomic_receptive hr) hd
  exact compose_backward_simulation hd.sd_traces hs hb

/-- End-to-end result from typed CompCert C to raw bytes, interpreted by
    the GPR word semantics. Other targets and unsupported C forms fail.
    This statement permits CompCert's usual refinement of undefined behavior. -/
theorem compile_correct (t : Target) (p : Csyntax.program) (image : List Byte)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hc : compile t p = some image) (rs : Regset) :
    ∃ rs', Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ∃ beh, ProgramBehaves (Csem.semantics p) beh ∧ behavior_improves beh (.Terminates E0 (rs' 3)) := by
  unfold compile at hc
  split at hc
  next => contradiction
  next =>
    split at hc
    next =>
      obtain ⟨q, hq, hmain⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨rs', hr, hp, hb⟩ := Main.compile_correct q image hmain rs
      exact ⟨rs', hr, hp, backward_simulation_behavior_improves (lower_correct p q hq) hb⟩
    next => contradiction

theorem compile_safe (t : Target) (p : Csyntax.program) (image : List Byte)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (hc : compile t p = some image)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    (rs : Regset) :
    ∃ rs', Encoding.runBytes image rs = some rs' ∧ Leaf.Preserves rs rs' Leaf.workRegs ∧
      ProgramBehaves (Csem.semantics p) (.Terminates E0 (rs' 3)) := by
  obtain ⟨rs', hr, hp, beh, hb, himp⟩ := compile_correct t p image hc rs
  refine ⟨rs', hr, hp, ?_⟩
  rcases himp with heq | ⟨_, hwrong, _⟩
  · exact heq ▸ hb
  · have h := hsafe beh hb
    rw [hwrong] at h
    exact False.elim h

end LCC.PowerPC.Compiler
