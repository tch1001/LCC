/- CompCert arm/Asmgenproof.v forward simulation. The source return
   transition is the sole stutter and decreases the state measure. -/
import LCC.ARM.Smallstep

namespace LCC.ARM

open Smallstep

variable {cfg : Config} {ext : ExternalCall} {te : Genv Asm.Fundef}

theorem Asm.Silent.star {s t} (h : Asm.Silent cfg te ext s t) :
    Star (Asm.common_step cfg ext) te s E0 t := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact .step ⟨[],step,rfl⟩ ih rfl

theorem Asm.Progress.plus {s t} (h : Asm.Progress cfg te ext s t) :
    Plus (Asm.common_step cfg ext) te s E0 t := by
  cases h with
  | cons step rest => exact .left ⟨[],step,rfl⟩ rest.star rfl

namespace Asmgen

variable {p : Mach.Program} {tp : Asm.Program}

theorem public_preserved (h : transf_program cfg p = .ok tp) (id : Ident) :
    (Adapter.symbols tp).public_symbol id = (Adapter.symbols p).public_symbol id := by
  have env := globalenv_preserved h
  rw [Adapter.public_lookup,Adapter.public_lookup,env.symbols,env.pub]

theorem transf_program_correct (h : transf_program cfg p = .ok tp)
    (compat : ExternalCompatible ext) :
    ForwardSimulation (Mach.semantics cfg ext p) (Asm.semantics cfg ext tp) := by
  apply forward_simulation_star (public_preserved h)
    (ExtMatch cfg (Genv.globalenv p) (Genv.globalenv tp))
    (fun _ init => ext_initial h init) (fun _ _ _ hm hf => ext_final hm hf) measure
  intro s tr s' step t hm
  obtain ⟨events,source,rfl⟩ := step
  have env := globalenv_preserved h
  classical
  by_cases hi : Internal (Genv.globalenv p) s
  · obtain ⟨rfl,progress⟩ := internal_progress env hi source hm
    rcases progress with ⟨out,steps,mt⟩ | ⟨lt,mt⟩
    · exact .inl ⟨out,steps.plus,mt⟩
    · exact .inr ⟨lt,rfl,mt⟩
  · obtain ⟨out,next,mt⟩ := external_progress env (symbol_env_preserved h) compat source hi hm
    exact .inl ⟨out,plus_one _ ⟨events,next,rfl⟩,mt⟩

/-- Safe source behaviors include finite termination, silent divergence
    and infinite reactive executions. -/
theorem safe_behavior_preserved (h : transf_program cfg p = .ok tp)
    (compat : ExternalCompatible ext) {beh : ProgramBehavior}
    (run : ProgramBehaves (Mach.semantics cfg ext p) beh) (safe : not_wrong beh) :
    ProgramBehaves (Asm.semantics cfg ext tp) beh :=
  forward_simulation_same_safe_behavior (transf_program_correct h compat) run safe

theorem behavior_improved (h : transf_program cfg p = .ok tp)
    (compat : ExternalCompatible ext) {beh : ProgramBehavior}
    (run : ProgramBehaves (Mach.semantics cfg ext p) beh) :
    ∃ beh', ProgramBehaves (Asm.semantics cfg ext tp) beh' ∧ behavior_improves beh beh' :=
  forward_simulation_behavior_improves (transf_program_correct h compat) run

/-- Internal programs never invoke either external-call rule. Their
    simulation is independent of the choice of external semantics. -/
theorem internal_program_correct (h : transf_program cfg p = .ok tp)
    (ok : CoreProgram (Genv.globalenv p)) (external : ExternalCall) :
    ForwardSimulation (Mach.semantics cfg external p) (Asm.semantics cfg external tp) := by
  apply forward_simulation_star (public_preserved h)
    (fun s t => Mach.WfState (Genv.globalenv p) s ∧
      ExtMatch cfg (Genv.globalenv p) (Genv.globalenv tp) s t)
    _ (fun _ _ _ hm hf => ext_final hm.2 hf) measure
  · intro s tr s' step t hm
    obtain ⟨events,source,rfl⟩ := step
    obtain ⟨rfl,progress⟩ := internal_progress (globalenv_preserved h)
      (ok.internal hm.1) source hm.2
    have wf := Mach.wf_step _ _ _ _ source hm.1
    rcases progress with ⟨out,steps,mt⟩ | ⟨lt,mt⟩
    · exact .inl ⟨out,steps.plus,wf,mt⟩
    · exact .inr ⟨lt,rfl,wf,mt⟩
  · intro s init
    obtain ⟨t,ht,hm⟩ := ext_initial h init
    exact ⟨t,ht,Mach.wf_initial _ _ init,hm⟩

end Asmgen
end LCC.ARM
