/- Verified ARM lowering from Linear through Stacking and Asmgen. The target
   semantics is assembly before the expansion of pseudo-instructions. -/
import LCC.ARM.Backward
import LCC.ARM.ExternalProperties
import LCC.ARM.StackingCorrect
import LCC.ARM.ForwardSimulation

namespace LCC.ARM

open Smallstep

variable {cfg : Config} {ext : ExternalCall}

theorem Linear.semantics_receptive (E : ExternalOk ext) (p : Linear.Program) :
    Backward.Receptive (Adapter.Match (Genv.globalenv p).toSenv) (Linear.semantics cfg ext p) := by
  constructor
  · rintro s _ s₁ t₂ ⟨tr,hs,rfl⟩ matched
    obtain ⟨tr₂,rfl,hm⟩ := matched.elim
    have silent (he : tr = []) : ∃ s₂, (Linear.semantics cfg ext p).Step s (Adapter.trace tr₂) s₂ := by
      subst tr
      cases hm
      exact ⟨_,_,hs,rfl⟩
    cases hs with
    | exec_Lbuiltin s f sp rs m ef args res c vargs t vres rs' m' hargs hext hrs =>
      obtain ⟨v,m₂,h⟩ := E.receptive hext hm
      exact ⟨_,_,.exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ v _ m₂ hargs h rfl,rfl⟩
    | exec_function_external s ef args result rs₁ rs₂ m t m' hargs hext hrs =>
      obtain ⟨v,m₂,h⟩ := E.receptive hext hm
      exact ⟨_,_,.exec_function_external _ _ _ v _ _ _ _ m₂ hargs h rfl,rfl⟩
    | _ => exact silent rfl
  · rintro s _ s' ⟨tr,hs,rfl⟩
    simp only [Adapter.trace,List.length_map]
    cases hs with
    | exec_Lbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hext _ => exact E.single hext
    | exec_function_external _ _ _ _ _ _ _ _ _ _ hext _ => exact E.single hext
    | _ => exact Nat.zero_le _

namespace Asm

open Preg

variable {ge : Genv Fundef}

theorem internal_builtin {s : State} {f ef args res}
    (h : fetch ge s.rs = some (f,.Pbuiltin ef args res)) : internal_step cfg ge s = none := by
  simp only [internal_step,h,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem fetch_external {rs : Regset} {b : Block} {ef : ExternalFunction} (hpc : rs PC = .Vptr b 0)
    (hf : ge.find_funct_ptr b = some (.External ef)) : fetch ge rs = none := by
  simp [fetch,hpc,hf]

theorem internal_external {s : State} {b : Block} {ef : ExternalFunction} (hpc : s.rs PC = .Vptr b 0)
    (hf : ge.find_funct_ptr b = some (.External ef)) : internal_step cfg ge s = none := by
  simp [internal_step,fetch_external hpc hf]

theorem step_determinate (E : ExternalOk ext) {s s₁ s₂ : State} {t₁ t₂ : Trace}
    (h₁ : Step cfg ge ext s t₁ s₁) (h₂ : Step cfg ge ext s t₂ s₂) :
    MatchTraces ge.toSenv t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂) := by
  cases h₁ with
  | internal h₁ =>
    cases h₂ with
    | internal h₂ => exact ⟨.silent,fun _ => Option.some.inj (h₁.symm.trans h₂)⟩
    | builtin h => cases h₁.symm.trans (internal_builtin h)
    | external_fn hpc hf => cases h₁.symm.trans (internal_external hpc hf)
  | builtin h ha he =>
    cases h₂ with
    | internal h₂ => cases h₂.symm.trans (internal_builtin h)
    | builtin h' ha' he' =>
      cases h.symm.trans h'
      cases ha.symm.trans ha'
      obtain ⟨hm,eq⟩ := E.determinate he he'
      exact ⟨hm,fun e => by obtain ⟨rfl,rfl⟩ := eq e; rfl⟩
    | external_fn hpc hf => cases h.symm.trans (fetch_external hpc hf)
  | external_fn hpc hf ha he =>
    cases h₂ with
    | internal h₂ => cases h₂.symm.trans (internal_external hpc hf)
    | builtin h' => cases h'.symm.trans (fetch_external hpc hf)
    | external_fn hpc' hf' ha' he' =>
      cases hpc.symm.trans hpc'
      cases hf.symm.trans hf'
      cases ha.symm.trans ha'
      obtain ⟨hm,eq⟩ := E.determinate he he'
      exact ⟨hm,fun e => by obtain ⟨rfl,rfl⟩ := eq e; rfl⟩

theorem final_pc {s : State} {r : Int32} (h : final_state s = some r) : s.rs PC = .Vint 0 := by
  unfold final_state at h
  split at h
  · rename_i n _ hpc _
    split at h
    · rename_i eq; rw [hpc,eq]
    · contradiction
  · contradiction

theorem final_nostep {s s' : State} {r : Int32} {t : Trace} (h : final_state s = some r) :
    ¬ Step cfg ge ext s t s' := by
  have pc := final_pc h
  have none : fetch ge s.rs = none := by simp [fetch,pc]
  clear h
  intro st
  cases st with
  | internal h => simp [internal_step,none] at h
  | builtin h => cases none.symm.trans h
  | external_fn hpc => cases pc.symm.trans hpc

theorem semantics_determinate (E : ExternalOk ext) (p : Program) :
    Backward.Determinate (Adapter.Match (Genv.globalenv p).toSenv) (semantics cfg ext p) where
  sd_determ := by
    rintro s _ s₁ _ s₂ ⟨t₁,h₁,rfl⟩ ⟨t₂,h₂,rfl⟩
    obtain ⟨hm,eq⟩ := step_determinate E h₁ h₂
    exact ⟨⟨t₁,t₂,rfl,rfl,hm⟩,fun e => eq (Adapter.trace_injective e)⟩
  silent_right := Adapter.Match.silent_right
  silent_left := Adapter.Match.silent_left
  sd_initial_determ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)
  sd_final_nostep := by
    rintro s r h t s' ⟨tr,st,_⟩
    exact final_nostep h st
  sd_final_determ _ _ _ h₁ h₂ := Option.some.inj (h₁.symm.trans h₂)

end Asm

namespace LinearBackend

/-- Both passes use the same configuration: endianness, ABI, code size mode
    and target floating-point unit. -/
def compile (cfg : Config) (p : Linear.Program) : Res Asm.Program := do
  let mp ← Stacking.transf_program cfg p
  Asmgen.transf_program cfg mp

variable {p : Linear.Program} {tp : Asm.Program}

theorem compile_inv (h : compile cfg p = .ok tp) :
    ∃ mp, Stacking.transf_program cfg p = .ok mp ∧ Asmgen.transf_program cfg mp = .ok tp :=
  Res.bind_inversion h

theorem compile_forward (E : ExternalOk ext) (h : compile cfg p = .ok tp) :
    ForwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) := by
  obtain ⟨mp,stacked,generated⟩ := compile_inv h
  exact compose_forward_simulations (Stacking.transf_program_correct stacked E.typed E.injects)
    (Asmgen.transf_program_correct generated E.compatible)

theorem compile_senv (h : compile cfg p = .ok tp) :
    (Genv.globalenv tp).toSenv = (Genv.globalenv p).toSenv := by
  obtain ⟨mp,stacked,generated⟩ := compile_inv h
  exact (Asmgen.symbol_env_preserved generated).trans (Stacking.globalenv_preserved stacked).senv

theorem compile_backward (E : ExternalOk ext) (h : compile cfg p = .ok tp) :
    BackwardSimulation (Linear.semantics cfg ext p) (Asm.semantics cfg ext tp) := by
  have det := Asm.semantics_determinate (cfg := cfg) E tp
  rw [compile_senv h] at det
  exact Backward.forward_to_backward_simulation _ _ (compile_forward E h)
    (Linear.semantics_receptive E p) det

/-- Every behavior of the assembly program improves some behavior of the
    Linear program, which need be neither safe nor terminating. -/
theorem behavior_improves (E : ExternalOk ext) (h : compile cfg p = .ok tp)
    {b : ProgramBehavior} (target : ProgramBehaves (Asm.semantics cfg ext tp) b) :
    ∃ b', ProgramBehaves (Linear.semantics cfg ext p) b' ∧ LCC.behavior_improves b' b :=
  backward_simulation_behavior_improves (compile_backward E h) target

/-- For safe source programs the two sets of observable behaviors agree,
    including divergence and infinite reactive traces. -/
theorem same_behaviors (E : ExternalOk ext) (h : compile cfg p = .ok tp)
    (safe : ∀ b, ProgramBehaves (Linear.semantics cfg ext p) b → not_wrong b)
    (b : ProgramBehavior) :
    ProgramBehaves (Linear.semantics cfg ext p) b ↔ ProgramBehaves (Asm.semantics cfg ext tp) b :=
  ⟨fun s => forward_simulation_same_safe_behavior (compile_forward E h) s (safe b s),
   backward_simulation_same_safe_behavior (compile_backward E h) safe⟩

end LinearBackend
end LCC.ARM
