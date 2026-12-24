/-
  A determinate program that terminates in one world has no other behavior
  in this world. A world fixes the answers of the environment, as in
  common/Determinism.v.
-/
import LCC.Common.Determinism

namespace LCC
open Smallstep

variable {L : Semantics} {s s' : L.State} {b : ProgramBehavior} {t : Trace} {r : Int32} {w w' : World}

/-- The first step of a behavior. -/
theorem StateBehaves.first (h : StateBehaves L s b) :
    (∃ r, L.final_state s r ∧ b = .Terminates E0 r) ∨
    (nostep L.step L.globalenv s ∧ (∀ r, ¬ L.final_state s r) ∧ b = .GoesWrong E0) ∨
    ∃ t s' b', L.Step s t s' ∧ StateBehaves L s' b' ∧ b = behavior_app t b' := by
  cases h with
  | state_terminates t s' r run final =>
    cases run with
    | refl => exact .inl ⟨r, final, rfl⟩
    | step h rest e => subst e; exact .inr (.inr ⟨_, _, _, h, .state_terminates _ _ _ rest final, rfl⟩)
  | state_diverges t s' run silent =>
    cases run with
    | refl =>
      change Smallstep.ForeverSilent L.step L.globalenv s at silent
      cases silent with
      | intro h rest => exact .inr (.inr ⟨_, _, _, h, .state_diverges _ _ (.refl _) rest, rfl⟩)
    | step h rest e => subst e; exact .inr (.inr ⟨_, _, _, h, .state_diverges _ _ rest silent, rfl⟩)
  | state_goes_wrong t s' run stuck final =>
    cases run with
    | refl => exact .inr (.inl ⟨stuck, final, rfl⟩)
    | step h rest e => subst e; exact .inr (.inr ⟨_, _, _, h, .state_goes_wrong _ _ rest stuck final, rfl⟩)
  | state_reacts T react =>
    change Smallstep.ForeverReactive L.step L.globalenv s T at react
    cases react with
    | intro run ne react =>
      cases run with
      | refl => exact absurd rfl ne
      | step h rest e =>
        subst e
        exact .inr (.inr ⟨_, _, _, h, .state_reacts _ (star_forever_reactive _ rest react),
          congrArg ProgramBehavior.Reacts (Eappinf_assoc ..)⟩)

theorem possible_behavior_app (h : possible_behavior w (behavior_app t b)) :
    ∃ w', PossibleTrace w t w' ∧ possible_behavior w' b := by
  cases b with
  | Terminates | Diverges | GoesWrong =>
    obtain ⟨_, h⟩ := h
    obtain ⟨w₁, h₁, h₂⟩ := possible_trace_app_inv h
    exact ⟨w₁, h₁, _, h₂⟩
  | Reacts T => exact possible_traceinf_app_inv h

theorem Star.only (D : Determinate L) (run : L.Star s t s') (final : L.final_state s' r)
    (possible : PossibleTrace w t w') (h : StateBehaves L s b) (hb : possible_behavior w b) :
    b = .Terminates t r := by
  induction run generalizing w b with
  | refl s =>
    rcases h.first with ⟨r', final', rfl⟩ | ⟨_, no, _⟩ | ⟨_, _, _, step, _⟩
    · rw [D.sd_final_determ _ _ _ final final']
    · exact absurd final (no r)
    · exact absurd step (D.sd_final_nostep _ _ final _ _)
  | step step rest e ih =>
    subst e
    obtain ⟨w₁, here, later⟩ := possible_trace_app_inv possible
    rcases h.first with ⟨r', final', _⟩ | ⟨no, _⟩ | ⟨t', s₂, b', step', h', rfl⟩
    · exact absurd step (D.sd_final_nostep _ _ final' _ _)
    · exact absurd step (no _ _)
    · obtain ⟨w₂, here', later'⟩ := possible_behavior_app hb
      obtain ⟨m, same⟩ := D.sd_determ _ _ _ _ _ step step'
      obtain ⟨rfl, rfl⟩ := match_possible_traces m here here'
      cases same rfl
      rw [ih final later h' later']
      rfl

theorem terminates_only (D : Determinate L) (h : ProgramBehaves L (.Terminates t r))
    (possible : PossibleTrace w t w') (hb : ProgramBehaves L b) (allowed : possible_behavior w b) :
    b = .Terminates t r := by
  cases h with
  | program_runs s _ init run =>
    cases run with
    | state_terminates _ s' _ run final =>
      cases hb with
      | program_runs s₂ _ init' h =>
        cases D.sd_initial_determ _ _ init init'
        exact Star.only D run final possible h allowed
      | program_goes_initially_wrong no => exact absurd init (no s)

end LCC
