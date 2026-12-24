/-
  A process with more rights than the program needs.

  `Elf.zones` has the bytes of the segments and of the stack. Linux gives
  rights to whole pages, so a real process has more. For each of its behaviors
  the process with fewer rights has the same one, or it does the beginning of
  it and faults (`more_rights`). This is the converse of `less_rights`.
-/
import LCC.AArch64.Machine.Behaviors

namespace LCC.AArch64.Machine
open Smallstep SystemCalls

variable {zones zones' : Zones} {symbols : Senv.T} {start : MState}

theorem running_restrict {s s' : MState} {t : Trace} (h : (running zones' symbols start).Step s t s') (le : zones.Le zones') :
    (running zones symbols start).Step s t s' ∨ Faults zones s :=
  h.1.restrict.imp_left fun step => ⟨step, fun r ends => h.2 r (ends.mono le)⟩

theorem running_star_restrict (le : zones.Le zones') {s s' : MState} {t : Trace} (h : (running zones' symbols start).Star s t s') :
    (running zones symbols start).Star s t s' ∨ ∃ t₁ t₂ u, t = t₁ ** t₂ ∧ (running zones symbols start).Star s t₁ u ∧ Faults zones u := by
  induction h with
  | refl => exact .inl (.refl _)
  | @step _ _ _ t₁ _ _ step _ e ih =>
    subst e
    rcases running_restrict step le with step | fault
    · rcases ih with rest | ⟨t₃, t₄, u, rfl, rest, fault⟩
      · exact .inl (.step step rest rfl)
      · exact .inr ⟨t₁ ** t₃, t₄, u, (Eapp_assoc _ _ _).symm, .step step rest rfl, fault⟩
    · exact .inr ⟨E0, _, _, rfl, .refl _, fault⟩

theorem more_rights (le : zones.Le zones') {b : ProgramBehavior} (h : ProgramBehaves (running zones' symbols start) b) :
    ∃ b', ProgramBehaves (running zones symbols start) b' ∧
      (b' = b ∨ ∃ t u, b' = .GoesWrong t ∧ behavior_prefix t b ∧ (running zones symbols start).Star start t u ∧ Faults zones u) := by
  cases h with
  | program_goes_initially_wrong no => exact absurd rfl (no start)
  | program_runs s b init h =>
    cases init
    have make : ∀ {b}, StateBehaves (running zones symbols start) start b → ProgramBehaves (running zones symbols start) b := fun h =>
      .program_runs (L := running zones symbols start) start _ rfl h
    have halt : ∀ {t u}, (running zones symbols start).Star start t u → Faults zones u → behavior_prefix t b →
        ∃ b', ProgramBehaves (running zones symbols start) b' ∧
          (b' = b ∨ ∃ t u, b' = .GoesWrong t ∧ behavior_prefix t b ∧ (running zones symbols start).Star start t u ∧ Faults zones u) :=
      fun {t u} run fault begins => ⟨_, make (.state_goes_wrong (L := running zones symbols start) t u run (fun _ _ step => fault.stuck step.1)
        fun _ => fault.unfinished), .inr ⟨t, u, rfl, begins, run, fault⟩⟩
    cases h with
    | state_terminates t u r run final =>
      rcases running_star_restrict le run with run | ⟨t₁, t₂, v, rfl, run, fault⟩
      · by_cases allowed : Allowed zones u
        · exact ⟨_, make (.state_terminates (L := running zones symbols start) t u r run (final.restrict allowed)), .inl rfl⟩
        · exact halt run (.access allowed) ⟨.Terminates E0 r, by simp [behavior_app]⟩
      · exact halt run fault ⟨.Terminates t₂ r, rfl⟩
    | state_diverges t u run silent =>
      rcases running_star_restrict le run with run | ⟨t₁, t₂, v, rfl, run, fault⟩
      · by_cases fault : ∃ v, (running zones symbols start).Star u E0 v ∧ Faults zones v
        · obtain ⟨v, rest, fault⟩ := fault
          exact halt (star_trans _ run rest (E0_right _).symm) fault ⟨.Diverges E0, by simp [behavior_app]⟩
        · refine ⟨_, make (.state_diverges (L := running zones symbols start) t u run ?_), .inl rfl⟩
          apply ForeverSilent.coinduct (running zones symbols start).step (running zones symbols start).globalenv fun u =>
            (running zones' symbols start).ForeverSilent u ∧ ¬ ∃ v, (running zones symbols start).Star u E0 v ∧ Faults zones v
          · rintro u ⟨silent, on⟩
            obtain ⟨v, step, rest⟩ := foreverSilent_inv silent
            rcases running_restrict step le with step | fault
            · exact ⟨v, step, rest, fun ⟨w, run, fault⟩ => on ⟨w, .step step run rfl, fault⟩⟩
            · exact absurd ⟨u, .refl _, fault⟩ on
          · exact ⟨silent, fault⟩
      · exact halt run fault ⟨.Diverges t₂, rfl⟩
    | state_reacts T react =>
      by_cases fault : ∃ t T' v, T = t *** T' ∧ (running zones symbols start).Star start t v ∧ Faults zones v
      · obtain ⟨t, T', v, rfl, run, fault⟩ := fault
        exact halt run fault ⟨.Reacts T', rfl⟩
      · refine ⟨_, make (.state_reacts (L := running zones symbols start) T ?_), .inl rfl⟩
        apply ForeverReactive.coinduct (running zones symbols start).step (running zones symbols start).globalenv fun u T =>
          (running zones' symbols start).ForeverReactive u T ∧
            ¬ ∃ t T' v, T = t *** T' ∧ (running zones symbols start).Star u t v ∧ Faults zones v
        · rintro u T ⟨react, on⟩
          obtain ⟨v, t, T', run, ne, rest, rfl⟩ := foreverReactive_inv react
          rcases running_star_restrict le run with run | ⟨t₁, t₂, w, rfl, run, fault⟩
          · refine ⟨v, t, T', run, ne, ⟨rest, ?_⟩, rfl⟩
            rintro ⟨t₁, T₁, w, rfl, run', fault⟩
            exact on ⟨t ** t₁, T₁, w, (Eappinf_assoc _ _ _).symm, star_trans _ run run' rfl, fault⟩
          · exact absurd ⟨t₁, t₂ *** T', w, Eappinf_assoc _ _ _, run, fault⟩ on
        · exact ⟨react, fault⟩
    | state_goes_wrong t u run stuck last =>
      rcases running_star_restrict le run with run | ⟨t₁, t₂, v, rfl, run, fault⟩
      · exact ⟨_, make (.state_goes_wrong (L := running zones symbols start) t u run (fun t' u' step => stuck t' u' (running_mono le step))
          fun r ends => last r (ends.mono le)), .inl rfl⟩
      · exact halt run fault ⟨.GoesWrong t₂, rfl⟩

end LCC.AArch64.Machine
