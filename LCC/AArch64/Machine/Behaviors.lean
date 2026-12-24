/-
  Behaviors of processes, and of semantics that end with `exit`.

  * `ending_backward`: a backward simulation is still one if `exit` ends both
    executions.
  * `stuck_only`: a determinate execution that cannot go on after a trace has
    no other behavior that begins with this trace.
  * `less_rights`: a process with fewer rights to memory behaves as one with
    more, or it faults.
-/
import LCC.AArch64.Machine.Overflow
import LCC.Common.Behaviors

namespace LCC.AArch64.Machine
open Smallstep SystemCalls

/-! ## Beginnings of behaviors -/

theorem app_cons {e e' : Event} {t t' : Trace} {b b' : ProgramBehavior}
    (h : behavior_app (e :: t) b = behavior_app (e' :: t') b') : e = e' ∧ behavior_app t b = behavior_app t' b' := by
  rw [show e :: t = [e] ** t from rfl, show e' :: t' = [e'] ** t' from rfl, behavior_app_assoc, behavior_app_assoc] at h
  generalize behavior_app t b = c at h ⊢
  generalize behavior_app t' b' = c' at h ⊢
  cases c <;> cases c' <;> simp only [behavior_app, ProgramBehavior.Terminates.injEq, ProgramBehavior.Diverges.injEq,
    ProgramBehavior.Reacts.injEq, ProgramBehavior.GoesWrong.injEq, reduceCtorEq] at h ⊢
  case Reacts.Reacts T T' => exact ⟨congrFun h 0, funext fun n => congrFun h (n + 1)⟩
  all_goals simpa [Eapp, and_assoc] using h

theorem app_cancel {t : Trace} {b b' : ProgramBehavior} (h : behavior_app t b = behavior_app t b') : b = b' := by
  induction t with
  | nil => exact (behavior_app_E0 b).symm.trans (h.trans (behavior_app_E0 b'))
  | cons e t ih => exact ih (app_cons h).2

/-- Two beginnings of the same behavior. -/
theorem prefixes {t t' : Trace} {b b' : ProgramBehavior} (h : behavior_app t b = behavior_app t' b') :
    (∃ u, t = t' ++ u) ∨ ∃ u, t' = t ++ u := by
  induction t generalizing t' b b' with
  | nil => exact .inr ⟨t', rfl⟩
  | cons e t ih =>
    cases t' with
    | nil => exact .inl ⟨_, rfl⟩
    | cons e' t' =>
      obtain ⟨rfl, rest⟩ := app_cons h
      rcases ih rest with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact .inl ⟨u, rfl⟩
      · exact .inr ⟨u, rfl⟩

/-- A beginning of a behavior is one of what it improves, unless that has
    gone wrong before. -/
theorem beginning {t : Trace} {b b' : ProgramBehavior} (h : behavior_improves b b') (begins : behavior_prefix t b') :
    behavior_prefix t b ∨ ∃ t' u, b = .GoesWrong t' ∧ t = t' ++ u := by
  rcases h with rfl | ⟨t', wrong, b₁, e⟩
  · exact .inl begins
  · obtain ⟨b₂, e'⟩ := begins
    rcases prefixes (e'.symm.trans e) with ⟨u, e⟩ | ⟨u, e⟩
    · exact .inr ⟨t', u, wrong, e⟩
    · exact .inl ⟨.GoesWrong u, by rw [wrong, e]; rfl⟩

theorem beginning_kept {t : Trace} {b b' : ProgramBehavior} (h : behavior_improves b b') (begins : behavior_prefix t b) :
    behavior_prefix t b' := by
  rcases h with rfl | ⟨t', rfl, b₁, rfl⟩
  · exact begins
  · obtain ⟨b₂, e⟩ := begins
    cases b₂ <;> cases e
    exact ⟨_, behavior_app_assoc _ _ _⟩

theorem prefix_trans {t u : Trace} {b : ProgramBehavior} (h : behavior_prefix (t ** u) b) : behavior_prefix t b := by
  obtain ⟨b', rfl⟩ := h
  exact ⟨behavior_app u b', behavior_app_assoc _ _ _⟩

/-! ## Infinite executions -/

theorem forever_silent_imp {G S : Type} {step step' : G → S → Trace → S → Prop} {g : G} {s : S}
    (sub : ∀ s t s', step g s t s' → step' g s t s') (h : ForeverSilent step g s) : ForeverSilent step' g s := by
  apply ForeverSilent.coinduct step' g (ForeverSilent step g)
  · intro s h
    obtain ⟨s', first, rest⟩ := foreverSilent_inv h
    exact ⟨s', sub _ _ _ first, rest⟩
  · exact h

theorem forever_reactive_imp {G S : Type} {step step' : G → S → Trace → S → Prop} {g : G} {s : S} {T : TraceInf}
    (sub : ∀ s t s', step g s t s' → step' g s t s') (h : ForeverReactive step g s T) : ForeverReactive step' g s T := by
  apply ForeverReactive.coinduct step' g (ForeverReactive step g)
  · intro s T h
    obtain ⟨s', t, T', first, ne, rest, e⟩ := foreverReactive_inv h
    exact ⟨s', t, T', first.imp sub, ne, rest, e⟩
  · exact h

/-! ## One behavior -/

/-- The first step of a behavior. -/
theorem behaves_step {L : Semantics} {s s' : L.State} {t : Trace} {b : ProgramBehavior} (h : StateBehaves L s b)
    (step : L.Step s t s') (unfinished : ∀ r, ¬ L.final_state s r) :
    ∃ t₁ s₁ b₁, L.Step s t₁ s₁ ∧ StateBehaves L s₁ b₁ ∧ b = behavior_app t₁ b₁ := by
  cases h with
  | state_terminates _ u r run final =>
    cases run with
    | refl => exact absurd final (unfinished r)
    | step first rest e => subst e; exact ⟨_, _, _, first, .state_terminates _ _ _ rest final, rfl⟩
  | state_diverges _ u run silent =>
    cases run with
    | refl =>
      obtain ⟨u', first, rest⟩ := foreverSilent_inv silent
      exact ⟨_, _, _, first, .state_diverges _ _ (.refl _) rest, rfl⟩
    | step first rest e => subst e; exact ⟨_, _, _, first, .state_diverges _ _ rest silent, rfl⟩
  | state_reacts T react =>
    obtain ⟨u, t', T', run, ne, rest, rfl⟩ := foreverReactive_inv react
    cases run with
    | refl => exact absurd rfl ne
    | step first more e =>
      subst e
      refine ⟨_, _, .Reacts (_ *** T'), first, .state_reacts _ (star_forever_reactive L.step more rest), ?_⟩
      rw [behavior_app, Eappinf_assoc]
  | state_goes_wrong _ u run stuck last =>
    cases run with
    | refl => exact absurd step (stuck _ _)
    | step first rest e => subst e; exact ⟨_, _, _, first, .state_goes_wrong _ _ rest stuck last, rfl⟩

/-- If an execution cannot go on after the trace `t`, then `t` is all of a
    behavior that begins with it. -/
theorem stuck_only {L : Semantics} (det : Determinate L) {s u : L.State} {t : Trace} (run : L.Star s t u)
    (stuck : ∀ t s', ¬ L.Step u t s') (unfinished : ∀ r, ¬ L.final_state u r) {b : ProgramBehavior} (h : StateBehaves L s b)
    (begins : behavior_prefix t b) : b = .GoesWrong t := by
  induction run generalizing b with
  | refl s =>
    cases h with
    | state_terminates _ u r run final =>
      cases run with
      | refl => exact absurd final (unfinished r)
      | step first => exact absurd first (stuck _ _)
    | state_diverges _ u run silent =>
      cases run with
      | refl => obtain ⟨_, first, -⟩ := foreverSilent_inv silent; exact absurd first (stuck _ _)
      | step first => exact absurd first (stuck _ _)
    | state_reacts T react =>
      obtain ⟨u, t', T', run, ne, -, -⟩ := foreverReactive_inv react
      cases run with
      | refl => exact absurd rfl ne
      | step first => exact absurd first (stuck _ _)
    | state_goes_wrong _ u run =>
      cases run with
      | refl => rfl
      | step first => exact absurd first (stuck _ _)
  | @step s s₁ u t₁ t₂ t step rest e ih =>
    subst e
    obtain ⟨t₁', s₁', b₁, step', h', rfl⟩ := behaves_step h step fun r final => det.sd_final_nostep s r final _ _ step
    obtain ⟨b', e⟩ := begins
    obtain ⟨m, same⟩ := det.sd_determ _ _ _ _ _ step step'
    have one := det.sd_traces _ _ _ step
    have : t₁ = t₁' := by
      rw [behavior_app_assoc] at e
      cases m <;> first
        | rfl
        | (have e := (app_cons e).1; injection e; simp_all)
    subst this
    cases same rfl
    rw [behavior_app_assoc] at e
    have := ih stuck unfinished h' ⟨b', app_cancel e⟩
    rw [this]
    rfl

/-! ## Ending with `exit` -/

/-- An event of `exit` is a call with one integer, and the only event of a step. -/
def PlainExit (L : Semantics) : Prop :=
  ∀ s t s', L.Step s t s' → ∀ e ∈ t, isExit e = true → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer]

theorem ending_backward {L₁ L₂ : Semantics} (sim : BackwardSimulation L₁ L₂) (plain : PlainExit L₂) :
    BackwardSimulation (ending L₁) (ending L₂) := by
  obtain ⟨Index, order, R, P⟩ := sim
  refine ⟨Index, order, R, P.bsim_order_wf, P.bsim_initial_states_exist, P.bsim_match_initial_states, ?_, ?_, ?_, P.bsim_public_preserved⟩
  · rintro i s u r m ok (⟨n, final, e⟩ | ⟨answer, u', step⟩)
    · obtain ⟨s', run, final'⟩ := P.bsim_match_final_states i s u n m (safe_ending ok) final
      exact ⟨s', ending_star run (by simp [E0]), .inl ⟨n, final', e⟩⟩
    · obtain ⟨i', s', run, -⟩ := P.bsim_simulation u _ _ step i s m (safe_ending ok)
      have run := run.elim (plus_star _) (·.1)
      obtain ⟨a, b, run, last⟩ := star_event run
      exact ⟨a, ending_star run (by simp [E0]), .inr ⟨_, b, last⟩⟩
  · intro i s u m ok
    rcases P.bsim_progress i s u m (safe_ending ok) with ⟨r, final⟩ | ⟨t, u', step⟩
    · exact .inl ⟨_, .inl ⟨r, final, rfl⟩⟩
    · by_cases no : ∀ e ∈ t, isExit e = false
      · exact .inr ⟨t, u', step, no⟩
      · simp only [Classical.not_forall, Bool.not_eq_false] at no
        obtain ⟨e, he, exit⟩ := no
        obtain ⟨r, answer, rfl⟩ := plain _ _ _ step e he exit
        exact .inl ⟨r, .inr ⟨answer, u', step⟩⟩
  · rintro u t u' ⟨step, no⟩ i s m ok
    obtain ⟨i', s', run, m'⟩ := P.bsim_simulation u t u' step i s m (safe_ending ok)
    refine ⟨i', s', ?_, m'⟩
    rcases run with run | ⟨run, less⟩
    · exact .inl (ending_plus run no)
    · exact .inr ⟨ending_star run no, less⟩

theorem isExit_syscall {name : String} {args : List Eventval} {r : Eventval} (h : isExit (.Event_syscall name args r) = true) :
    name = "exit" := by simpa [isExit] using h

attribute [local instance] SystemCalls.externalCalls in
theorem call_exits {ef : ExternalFunction} {ge : Senv.T} {vs : List Val} {m m' : Mem} {t : Trace} {v : Val}
    (h : external_call ef ge vs m t v m') : ∀ e ∈ t, isExit e = true → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer] := by
  have service : ∀ name sg, SystemCalls.function name sg ge vs m t v m' →
      ∀ e ∈ t, isExit e = true → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer] := by
    intro name sg h
    cases extra : ExtraBuiltin.lookup name sg with
    | some b =>
      rw [function_extra extra] at h
      cases h
      intro e he
      cases he
    | none =>
      rw [function_call extra] at h
      cases h with
      | intro sv args r m ok len =>
        intro e he exit
        cases List.mem_singleton.mp he
        cases isExit_syscall exit
        simp only [SystemCalls.service, String.reduceEq, if_false, if_true] at ok
        split at ok <;> cases ok
        rename_i ok
        rw [(takes_ok ok).1] at len
        obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp len
        exact ⟨_, _, rfl⟩
  have none : t = E0 → ∀ e ∈ t, isExit e = true → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer] := by
    rintro rfl e he
    cases he
  have other : ∀ e₀, isExit e₀ = false → t = [e₀] → ∀ e ∈ t, isExit e = true → ∃ r answer, t = [.Event_syscall "exit" [.EVint r] answer] := by
    rintro e₀ no rfl e he exit
    cases List.mem_singleton.mp he
    rw [no] at exit
    contradiction
  cases ef with
  | EF_external name sg => exact service name sg h
  | EF_builtin name sg | EF_runtime name sg =>
    change builtin_or_external_sem name sg _ _ _ _ _ _ at h
    unfold builtin_or_external_sem at h
    cases known : lookup_builtin standard_builtin_sig name sg standard_builtin_table with
    | some _ => rw [known] at h; cases h; exact none rfl
    | none => rw [known] at h; exact service name sg h
  | EF_vload chunk =>
    have h : VolatileLoadSem chunk _ vs m t v m' := h
    cases h with
    | intro _ _ _ _ _ load =>
      cases load with
      | volatile_load_vol => exact fun e he exit => by cases List.mem_singleton.mp he; cases exit
      | volatile_load_nonvol => exact fun e he => by cases he
  | EF_vstore chunk =>
    have h : VolatileStoreSem chunk _ vs m t v m' := h
    cases h with
    | intro _ _ _ _ _ _ store => cases store <;> first | exact none rfl | exact other _ rfl rfl
  | EF_annot _ text targs =>
    have h : ExtcallAnnotSem text targs _ vs m t v m' := h
    cases h
    exact other _ rfl rfl
  | EF_annot_val _ text targ =>
    have h : ExtcallAnnotValSem text targ _ vs m t v m' := h
    cases h
    exact other _ rfl rfl
  | EF_inline_asm text sg _ => exact False.elim h
  | EF_malloc => have h : ExtcallMallocSem _ vs m t v m' := h; cases h; exact none rfl
  | EF_free => have h : ExtcallFreeSem _ vs m t v m' := h; cases h <;> exact none rfl
  | EF_memcpy sz al => have h : ExtcallMemcpySem sz al _ vs m t v m' := h; cases h; exact none rfl
  | EF_debug => have h : ExtcallDebugSem _ vs m t v m' := h; cases h; exact none rfl

/-! ## Rights -/

variable {zones zones' : Zones} {symbols : Senv.T} {start : MState}

/-- A process behaves as one with more rights, or it does the same up to a
    point at which it faults. -/
theorem less_rights (le : zones.Le zones') {b : ProgramBehavior} (h : ProgramBehaves (running zones symbols start) b) :
    ∃ b', ProgramBehaves (running zones' symbols start) b' ∧
      (b = b' ∨ ∃ t u, b = .GoesWrong t ∧ behavior_prefix t b' ∧ (running zones symbols start).Star start t u ∧ Faults zones u) := by
  have sub := fun s t s' => running_mono (symbols := symbols) (start := start) le (s := s) (s' := s') (t := t)
  cases h with
  | program_goes_initially_wrong no => exact absurd rfl (no start)
  | program_runs s b init h =>
    cases init
    cases h with
    | state_terminates t u r run final =>
      exact ⟨_, .program_runs (L := running zones' symbols start) start _ rfl
        (.state_terminates (L := running zones' symbols start) t u r (running_star_mono le run) (final.mono le)), .inl rfl⟩
    | state_diverges t u run silent =>
      exact ⟨_, .program_runs (L := running zones' symbols start) start _ rfl
        (.state_diverges (L := running zones' symbols start) t u (running_star_mono le run) (forever_silent_imp sub silent)), .inl rfl⟩
    | state_reacts T react =>
      exact ⟨_, .program_runs (L := running zones' symbols start) start _ rfl
        (.state_reacts (L := running zones' symbols start) T (forever_reactive_imp sub react)), .inl rfl⟩
    | state_goes_wrong t u run stuck last =>
      by_cases fault : Faults zones u
      · obtain ⟨b, hb⟩ := state_behaves_exists (L := running zones' symbols start) u
        exact ⟨_, .program_runs (L := running zones' symbols start) start _ rfl
          (state_behaves_app (running zones' symbols start) (running_star_mono le run) hb), .inr ⟨t, u, rfl, ⟨b, rfl⟩, run, fault⟩⟩
      · have allowed : Allowed zones u := Classical.byContradiction fun h => fault (.access h)
        refine ⟨_, .program_runs (L := running zones' symbols start) start _ rfl
          (.state_goes_wrong (L := running zones' symbols start) t u (running_star_mono le run) (fun t' u' step => ?_) fun r ends => last r (ends.restrict allowed)), .inl rfl⟩
        rcases step.1.restrict (zones := zones) with step' | h
        · exact stuck t' u' ⟨step', fun r ends => step.2 r (ends.mono le)⟩
        · exact fault h

end LCC.AArch64.Machine
