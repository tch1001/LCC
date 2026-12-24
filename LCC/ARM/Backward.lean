/- From forward to backward simulations, with the relation between
   competing traces as a parameter.

   The common construction (`Smallstep.forward_to_backward_simulation`)
   states receptiveness and determinacy with `Events.match_traces`, whose
   event values are typed for 64-bit pointers. An ARM global address in a
   trace has the 32-bit pointer type, so neither property would hold of the
   embedded ARM traces. The argument itself only needs that a silent
   transition competes with silent transitions alone. The result is the
   ordinary backward simulation. -/
import LCC.Common.Smallstep

namespace LCC.ARM.Backward

open LCC LCC.Smallstep

/-- `Smallstep.receptive` for the trace relation `M`. -/
structure Receptive (M : Trace → Trace → Prop) (L : Semantics) : Prop where
  sr_receptive : ∀ s t₁ s₁ t₂, L.Step s t₁ s₁ → M t₁ t₂ → ∃ s₂, L.Step s t₂ s₂
  sr_traces : single_events L

/-- `Smallstep.determinate` for the trace relation `M`. -/
structure Determinate (M : Trace → Trace → Prop) (L : Semantics) : Prop where
  sd_determ : ∀ s t₁ s₁ t₂ s₂, L.Step s t₁ s₁ → L.Step s t₂ s₂ →
    M t₁ t₂ ∧ (t₁ = t₂ → s₁ = s₂)
  silent_right : ∀ {t}, M E0 t → t = E0
  silent_left : ∀ {t}, M t E0 → t = E0
  sd_initial_determ : ∀ s₁ s₂, L.initial_state s₁ → L.initial_state s₂ → s₁ = s₂
  sd_final_nostep : ∀ s r, L.final_state s r → nostep L.step L.globalenv s
  sd_final_determ : ∀ s r₁ r₂, L.final_state s r₁ → L.final_state s r₂ → r₁ = r₂

theorem Determinate.sd_determ_1 {M : Trace → Trace → Prop} {L : Semantics} (D : Determinate M L)
    {s t₁ s₁ t₂ s₂} (h₁ : L.Step s t₁ s₁) (h₂ : L.Step s t₂ s₂) : M t₁ t₂ :=
  (D.sd_determ s t₁ s₁ t₂ s₂ h₁ h₂).1

theorem Determinate.sd_determ_2 {M : Trace → Trace → Prop} {L : Semantics} (D : Determinate M L)
    {s t s₁ s₂} (h₁ : L.Step s t s₁) (h₂ : L.Step s t s₂) : s₁ = s₂ :=
  (D.sd_determ s t s₁ t s₂ h₁ h₂).2 rfl

section ForwardToBackward

variable (L₁ L₂ : Semantics) {M : Trace → Trace → Prop}
variable {Index : Type} {order : Index → Index → Prop}
variable {match_states : Index → L₁.State → L₂.State → Prop}
variable (FS : FSimProperties L₁ L₂ Index order match_states)
variable (L₁_receptive : Receptive M L₁)
variable (L₂_determinate : Determinate M L₂)

include L₂_determinate in
/-- `Smallstep.f2b_determinacy_inv`. -/
theorem f2b_determinacy_inv {s₂ s₂' s₂'' : L₂.State}
    {t' t'' : Trace} (hstep' : L₂.Step s₂ t' s₂')
    (hstep'' : L₂.Step s₂ t'' s₂'') :
    (t' = E0 ∧ t'' = E0 ∧ s₂' = s₂'') ∨
    (t' ≠ E0 ∧ t'' ≠ E0 ∧ M t' t'') := by
  have htraces := L₂_determinate.sd_determ_1 hstep' hstep''
  rcases silent_or_not_silent t' with hsilent' | hnonsilent'
  · subst t'
    cases L₂_determinate.silent_right htraces
    exact Or.inl ⟨rfl, rfl, L₂_determinate.sd_determ_2 hstep' hstep''⟩
  · rcases silent_or_not_silent t'' with hsilent'' | hnonsilent''
    · subst t''
      exact (hnonsilent' (L₂_determinate.silent_left htraces)).elim
    · exact Or.inr ⟨hnonsilent', hnonsilent'',
        htraces⟩

include L₂_determinate in
/-- `Smallstep.f2b_determinacy_star`. -/
theorem f2b_determinacy_star {s s₁ s₂ s₃ : L₂.State} {t : Trace}
    (hprefix : L₂.Star s E0 s₁) (hvisible : L₂.Step s₁ t s₂)
    (hnonsilent : t ≠ E0) (hrun : L₂.Star s t s₃) :
    L₂.Star s₁ t s₃ := by
  let P : L₂.State → L₂.State → Prop := fun x y =>
    ∀ {t z w}, L₂.Step y t z → t ≠ E0 → L₂.Star x t w →
      L₂.Star y t w
  apply star_E0_ind L₂.step P ?_ ?_ hprefix hvisible hnonsilent hrun
  · intro x t z w hstep hnonsilent hstar
    exact hstar
  · intro x y z hsilent ih t target final hstep hnonsilent hstar
    cases hstar with
    | refl => exact (hnonsilent rfl).elim
    | step hfirst htail htrace =>
        rcases f2b_determinacy_inv L₂ L₂_determinate hsilent
          hfirst with hbothSilent | hbothVisible
        · rcases hbothSilent with ⟨_, htfirst, hstate⟩
          rw [htfirst] at hfirst htrace
          cases hstate
          rw [E0_left] at htrace
          subst t
          exact ih hstep hnonsilent htail
        · exact (hbothVisible.1 rfl).elim

include FS L₁_receptive L₂_determinate in
/-- `Smallstep.f2b_simulation_step`. -/
theorem f2b_simulation_step {s₂ s₂' : L₂.State} {t : Trace}
    (hstep₂ : L₂.Step s₂ t s₂') {idx : f2b_index}
    {s₁ : L₁.State}
    (hmatch : f2b_match_states L₁ L₂ match_states idx s₁ s₂)
    (hsafe : safe L₁ s₁) :
    ∃ idx' s₁',
      (L₁.Plus s₁ t s₁' ∨
        (L₁.Star s₁ t s₁' ∧ f2b_order idx' idx)) ∧
      f2b_match_states L₁ L₂ match_states idx' s₁' s₂' := by
  cases hmatch with
  | f2b_match_at =>
      rename_i i sourceMatch
      have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
      cases htrans with
      | f2b_trans_final =>
          rename_i sourceFinal r sourcePrefix sourceFinalState targetFinalState
          exact (L₂_determinate.sd_final_nostep s₂ r targetFinalState t s₂'
            hstep₂).elim
      | f2b_trans_step =>
          rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
            indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
          cases targetPlus with
          | left targetFirst targetRest targetTrace =>
              rcases f2b_determinacy_inv L₂ L₂_determinate
                targetFirst hstep₂ with hsilent | hvisible
              · rcases hsilent with ⟨hfirstSilent, ht, hstate⟩
                subst t
                rw [hfirstSilent] at targetFirst targetTrace
                cases hstate
                rcases silent_or_not_silent sourceTrace with
                  hsourceSilent | hsourceVisible
                · rw [hsourceSilent] at sourceStep targetTrace
                  have hz := Eapp_E0_inv targetTrace.symm
                  rw [hz.2] at targetRest
                  obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest
                  exact ⟨.F2BI_after n, sourceAfter,
                    Or.inl (plus_right L₁.step sourcePrefix sourceStep
                      (by simp)),
                    f2b_match_after' L₁ L₂ targetSteps matchAfter⟩
                · simp only [E0_left] at targetTrace
                  rw [← targetTrace] at targetRest
                  obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest
                  refine ⟨.F2BI_before n, sourceAt,
                    Or.inr ⟨sourcePrefix, .f2b_order_switch 0 n⟩, ?_⟩
                  exact .f2b_match_before sourceAt sourceAfter sourceTrace s₂
                    s₂' targetMatched n indexAt sourceStep hsourceVisible
                    (star_one L₂.step hstep₂) targetSteps matchAt
              · have hsourceLen : sourceTrace.length ≤ 1 :=
                  L₁_receptive.sr_traces sourceAt sourceTrace sourceAfter
                    sourceStep
                have hconcatLen := hsourceLen
                rw [targetTrace] at hconcatLen
                rcases not_silent_length hconcatLen with
                  hfirstSilent | hrestSilent
                · exact (hvisible.1 hfirstSilent).elim
                · rw [hrestSilent] at targetRest targetTrace
                  simp only [E0_right] at targetTrace
                  have htraceMatch := hvisible.2.2
                  rw [← targetTrace] at htraceMatch
                  obtain ⟨sourceAfter', sourceStep'⟩ :=
                    L₁_receptive.sr_receptive sourceAt sourceTrace sourceAfter
                      t sourceStep htraceMatch
                  obtain ⟨j, targetMatched', targetPlus', matchAfter'⟩ :=
                    fsim_simulation_not_E0 L₁ L₂ FS sourceStep'
                      hvisible.2.1 matchAt
                  cases targetPlus' with
                  | left targetFirst' targetRest' targetTrace' =>
                      have hactualLen : t.length ≤ 1 :=
                        L₁_receptive.sr_traces sourceAt t sourceAfter'
                          sourceStep'
                      have hconcatLen' := hactualLen
                      rw [targetTrace'] at hconcatLen'
                      rcases not_silent_length hconcatLen' with
                        hfirstSilent' | hrestSilent'
                      · rw [hfirstSilent'] at targetFirst'
                        rcases f2b_determinacy_inv L₂ L₂_determinate targetFirst' hstep₂ with
                          hbothSilent | hbothVisible
                        · exact (hvisible.2.1 hbothSilent.2.1).elim
                        · exact (hbothVisible.1 rfl).elim
                      · rw [hrestSilent'] at targetRest' targetTrace'
                        simp only [E0_right] at targetTrace'
                        rw [← targetTrace'] at targetFirst'
                        have hstate := L₂_determinate.sd_determ_2 hstep₂
                          targetFirst'
                        cases hstate
                        obtain ⟨n, targetSteps⟩ :=
                          star_starN L₂.step targetRest'
                        exact ⟨.F2BI_after n, sourceAfter',
                          Or.inl (plus_right L₁.step sourcePrefix sourceStep'
                            (by simp)),
                          f2b_match_after' L₁ L₂ targetSteps matchAfter'⟩
  | f2b_match_before =>
      rename_i source' sourceTrace targetBase targetFinal count i hnonsilent
        sourceStep sourceMatch targetPrefix targetTail
      cases targetTail with
      | refl => exact (hnonsilent rfl).elim
      | step targetFirst targetRest targetTrace =>
          rename_i tailCount targetMid firstTrace restTrace
          rcases f2b_determinacy_inv L₂ L₂_determinate targetFirst
            hstep₂ with hsilent | hvisible
          · rcases hsilent with ⟨hfirstSilent, ht, hstate⟩
            subst t
            rw [hfirstSilent] at targetFirst targetTrace
            simp only [E0_left] at targetTrace
            rw [← targetTrace] at targetRest
            cases hstate
            refine ⟨.F2BI_before tailCount, s₁,
              Or.inr ⟨.refl s₁, ?_⟩, ?_⟩
            · exact .f2b_order_before (tailCount + 1) tailCount
                (Nat.lt_succ_self tailCount)
            · exact .f2b_match_before s₁ source' sourceTrace targetBase s₂'
                targetFinal tailCount i sourceStep hnonsilent
                (star_right L₂.step targetPrefix hstep₂ (by simp))
                targetRest sourceMatch
          · have hsourceLen : sourceTrace.length ≤ 1 :=
              L₁_receptive.sr_traces s₁ sourceTrace source' sourceStep
            have hconcatLen := hsourceLen
            rw [targetTrace] at hconcatLen
            rcases not_silent_length hconcatLen with hfirstSilent | hrestSilent
            · exact (hvisible.1 hfirstSilent).elim
            · rw [hrestSilent] at targetRest targetTrace
              simp only [E0_right] at targetTrace
              have htraceMatch := hvisible.2.2
              rw [← targetTrace] at htraceMatch
              obtain ⟨source'', sourceStep'⟩ :=
                L₁_receptive.sr_receptive s₁ sourceTrace source' t
                  sourceStep htraceMatch
              obtain ⟨j, targetMatched, targetPlus, sourceMatch'⟩ :=
                fsim_simulation_not_E0 L₁ L₂ FS sourceStep'
                  hvisible.2.1 sourceMatch
              have targetRun : L₂.Star s₂ t targetMatched :=
                f2b_determinacy_star L₂ L₂_determinate
                  targetPrefix hstep₂ hvisible.2.1
                  (plus_star L₂.step targetPlus)
              rcases star_inv L₂.step targetRun with
                ⟨hstate, htraceZero⟩ | targetPlus'
              · exact (hvisible.2.1 htraceZero).elim
              · cases targetPlus' with
                | left targetFirst' targetRest' targetTrace' =>
                    have hactualLen : t.length ≤ 1 :=
                      L₁_receptive.sr_traces s₁ t source'' sourceStep'
                    have hconcatLen' := hactualLen
                    rw [targetTrace'] at hconcatLen'
                    rcases not_silent_length hconcatLen' with
                      hfirstSilent' | hrestSilent'
                    · rw [hfirstSilent'] at targetFirst'
                      rcases f2b_determinacy_inv L₂ L₂_determinate targetFirst' hstep₂ with
                        hbothSilent | hbothVisible
                      · exact (hvisible.2.1 hbothSilent.2.1).elim
                      · exact (hbothVisible.1 rfl).elim
                    · rw [hrestSilent'] at targetRest' targetTrace'
                      simp only [E0_right] at targetTrace'
                      rw [← targetTrace'] at targetFirst'
                      have hstate := L₂_determinate.sd_determ_2 hstep₂
                        targetFirst'
                      cases hstate
                      obtain ⟨n, targetSteps⟩ := star_starN L₂.step targetRest'
                      exact ⟨.F2BI_after n, source'',
                        Or.inl (plus_one L₁.step sourceStep'),
                        f2b_match_after' L₁ L₂ targetSteps sourceMatch'⟩
  | f2b_match_after =>
      rename_i n s₂a i hmatch hsteps
      cases hsteps with
      | step hfirst hrest htrace =>
          have hz := Eapp_E0_inv htrace.symm
          rw [hz.1] at hfirst
          rw [hz.2] at hrest
          rcases f2b_determinacy_inv L₂ L₂_determinate hfirst
            hstep₂ with hsilent | hvisible
          · rcases hsilent with ⟨_, ht, hstate⟩
            subst t
            cases hstate
            refine ⟨.F2BI_after n, s₁,
              Or.inr ⟨.refl s₁, ?_⟩, ?_⟩
            · exact .f2b_order_after (n + 1) n (Nat.lt_succ_self n)
            · exact f2b_match_after' L₁ L₂ hrest hmatch
          · exact (hvisible.1 rfl).elim

end ForwardToBackward

/-- `Smallstep.forward_to_backward_simulation`. -/
theorem forward_to_backward_simulation (L₁ L₂ : Semantics)
    {M : Trace → Trace → Prop}
    (hforward : ForwardSimulation L₁ L₂)
    (L₁_receptive : Receptive M L₁) (L₂_determinate : Determinate M L₂) :
    BackwardSimulation L₁ L₂ := by
  cases hforward with
  | intro Index order match_states FS =>
      apply BackwardSimulation.intro f2b_index f2b_order
        (f2b_match_states L₁ L₂ match_states)
      constructor
      · exact wf_f2b_order
      · intro s₁ hinit₁
        obtain ⟨i, s₂, hinit₂, hmatch⟩ :=
          FS.fsim_match_initial_states s₁ hinit₁
        exact ⟨s₂, hinit₂⟩
      · intro s₁ s₂ hinit₁ hinit₂
        obtain ⟨i, s₂', hinit₂', hmatch⟩ :=
          FS.fsim_match_initial_states s₁ hinit₁
        have hstate := L₂_determinate.sd_initial_determ s₂ s₂' hinit₂
          hinit₂'
        subst s₂'
        exact ⟨.F2BI_after 0, s₁, hinit₁,
          .f2b_match_at i s₁ s₂ hmatch⟩
      · intro idx s₁ s₂ r hmatch hsafe hfinal
        cases hmatch with
        | f2b_match_at =>
            rename_i i sourceMatch
            have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
            cases htrans with
            | f2b_trans_final =>
                rename_i sourceFinal result sourcePrefix sourceFinalState
                  targetFinalState
                have hresult := L₂_determinate.sd_final_determ s₂ result r
                  targetFinalState hfinal
                subst result
                exact ⟨sourceFinal, sourcePrefix, sourceFinalState⟩
            | f2b_trans_step =>
                rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
                  indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
                cases targetPlus with
                | left targetFirst targetRest targetTrace =>
                    exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                      targetFirst).elim
        | f2b_match_before =>
            rename_i source' sourceTrace targetBase targetFinal count i
              hnonsilent sourceStep sourceMatch targetPrefix targetTail
            cases targetTail with
            | refl => exact (hnonsilent rfl).elim
            | step targetFirst targetRest targetTrace =>
                exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                  targetFirst).elim
        | f2b_match_after =>
            rename_i count targetFinal i sourceMatch targetSteps
            cases targetSteps with
            | step targetFirst targetRest targetTrace =>
                exact (L₂_determinate.sd_final_nostep s₂ r hfinal _ _
                  targetFirst).elim
      · intro idx s₁ s₂ hmatch hsafe
        cases hmatch with
        | f2b_match_at =>
            rename_i i sourceMatch
            have htrans := f2b_progress L₁ L₂ FS sourceMatch hsafe
            cases htrans with
            | f2b_trans_final =>
                rename_i sourceFinal result sourcePrefix sourceFinalState
                  targetFinalState
                exact Or.inl ⟨result, targetFinalState⟩
            | f2b_trans_step =>
                rename_i targetMatched sourceAt sourceAfter sourceTrace indexAt
                  indexAfter sourcePrefix sourceStep matchAfter targetPlus matchAt
                cases targetPlus with
                | left targetFirst targetRest targetTrace =>
                    exact Or.inr ⟨_, _, targetFirst⟩
        | f2b_match_before =>
            rename_i source' sourceTrace targetBase targetFinal count i
              hnonsilent sourceStep sourceMatch targetPrefix targetTail
            cases targetTail with
            | refl => exact (hnonsilent rfl).elim
            | step targetFirst targetRest targetTrace =>
                exact Or.inr ⟨_, _, targetFirst⟩
        | f2b_match_after =>
            rename_i count targetFinal i sourceMatch targetSteps
            cases targetSteps with
            | step targetFirst targetRest targetTrace =>
                exact Or.inr ⟨_, _, targetFirst⟩
      · intro s₂ t s₂' hstep idx s₁ hmatch hsafe
        exact f2b_simulation_step L₁ L₂ FS L₁_receptive
          L₂_determinate hstep hmatch hsafe
      · exact FS.fsim_public_preserved

end LCC.ARM.Backward
