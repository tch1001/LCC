/-
  LCC — Lean C Compiler
  Port of CompCert `driver/Complements.v`.

  Corollaries of the main semantic preservation theorem.

  NOTE.  CompCert's `Complements.v` is a thin layer on top of
  `common/Behaviors.v`.  The Lean port of `Behaviors.v`
  (`LCC/Common/Behaviors.lean`) currently stops after the *forward*
  simulation results; the `BACKWARD_SIMULATIONS`, `ATOMIC`,
  `INF_SEQ_DECOMP` and `BIGSTEP_BEHAVIORS` sections of `Behaviors.v` are
  not there yet.  They are therefore ported here, in the
  `LCC.Complements` namespace, so that this module is self-contained.
  They should be moved into `LCC/Common/Behaviors.lean` when that file is
  extended.
-/
import LCC.Driver.Compiler

namespace LCC
namespace Complements

open Smallstep

/-! ## Inversion helpers for the coinductive divergence predicates

    `cases` only recognises `Smallstep.Forever*` when its `step`/`ge`
    parameters are free variables, which is not the case for the
    `Semantics`-bundled forms (`L.ForeverSilent`, ...).  These lemmas
    restate the generated `casesOn` principles in a usable form. -/

/-- Inversion for `Smallstep.forever_silent`. -/
theorem foreverSilent_inv {G : Type u} {S : Type v}
    {step : G → S → Trace → S → Prop} {ge : G} {s : S}
    (h : ForeverSilent step ge s) :
    ∃ s', step ge s E0 s' ∧ ForeverSilent step ge s' := by
  cases h with
  | intro hstep hnext => exact ⟨_, hstep, hnext⟩

/-- Inversion for `Smallstep.forever_reactive`. -/
theorem foreverReactive_inv {G : Type u} {S : Type v}
    {step : G → S → Trace → S → Prop} {ge : G} {s : S} {T : TraceInf}
    (h : ForeverReactive step ge s T) :
    ∃ s' t T', Star step ge s t s' ∧ t ≠ E0 ∧
      ForeverReactive step ge s' T' ∧ T = t *** T' := by
  cases h with
  | intro hstar hne hnext => exact ⟨_, _, _, hstar, hne, hnext, rfl⟩

/-- Inversion for `Smallstep.forever`. -/
theorem forever_inv {G : Type u} {S : Type v}
    {step : G → S → Trace → S → Prop} {ge : G} {s : S} {T : TraceInf}
    (h : Forever step ge s T) :
    ∃ s' t T', step ge s t s' ∧ Forever step ge s' T' ∧ T = t *** T' := by
  cases h with
  | intro hstep hnext => exact ⟨_, _, _, hstep, hnext, rfl⟩

/-! ## `Behaviors.v`, section `BACKWARD_SIMULATIONS`

    Missing from `LCC/Common/Behaviors.lean`; ported here. -/

section BackwardSimulations

variable {L₁ L₂ : Semantics} {Index : Type} {order : Index → Index → Prop}
variable {match_states : Index → L₁.State → L₂.State → Prop}

/-- `Behaviors.safe_along_behavior`: `s` never gets stuck along any prefix
    of the behavior `b`. -/
def safe_along_behavior (L₁ : Semantics) (s : L₁.State)
    (b : ProgramBehavior) : Prop :=
  ∀ t₁ s' b₂, L₁.Star s t₁ s' → b = behavior_app t₁ b₂ →
    (∃ r, L₁.final_state s' r) ∨ (∃ t₂ s'', L₁.Step s' t₂ s'')

/-- `Behaviors.safe_along_safe`. -/
theorem safe_along_safe {s : L₁.State} {b : ProgramBehavior}
    (h : safe_along_behavior L₁ s b) : safe L₁ s := by
  intro s' hstar
  exact h E0 s' b hstar (behavior_app_E0 b).symm

/-- `Behaviors.star_safe_along`. -/
theorem star_safe_along {s s' : L₁.State} {b b₂ : ProgramBehavior}
    {t₁ : Trace} (h : safe_along_behavior L₁ s b)
    (hstar : L₁.Star s t₁ s') (heq : b = behavior_app t₁ b₂) :
    safe_along_behavior L₁ s' b₂ := by
  intro t s'' b₃ hstar' heq'
  refine h (t₁ ** t) s'' b₃ (star_trans L₁.step hstar hstar' rfl) ?_
  subst heq
  subst heq'
  exact (behavior_app_assoc t₁ t b₃).symm

/-- `Behaviors.not_safe_along_behavior`.  Uses classical logic, exactly as
    the Coq original does (`Classical`, `not_all_ex_not`). -/
theorem not_safe_along_behavior {s : L₁.State} {b : ProgramBehavior}
    (h : ¬ safe_along_behavior L₁ s b) :
    ∃ t s', behavior_prefix t b ∧ L₁.Star s t s' ∧
      nostep L₁.step L₁.globalenv s' ∧ (∀ r, ¬ L₁.final_state s' r) := by
  classical
  apply Classical.byContradiction
  intro hcon
  apply h
  intro t₁ s' b₂ hstar heq
  apply Classical.byContradiction
  intro hnot
  apply hcon
  refine ⟨t₁, s', ⟨b₂, heq⟩, hstar, ?_, ?_⟩
  · intro t s'' hs
    exact hnot (Or.inr ⟨t, s'', hs⟩)
  · intro r hr
    exact hnot (Or.inl ⟨r, hr⟩)

/-- `Behaviors.backward_simulation_star`. -/
theorem backward_simulation_star
    (S : BSimProperties L₁ L₂ Index order match_states)
    {s₂ s₂' : L₂.State} {t : Trace} (hstar : L₂.Star s₂ t s₂') :
    ∀ (i : Index) (s₁ : L₁.State) (b : ProgramBehavior),
      match_states i s₁ s₂ →
      safe_along_behavior L₁ s₁ (behavior_app t b) →
      ∃ i' s₁', L₁.Star s₁ t s₁' ∧ match_states i' s₁' s₂' := by
  induction hstar with
  | refl s => exact fun i s₁ _ hm _ => ⟨i, s₁, .refl s₁, hm⟩
  | @step sa sb sc ta tb tt hs htail heq ih =>
    intro i s₁ b hm hsafe
    subst heq
    rcases S.bsim_simulation sa ta sb hs i s₁ hm (safe_along_safe hsafe) with
      ⟨i', s₁', hrun, hm'⟩
    have hstarA : L₁.Star s₁ ta s₁' := by
      rcases hrun with hp | ⟨hst, _⟩
      · exact plus_star L₁.step hp
      · exact hst
    have hsafe' : safe_along_behavior L₁ s₁' (behavior_app tb b) :=
      star_safe_along hsafe hstarA (behavior_app_assoc ta tb b)
    rcases ih i' s₁' b hm' hsafe' with ⟨i'', s₁'', hstarB, hm''⟩
    exact ⟨i'', s₁'', star_trans L₁.step hstarA hstarB rfl, hm''⟩

/-- `Behaviors.backward_simulation_forever_silent`. -/
theorem backward_simulation_forever_silent
    (S : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State}
    (hsil : L₂.ForeverSilent s₂) (hm : match_states i s₁ s₂)
    (hsafe : safe L₁ s₁) : L₁.ForeverSilent s₁ := by
  -- The invariant carries a pending silent `Star` towards a matching state,
  -- which replaces CompCert's use of `forever_silent_N`.
  apply ForeverSilent.coinduct L₁.step L₁.globalenv
    (fun s => ∃ (i : Index) (sm : L₁.State) (s₂ : L₂.State),
      L₁.Star s E0 sm ∧ L₂.ForeverSilent s₂ ∧ match_states i sm s₂ ∧
        safe L₁ s)
  · rintro s ⟨i, sm, s₂, hpending, hsil, hm, hsafe⟩
    rcases star_inv L₁.step hpending with ⟨hstate, _⟩ | hplus
    · -- `s = sm`: at a matching state; recurse on the well-founded index.
      cases hstate
      clear hpending
      induction i using S.bsim_order_wf.induction generalizing s₂ with
      | _ i ih =>
        rcases foreverSilent_inv hsil with ⟨s₂', hstep₂, hsil'⟩
        rcases S.bsim_simulation _ _ _ hstep₂ i s hm hsafe with
          ⟨i', s₁', hrun, hm'⟩
        rcases hrun with hp | ⟨hst, hord⟩
        · cases hp with
          | left ha htail hteq =>
            rename_i sa _ _
            have hz := Eapp_E0_inv hteq.symm
            rw [hz.1] at ha
            rw [hz.2] at htail
            exact ⟨sa, ha, i', s₁', s₂', htail, hsil', hm',
              star_safe L₁ (star_one L₁.step ha) hsafe⟩
        · rcases star_inv L₁.step hst with ⟨hstate', _⟩ | hplus'
          · cases hstate'
            exact ih i' hord s₂' hsil' hm'
          · cases hplus' with
            | left ha htail hteq =>
              rename_i sa _ _
              have hz := Eapp_E0_inv hteq.symm
              rw [hz.1] at ha
              rw [hz.2] at htail
              exact ⟨sa, ha, i', s₁', s₂', htail, hsil', hm',
                star_safe L₁ (star_one L₁.step ha) hsafe⟩
    · cases hplus with
      | left ha htail hteq =>
        rename_i sa _ _
        have hz := Eapp_E0_inv hteq.symm
        rw [hz.1] at ha
        rw [hz.2] at htail
        exact ⟨sa, ha, i, sm, s₂, htail, hsil, hm,
          star_safe L₁ (star_one L₁.step ha) hsafe⟩
  · exact ⟨i, s₁, s₂, .refl s₁, hsil, hm, hsafe⟩

/-- `Behaviors.backward_simulation_forever_reactive`. -/
theorem backward_simulation_forever_reactive
    (S : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State} {T : TraceInf}
    (hreact : L₂.ForeverReactive s₂ T) (hm : match_states i s₁ s₂)
    (hsafe : safe_along_behavior L₁ s₁ (.Reacts T)) :
    L₁.ForeverReactive s₁ T := by
  apply ForeverReactive.coinduct L₁.step L₁.globalenv
    (fun s T => ∃ (i : Index) (s₂ : L₂.State),
      L₂.ForeverReactive s₂ T ∧ match_states i s s₂ ∧
      safe_along_behavior L₁ s (.Reacts T))
  · rintro s T ⟨i, s₂, hreact, hm, hsafe⟩
    rcases foreverReactive_inv hreact with ⟨s₂', t, T', hstar, hne, htail, heq⟩
    subst heq
    have hsafe' : safe_along_behavior L₁ s (behavior_app t (.Reacts T')) := by
      simpa [behavior_app] using hsafe
    rcases backward_simulation_star S hstar i s (.Reacts T') hm hsafe' with
      ⟨i', s₁', hstar₁, hm'⟩
    exact ⟨s₁', t, T', hstar₁, hne,
      ⟨i', s₂', htail, hm', star_safe_along hsafe' hstar₁ rfl⟩, rfl⟩
  · exact ⟨i, s₂, hreact, hm, hsafe⟩

/-- `Behaviors.backward_simulation_state_behaves`. -/
theorem backward_simulation_state_behaves
    (S : BSimProperties L₁ L₂ Index order match_states)
    {i : Index} {s₁ : L₁.State} {s₂ : L₂.State} {beh₂ : ProgramBehavior}
    (hm : match_states i s₁ s₂) (hbeh : StateBehaves L₂ s₂ beh₂) :
    ∃ beh₁, StateBehaves L₁ s₁ beh₁ ∧ behavior_improves beh₁ beh₂ := by
  classical
  by_cases hsafe : safe_along_behavior L₁ s₁ beh₂
  · refine ⟨beh₂, ?_, behavior_improves_refl beh₂⟩
    cases hbeh with
    | state_terminates t s₂' r hstar hfinal =>
      have heq : (ProgramBehavior.Terminates t r)
          = behavior_app t (.Terminates E0 r) := by
        simp [behavior_app]
      rw [heq] at hsafe
      rcases backward_simulation_star S hstar i s₁ (.Terminates E0 r) hm hsafe
        with ⟨i', s₁', hstar₁, hm'⟩
      have hsafe' : safe L₁ s₁' :=
        safe_along_safe (star_safe_along hsafe hstar₁ rfl)
      rcases S.bsim_match_final_states i' s₁' s₂' r hm' hsafe' hfinal with
        ⟨s₁'', hstar₂, hfin⟩
      exact .state_terminates t s₁'' r
        (star_trans L₁.step hstar₁ hstar₂ (E0_right t).symm) hfin
    | state_diverges t s₂' hstar hsil =>
      have heq : (ProgramBehavior.Diverges t)
          = behavior_app t (.Diverges E0) := by
        simp [behavior_app]
      rw [heq] at hsafe
      rcases backward_simulation_star S hstar i s₁ (.Diverges E0) hm hsafe
        with ⟨i', s₁', hstar₁, hm'⟩
      exact .state_diverges t s₁' hstar₁
        (backward_simulation_forever_silent S hsil hm'
          (safe_along_safe (star_safe_along hsafe hstar₁ rfl)))
    | state_reacts T hreact =>
      exact .state_reacts T
        (backward_simulation_forever_reactive S hreact hm hsafe)
    | state_goes_wrong t s₂' hstar hnostep hnofinal =>
      exfalso
      have heq : (ProgramBehavior.GoesWrong t)
          = behavior_app t (.GoesWrong E0) := by
        simp [behavior_app]
      rw [heq] at hsafe
      rcases backward_simulation_star S hstar i s₁ (.GoesWrong E0) hm hsafe
        with ⟨i', s₁', hstar₁, hm'⟩
      rcases S.bsim_progress i' s₁' s₂' hm'
        (safe_along_safe (star_safe_along hsafe hstar₁ rfl)) with
        ⟨r, hfin⟩ | ⟨t', s₂'', hstep⟩
      · exact hnofinal r hfin
      · exact hnostep t' s₂'' hstep
  · rcases not_safe_along_behavior hsafe with
      ⟨t, s₁', hpref, hstar, hnostep, hnofinal⟩
    exact ⟨.GoesWrong t, .state_goes_wrong t s₁' hstar hnostep hnofinal,
      Or.inr ⟨t, rfl, hpref⟩⟩

end BackwardSimulations

/-- `Behaviors.backward_simulation_behavior_improves`. -/
theorem backward_simulation_behavior_improves {L₁ L₂ : Semantics}
    (hsim : BackwardSimulation L₁ L₂) {beh₂ : ProgramBehavior}
    (hbeh : ProgramBehaves L₂ beh₂) :
    ∃ beh₁, ProgramBehaves L₁ beh₁ ∧ behavior_improves beh₁ beh₂ := by
  classical
  rcases hsim with ⟨Index, order, match_states, S⟩
  cases hbeh with
  | program_runs s₂ beh₂ hinit₂ hstate₂ =>
    by_cases hinit₁ : ∃ s₁, L₁.initial_state s₁
    · rcases hinit₁ with ⟨s₁, hs₁⟩
      rcases S.bsim_match_initial_states s₁ s₂ hs₁ hinit₂ with
        ⟨i, s₁', hinit₁', hm⟩
      rcases backward_simulation_state_behaves S hm hstate₂ with
        ⟨beh₁, hstate₁, himp⟩
      exact ⟨beh₁, .program_runs s₁' beh₁ hinit₁' hstate₁, himp⟩
    · refine ⟨.GoesWrong E0, .program_goes_initially_wrong ?_,
        behavior_improves_bot beh₂⟩
      intro s hs
      exact hinit₁ ⟨s, hs⟩
  | program_goes_initially_wrong hno₂ =>
    refine ⟨.GoesWrong E0, .program_goes_initially_wrong ?_,
      behavior_improves_refl _⟩
    intro s₁ hs₁
    rcases S.bsim_initial_states_exist s₁ hs₁ with ⟨s₂, hs₂⟩
    exact hno₂ s₂ hs₂

/-- `Behaviors.backward_simulation_same_safe_behavior`. -/
theorem backward_simulation_same_safe_behavior {L₁ L₂ : Semantics}
    (hsim : BackwardSimulation L₁ L₂)
    (hsafe : ∀ beh, ProgramBehaves L₁ beh → not_wrong beh)
    {beh : ProgramBehavior} (hbeh : ProgramBehaves L₂ beh) :
    ProgramBehaves L₁ beh := by
  rcases backward_simulation_behavior_improves hsim hbeh with
    ⟨beh', hbeh', himp⟩
  rcases himp with heq | ⟨t, hwrong, _⟩
  · exact heq ▸ hbeh'
  · have := hsafe beh' hbeh'
    rw [hwrong] at this
    simp [not_wrong] at this

/-! ## `Behaviors.v`, section `ATOMIC`

    Missing from `LCC/Common/Behaviors.lean`; ported here. -/

section Atomic

variable {L : Semantics}

/-- Inversion of a silent `atomic` transition. -/
theorem atomic_step_E0_inv {ge : L.Genv} {ts ts' : Trace × L.State} {u : Trace}
    (h : AtomicStep L ge ts u ts') (hu : u = E0) :
    ts.1 = E0 ∧ ts'.1 = E0 ∧ L.step ge ts.2 E0 ts'.2 := by
  cases h with
  | silent hs => exact ⟨rfl, rfl, hs⟩
  | start _ => simp [E0] at hu
  | «continue» _ => simp [E0] at hu

/-- An `atomic` transition out of an empty buffer comes from a real
    transition of `L`. -/
theorem atomic_step_from_E0_inv {ge : L.Genv} {ts ts' : Trace × L.State}
    {u : Trace} (h : AtomicStep L ge ts u ts') (hts : ts.1 = E0) :
    ∃ v s', L.step ge ts.2 v s' := by
  cases h with
  | silent hs => exact ⟨_, _, hs⟩
  | start hs => exact ⟨_, _, hs⟩
  | «continue» _ => simp [E0] at hts

/-- Inversion of an `atomic` transition out of a nonempty buffer: it can
    only be the buffer-flushing `continue` rule. -/
theorem atomic_step_cons_inv {ge : L.Genv} {ev : Event} {tl : Trace}
    {s : L.State} {ts ts' : Trace × L.State} {u : Trace}
    (h : AtomicStep L ge ts u ts') (hts : ts = (ev :: tl, s)) :
    u = [ev] ∧ ts' = (tl, s) := by
  cases h with
  | silent _ => simp [E0] at hts
  | start _ => simp [E0] at hts
  | «continue» _ =>
    simp only [Prod.mk.injEq, List.cons.injEq] at hts
    obtain ⟨⟨h1, h2⟩, h3⟩ := hts
    subst h1; subst h2; subst h3
    exact ⟨rfl, rfl⟩

/-- A nonempty output buffer can always be flushed. -/
theorem atomic_step_of_buffer {ge : L.Genv} {t : Trace} {s : L.State}
    (hout : output_trace t) (hne : t ≠ E0) :
    ∃ u ts', AtomicStep L ge (t, s) u ts' := by
  cases t with
  | nil => exact absurd rfl hne
  | cons ev tl => exact ⟨_, _, AtomicStep.continue hout⟩

/-- `Behaviors.atomic_finish`. -/
theorem atomic_finish {s : L.State} :
    ∀ {t : Trace}, output_trace t → (atomic L).Star (t, s) t (E0, s) := by
  intro t
  induction t with
  | nil => intro _; exact .refl _
  | cons ev tl ih =>
    intro h
    exact star_left (atomic L).step (AtomicStep.continue h) (ih h.2) rfl

/-- `Behaviors.step_atomic_plus`. -/
theorem step_atomic_plus (Lwb : well_behaved_traces L)
    {s₁ s₂ : L.State} {t : Trace} (h : L.Step s₁ t s₂) :
    (atomic L).Plus (E0, s₁) t (E0, s₂) := by
  cases t with
  | nil => exact plus_one (atomic L).step (AtomicStep.silent h)
  | cons ev tl =>
    exact .left (AtomicStep.start h) (atomic_finish (Lwb _ _ _ h)) rfl

/-- `Behaviors.star_atomic_star`. -/
theorem star_atomic_star (Lwb : well_behaved_traces L)
    {s₁ s₂ : L.State} {t : Trace} (h : L.Star s₁ t s₂) :
    (atomic L).Star (E0, s₁) t (E0, s₂) := by
  induction h with
  | refl s => exact .refl _
  | step hs htail heq ih =>
    exact star_trans (atomic L).step
      (plus_star (atomic L).step (step_atomic_plus Lwb hs)) ih heq

/-- `Behaviors.atomic_forward_simulation`. -/
theorem atomic_forward_simulation (Lwb : well_behaved_traces L) :
    ForwardSimulation L (atomic L) := by
  apply forward_simulation_plus (L₁ := L) (L₂ := atomic L)
    (fun _ => rfl) (fun s ts => ts = (E0, s))
  · intro s₁ hinit
    exact ⟨(E0, s₁), ⟨hinit, rfl⟩, rfl⟩
  · intro s₁ s₂ r hm hf
    subst hm
    exact ⟨hf, rfl⟩
  · intro s₁ t s₁' hs s₂ hm
    subst hm
    exact ⟨(E0, s₁'), step_atomic_plus Lwb hs, rfl⟩

/-- `Behaviors.atomic_star_star_gen`. -/
theorem atomic_star_star_gen {ts₁ ts₂ : Trace × L.State} {t : Trace}
    (h : (atomic L).Star ts₁ t ts₂) :
    ∃ t', L.Star ts₁.2 t' ts₂.2 ∧ ts₁.1 ** t' = t ** ts₂.1 := by
  induction h with
  | refl s => exact ⟨E0, .refl _, by simp⟩
  | @step ta tb tc t₁ t₂ tt hs htail heq ih =>
    subst heq
    rcases ih with ⟨t', hstar, heq'⟩
    cases hs with
    | @silent s s' hstep =>
      refine ⟨t', star_left L.step hstep hstar rfl, ?_⟩
      simpa [Eapp, E0] using heq'
    | @start s s' ev tl hstep =>
      refine ⟨(ev :: tl) ** t', star_left L.step hstep hstar rfl, ?_⟩
      simp only [Eapp, E0, List.nil_append, List.cons_append] at heq' ⊢
      exact congrArg (fun u => ev :: u) heq'
    | @«continue» s ev tl hout =>
      refine ⟨t', hstar, ?_⟩
      simp only [Eapp, List.cons_append, List.nil_append] at heq' ⊢
      exact congrArg (fun u => ev :: u) heq'

/-- `Behaviors.atomic_star_star`. -/
theorem atomic_star_star {s₁ s₂ : L.State} {t : Trace}
    (h : (atomic L).Star (E0, s₁) t (E0, s₂)) : L.Star s₁ t s₂ := by
  rcases atomic_star_star_gen h with ⟨t', hstar, heq⟩
  simp only [E0, Eapp, List.nil_append, List.append_nil] at heq
  exact heq ▸ hstar

/-- `Behaviors.atomic_forever_silent_forever_silent`. -/
theorem atomic_forever_silent_forever_silent {ts : Trace × L.State}
    (h : (atomic L).ForeverSilent ts) : L.ForeverSilent ts.2 := by
  apply ForeverSilent.coinduct L.step L.globalenv
    (fun s => ∃ ts : Trace × L.State, ts.2 = s ∧ (atomic L).ForeverSilent ts)
  · rintro s ⟨ts, rfl, hsil⟩
    rcases foreverSilent_inv hsil with ⟨ts', hstep, hsil'⟩
    rcases atomic_step_E0_inv hstep rfl with ⟨_, _, hs⟩
    exact ⟨ts'.2, hs, ts', rfl, hsil'⟩
  · exact ⟨ts, rfl, h⟩

/-- `Behaviors.star_atomic_output_trace`. -/
theorem star_atomic_output_trace_gen (Lwb : well_behaved_traces L)
    {ts₁ ts₂ : Trace × L.State} {t : Trace}
    (h : (atomic L).Star ts₁ t ts₂) (hout : output_trace ts₁.1) :
    output_trace ts₂.1 := by
  induction h with
  | refl s => exact hout
  | step hs _ _ ih =>
    apply ih
    cases hs with
    | silent _ => exact output_trace_E0
    | start hstep => exact Lwb _ _ _ hstep
    | «continue» hbuf => exact hbuf.2

/-- `Behaviors.star_atomic_output_trace`. -/
theorem star_atomic_output_trace (Lwb : well_behaved_traces L)
    {s : L.State} {t t' : Trace} {s' : L.State}
    (h : (atomic L).Star (E0, s) t (t', s')) : output_trace t' :=
  star_atomic_output_trace_gen Lwb h output_trace_E0

/-- Auxiliary step of `Behaviors.atomic_forever_reactive_forever_reactive`:
    a reactive divergence starting with a nonempty buffer is the buffer
    followed by a reactive divergence with an empty buffer. -/
theorem atomic_forever_reactive_flush :
    ∀ (t : Trace) (s : L.State) (T : TraceInf),
      (atomic L).ForeverReactive (t, s) T →
      ∃ T', (atomic L).ForeverReactive (E0, s) T' ∧ T = t *** T' := by
  intro t
  induction t with
  | nil => intro s T h; exact ⟨T, h, rfl⟩
  | cons ev tl ih =>
    intro s T h
    rcases foreverReactive_inv h with ⟨ts₂, t₁, T₀, hstar, hne, htail, heq⟩
    cases hstar with
    | refl _ => exact absurd rfl hne
    | step hs hrest hueq =>
      obtain ⟨hu, hts⟩ := atomic_step_cons_inv hs rfl
      subst hts
      subst hu
      rcases ih s _ (star_forever_reactive (atomic L).step hrest htail) with
        ⟨T', hT', heqT⟩
      refine ⟨T', hT', ?_⟩
      subst heq
      rw [hueq, Eappinf_assoc]
      exact congrArg (Econsinf ev) heqT

/-- `Behaviors.atomic_forever_reactive_forever_reactive`. -/
theorem atomic_forever_reactive_forever_reactive (Lwb : well_behaved_traces L)
    {s : L.State} {T : TraceInf}
    (h : (atomic L).ForeverReactive (E0, s) T) : L.ForeverReactive s T := by
  apply ForeverReactive.coinduct L.step L.globalenv
    (fun s T => (atomic L).ForeverReactive (E0, s) T)
  · intro s T hreact
    rcases foreverReactive_inv hreact with ⟨ts₂, t, T₀, hstar, hne, htail, heq⟩
    obtain ⟨tbuf, s₂⟩ := ts₂
    have hout : output_trace tbuf := star_atomic_output_trace Lwb hstar
    rcases atomic_forever_reactive_flush tbuf s₂ T₀ htail with
      ⟨T', hT', heqT⟩
    refine ⟨s₂, t ** tbuf, T', ?_, ?_, hT', ?_⟩
    · exact atomic_star_star
        (star_trans (atomic L).step hstar (atomic_finish hout) rfl)
    · intro hz
      exact hne (Eapp_E0_inv hz).1
    · subst heq
      subst heqT
      exact (Eappinf_assoc t tbuf T').symm
  · exact h

/-- `Behaviors.atomic_behaviors`. -/
theorem atomic_behaviors (Lwb : well_behaved_traces L)
    (beh : ProgramBehavior) :
    ProgramBehaves L beh ↔ ProgramBehaves (atomic L) beh := by
  constructor
  · intro h
    rcases forward_simulation_behavior_improves
      (atomic_forward_simulation Lwb) h with ⟨beh₂, hbeh₂, himp⟩
    rcases himp with heq | ⟨t, hwrong, _⟩
    · exact heq ▸ hbeh₂
    · subst hwrong
      cases h with
      | program_runs s _ hinit hstate =>
        cases hstate with
        | state_goes_wrong t s' hstar hnostep hnofinal =>
          refine .program_runs (E0, s) _ ⟨hinit, rfl⟩ ?_
          refine .state_goes_wrong t (E0, s') (star_atomic_star Lwb hstar)
            ?_ ?_
          · intro u ts' hs
            rcases atomic_step_from_E0_inv hs rfl with ⟨v, s'', hstep⟩
            exact hnostep v s'' hstep
          · intro r hfin
            exact hnofinal r hfin.1
      | program_goes_initially_wrong hno =>
        refine .program_goes_initially_wrong ?_
        intro ts hinit
        exact hno ts.2 hinit.1
  · intro h
    cases h with
    | program_runs ts beh hinit hstate =>
      obtain ⟨tb, s⟩ := ts
      obtain ⟨hinitL, htb⟩ := hinit
      simp only at hinitL htb
      subst htb
      refine .program_runs s beh hinitL ?_
      cases hstate with
      | state_terminates t ts' r hstar hfinal =>
        obtain ⟨tb', s'⟩ := ts'
        obtain ⟨hfinL, htb'⟩ := hfinal
        simp only at hfinL htb'
        subst htb'
        exact .state_terminates t s' r (atomic_star_star hstar) hfinL
      | state_diverges t ts' hstar hsil =>
        obtain ⟨tb', s'⟩ := ts'
        rcases foreverSilent_inv hsil with ⟨ts'', hstep, _⟩
        rcases atomic_step_E0_inv hstep rfl with ⟨htb', _, _⟩
        simp only at htb'
        subst htb'
        exact .state_diverges t s' (atomic_star_star hstar)
          (atomic_forever_silent_forever_silent hsil)
      | state_reacts T hreact =>
        exact .state_reacts T
          (atomic_forever_reactive_forever_reactive Lwb hreact)
      | state_goes_wrong t ts' hstar hnostep hnofinal =>
        obtain ⟨tb', s'⟩ := ts'
        have hout : output_trace tb' := star_atomic_output_trace Lwb hstar
        have htb' : tb' = E0 := by
          apply Classical.byContradiction
          intro hne
          rcases atomic_step_of_buffer (ge := L.globalenv) hout hne with
            ⟨u, ts'', hs⟩
          exact hnostep u ts'' hs
        subst htb'
        refine .state_goes_wrong t s' (atomic_star_star hstar) ?_ ?_
        · intro u s'' hs
          cases u with
          | nil => exact hnostep E0 (E0, s'') (AtomicStep.silent hs)
          | cons ev tl => exact hnostep [ev] (tl, s'') (AtomicStep.start hs)
        · intro r hfin
          exact hnofinal r ⟨hfin, rfl⟩
    | program_goes_initially_wrong hno =>
      refine .program_goes_initially_wrong ?_
      intro s hinit
      exact hno (E0, s) ⟨hinit, rfl⟩

end Atomic

/-! ## `Behaviors.v`, section `INF_SEQ_DECOMP`

    Any infinite sequence of reductions is either reactive, or silent after
    finitely many transitions.  Missing from `LCC/Common/Behaviors.lean`;
    ported here.  CompCert packages the `forever` proof inside a dependent
    `tstate` record; since `Forever` is a `Prop` in Lean, it suffices to
    carry it as a side condition of `tstep`. -/

section InfSeqDecomp

/-- `Behaviors.tstep`: one transition between state/infinite-trace pairs
    that keeps the pair diverging. -/
def tstep {G : Type u} {S : Type v} (step : G → S → Trace → S → Prop) (ge : G)
    (t : Trace) (P Q : S × TraceInf) : Prop :=
  step ge P.1 t Q.1 ∧ P.2 = t *** Q.2 ∧ Forever step ge Q.1 Q.2

/-- `Behaviors.tsteps`. -/
inductive tsteps {G : Type u} {S : Type v} (step : G → S → Trace → S → Prop)
    (ge : G) : (S × TraceInf) → (S × TraceInf) → Prop where
  | refl (P : S × TraceInf) : tsteps step ge P P
  | left {t : Trace} {P Q R : S × TraceInf} :
      tstep step ge t P Q → tsteps step ge Q R → tsteps step ge P R

variable {G : Type u} {S : Type v} (step : G → S → Trace → S → Prop) (ge : G)

/-- `Behaviors.tsteps_trans`. -/
theorem tsteps_trans {P Q R : S × TraceInf} (h₁ : tsteps step ge P Q)
    (h₂ : tsteps step ge Q R) : tsteps step ge P R := by
  revert h₂
  induction h₁ with
  | refl _ => exact id
  | left hs _ ih => exact fun h₂ => .left hs (ih h₂)

/-- `Behaviors.tsteps_star`. -/
theorem tsteps_star {P Q : S × TraceInf} (h : tsteps step ge P Q) :
    ∃ t, Star step ge P.1 t Q.1 ∧ P.2 = t *** Q.2 := by
  induction h with
  | refl P => exact ⟨E0, .refl _, rfl⟩
  | left hs _ ih =>
    rcases ih with ⟨t', hstar, heq⟩
    obtain ⟨hstep, heqP, _⟩ := hs
    refine ⟨_, star_left step hstep hstar rfl, ?_⟩
    rw [heqP, heq]
    exact (Eappinf_assoc _ _ _).symm

/-- The diverging side condition is preserved along `tsteps`. -/
theorem tsteps_forever {P Q : S × TraceInf}
    (hf : Forever step ge P.1 P.2) (h : tsteps step ge P Q) :
    Forever step ge Q.1 Q.2 := by
  revert hf
  induction h with
  | refl P => exact id
  | left hs _ ih => exact fun _ => ih hs.2.2

/-- `Behaviors.treactive`. -/
def treactive (P : S × TraceInf) : Prop :=
  ∀ P₁, tsteps step ge P P₁ →
    ∃ P₂ P₃ t, tsteps step ge P₁ P₂ ∧ tstep step ge t P₂ P₃ ∧ t ≠ E0

/-- `Behaviors.tsilent`. -/
def tsilent (P : S × TraceInf) : Prop :=
  ∀ P₁ t P₂, tsteps step ge P P₁ → tstep step ge t P₁ P₂ → t = E0

/-- `Behaviors.treactive_or_tsilent`.  Uses classical logic, as in Coq. -/
theorem treactive_or_tsilent (P : S × TraceInf) :
    treactive step ge P ∨ ∃ Q, tsteps step ge P Q ∧ tsilent step ge Q := by
  classical
  by_cases h : ∃ Q, tsteps step ge P Q ∧ tsilent step ge Q
  · exact Or.inr h
  · left
    intro P₁ hP₁
    have hns : ¬ tsilent step ge P₁ := fun hs => h ⟨P₁, hP₁, hs⟩
    apply Classical.byContradiction
    intro hcon
    apply hns
    intro Q t Q' hQ hstep
    apply Classical.byContradiction
    intro hne
    exact hcon ⟨Q, Q', t, hQ, hstep, hne⟩

/-- `Behaviors.tsilent_forever_silent`. -/
theorem tsilent_forever_silent {P : S × TraceInf}
    (hf : Forever step ge P.1 P.2) (h : tsilent step ge P) :
    ForeverSilent step ge P.1 := by
  apply ForeverSilent.coinduct step ge
    (fun s => ∃ P : S × TraceInf, P.1 = s ∧ Forever step ge P.1 P.2 ∧
      tsilent step ge P)
  · rintro s ⟨P, rfl, hf, hsil⟩
    rcases forever_inv hf with ⟨s', t, T', hstep, hf', heq⟩
    have hts : tstep step ge t P (s', T') := ⟨hstep, heq, hf'⟩
    have ht : t = E0 := hsil P t (s', T') (.refl P) hts
    subst ht
    refine ⟨s', hstep, (s', T'), rfl, hf', ?_⟩
    intro P₁ u P₂ h₁ h₂
    exact hsil P₁ u P₂ (.left hts h₁) h₂
  · exact ⟨P, rfl, hf, h⟩

/-- `Behaviors.treactive_forever_reactive`. -/
theorem treactive_forever_reactive {P : S × TraceInf}
    (hf : Forever step ge P.1 P.2) (h : treactive step ge P) :
    ForeverReactive step ge P.1 P.2 := by
  apply ForeverReactive.coinduct step ge
    (fun s T => ∃ P : S × TraceInf, P.1 = s ∧ P.2 = T ∧
      Forever step ge P.1 P.2 ∧ treactive step ge P)
  · rintro s T ⟨P, rfl, rfl, hf, hreact⟩
    rcases hreact P (.refl P) with ⟨P₂, P₃, t, hsteps, hts, hne⟩
    rcases tsteps_star step ge hsteps with ⟨t', hstar, heq⟩
    obtain ⟨hstep, heq₂, hf₃⟩ := hts
    refine ⟨P₃.1, t' ** t, P₃.2, star_right step hstar hstep rfl, ?_,
      ⟨P₃, rfl, rfl, hf₃, ?_⟩, ?_⟩
    · intro hz
      exact hne (Eapp_E0_inv hz).2
    · intro Q hQ
      exact hreact Q (tsteps_trans step ge hsteps (.left ⟨hstep, heq₂, hf₃⟩ hQ))
    · rw [heq, heq₂]
      exact (Eappinf_assoc _ _ _).symm
  · exact ⟨P, rfl, rfl, hf, h⟩

/-- `Behaviors.forever_silent_or_reactive`. -/
theorem forever_silent_or_reactive {s : S} {T : TraceInf}
    (h : Forever step ge s T) :
    ForeverReactive step ge s T ∨
    ∃ t s' T', Star step ge s t s' ∧ ForeverSilent step ge s' ∧
      T = t *** T' := by
  rcases treactive_or_tsilent step ge (s, T) with hr | ⟨Q, hPQ, hsil⟩
  · exact Or.inl (treactive_forever_reactive step ge h hr)
  · rcases tsteps_star step ge hPQ with ⟨t, hstar, heq⟩
    exact Or.inr ⟨t, Q.1, Q.2, hstar,
      tsilent_forever_silent step ge (tsteps_forever step ge h hPQ) hsil, heq⟩

end InfSeqDecomp

/-! ## `Behaviors.v`, section `BIGSTEP_BEHAVIORS`

    Missing from `LCC/Common/Behaviors.lean`; ported here.  The big-step
    interface used is `Cstrategy.BigstepSemantics` / `Cstrategy.BigstepSound`
    (the frontend port carries its own copy of `Smallstep`'s records). -/

/-- `Behaviors.behavior_bigstep_terminates`. -/
theorem behavior_bigstep_terminates {B : Cstrategy.BigstepSemantics}
    {L : Semantics} (sound : Cstrategy.BigstepSound B L) {t : Trace}
    {r : Int32} (h : B.terminates t r) :
    ProgramBehaves L (.Terminates t r) := by
  rcases sound.terminates_sound t r h with ⟨s₁, s₂, hinit, hstar, hfin⟩
  exact .program_runs s₁ _ hinit (.state_terminates t s₂ r hstar hfin)

/-- `Behaviors.behavior_bigstep_diverges`. -/
theorem behavior_bigstep_diverges {B : Cstrategy.BigstepSemantics}
    {L : Semantics} (sound : Cstrategy.BigstepSound B L) {T : TraceInf}
    (h : B.diverges T) :
    ProgramBehaves L (.Reacts T) ∨
    ∃ t, ProgramBehaves L (.Diverges t) ∧ traceinf_prefix t T := by
  rcases sound.diverges_sound T h with ⟨s₁, hinit, hforever⟩
  rcases forever_silent_or_reactive L.step L.globalenv hforever with
    hr | ⟨t, s', T', hstar, hsil, heq⟩
  · exact Or.inl (.program_runs s₁ _ hinit (.state_reacts T hr))
  · exact Or.inr ⟨t,
      .program_runs s₁ _ hinit (.state_diverges t s' hstar hsil), ⟨T', heq⟩⟩

/-! ## Preservation of whole-program behaviors

    From the simulation diagrams proved in `Driver/Compiler.lean` it follows
    that whole-program observable behaviors are preserved. -/

section WholeProgram

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.transf_c_program_preservation`: every behavior of the
    generated assembly code is matched by a behavior of the source C code
    that it improves upon. -/
theorem transf_c_program_preservation (p : Csyntax.program) (tp : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv p)] {beh : ProgramBehavior}
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hbeh : ProgramBehaves (Asm.semantics tp) beh) :
    ∃ beh', ProgramBehaves (Csem.semantics p) beh' ∧
      behavior_improves beh' beh :=
  backward_simulation_behavior_improves
    (Compiler.transf_c_program_correct p tp htrans) hbeh

/-- `Complements.transf_c_program_is_refinement`: if the source C code cannot
    go wrong, the behavior of the generated assembly code is one of the
    possible behaviors of the source C code. -/
theorem transf_c_program_is_refinement (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics p) beh → not_wrong beh)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics tp) beh) :
    ProgramBehaves (Csem.semantics p) beh :=
  backward_simulation_same_safe_behavior
    (Compiler.transf_c_program_correct p tp htrans) hsafe hbeh

/-- `Complements.transf_cstrategy_program_preservation`: for the C evaluation
    strategy implemented by the compiler, the preservation results are
    stronger — behaviors are preserved in both directions. -/
theorem transf_cstrategy_program_preservation (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp) :
    (∀ beh, ProgramBehaves (Cstrategy.semantics p) beh →
        ∃ beh', ProgramBehaves (Asm.semantics tp) beh' ∧
          behavior_improves beh beh') ∧
    (∀ beh, ProgramBehaves (Asm.semantics tp) beh →
        ∃ beh', ProgramBehaves (Cstrategy.semantics p) beh' ∧
          behavior_improves beh' beh) ∧
    (∀ beh, not_wrong beh → ProgramBehaves (Cstrategy.semantics p) beh →
        ProgramBehaves (Asm.semantics tp) beh) ∧
    (∀ beh, (∀ beh', ProgramBehaves (Cstrategy.semantics p) beh' →
          not_wrong beh') →
        ProgramBehaves (Asm.semantics tp) beh →
        ProgramBehaves (Cstrategy.semantics p) beh) := by
  have WBT : well_behaved_traces (Cstrategy.semantics p) :=
    (Cstrategy.semantics_strongly_receptive p).ssr_well_behaved
  obtain ⟨hfwd, hbwd⟩ := Compiler.cstrategy_semantic_preservation p tp
    (Compiler.transf_c_program_match htrans)
  refine ⟨fun _ h => forward_simulation_behavior_improves hfwd h, ?_,
    fun _ hnw h => forward_simulation_same_safe_behavior hfwd h hnw, ?_⟩
  · intro beh h
    rcases backward_simulation_behavior_improves hbwd h with ⟨beh₁, hb₁, himp⟩
    exact ⟨beh₁, (atomic_behaviors WBT beh₁).mpr hb₁, himp⟩
  · intro beh hsafe h
    exact (atomic_behaviors WBT beh).mpr
      (backward_simulation_same_safe_behavior hbwd
        (fun b hb => hsafe b ((atomic_behaviors WBT b).mpr hb)) h)

/-- `Complements.bigstep_cstrategy_preservation`: the alternate big-step
    semantics for `Cstrategy` also establishes behaviors of the generated
    assembly code. -/
theorem bigstep_cstrategy_preservation (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (htrans : Compiler.transf_c_program p = .ok tp) :
    (∀ t r, Cstrategy.bigstep_program_terminates p t r →
        ProgramBehaves (Asm.semantics tp) (.Terminates t r)) ∧
    (∀ T, Cstrategy.bigstep_program_diverges p T →
        ProgramBehaves (Asm.semantics tp) (.Reacts T) ∨
        ∃ t, ProgramBehaves (Asm.semantics tp) (.Diverges t) ∧
          traceinf_prefix t T) := by
  obtain ⟨-, -, hsafe, -⟩ := transf_cstrategy_program_preservation p tp htrans
  refine ⟨fun t r hterm => ?_, fun T hdiv => ?_⟩
  · exact hsafe _ trivial
      (behavior_bigstep_terminates (Cstrategy.bigstep_semantics_sound p) hterm)
  · rcases behavior_bigstep_diverges (Cstrategy.bigstep_semantics_sound p)
      hdiv with hr | ⟨t, hd, hpref⟩
    · exact Or.inl (hsafe _ trivial hr)
    · exact Or.inr ⟨t, hsafe _ trivial hd, hpref⟩

end WholeProgram

/-! ## Satisfaction of specifications -/

/-- `Complements.specification`: a set of observable behaviors. -/
def specification : Type := ProgramBehavior → Prop

/-- `Complements.c_program_satisfies_spec`. -/
def c_program_satisfies_spec [ExternalCalls] (p : Csyntax.program)
    (spec : specification) : Prop :=
  ∀ beh, ProgramBehaves (Csem.semantics p) beh → spec beh

/-- `Complements.asm_program_satisfies_spec`. -/
def asm_program_satisfies_spec [ExternalCalls] (p : Asm.program)
    (spec : specification) : Prop :=
  ∀ beh, ProgramBehaves (Asm.semantics p) beh → spec beh

/-- `Complements.safety_enforcing_specification`: a specification that
    excludes ``going wrong'' behaviors. -/
def safety_enforcing_specification (spec : specification) : Prop :=
  ∀ beh, spec beh → not_wrong beh

/-- `Complements.c_program_has_initial_trace`. -/
def c_program_has_initial_trace [ExternalCalls] (p : Csyntax.program)
    (t : Trace) : Prop :=
  ∀ beh, ProgramBehaves (Csem.semantics p) beh → behavior_prefix t beh

/-- `Complements.asm_program_has_initial_trace`. -/
def asm_program_has_initial_trace [ExternalCalls] (p : Asm.program)
    (t : Trace) : Prop :=
  ∀ beh, ProgramBehaves (Asm.semantics p) beh → behavior_prefix t beh

/-- Shared endgame of the four ``property preservation'' corollaries: a
    source behavior `beh'` improving to `beh` is either `beh` itself, or
    goes wrong on a prefix of `beh`. -/
private theorem improves_cases {beh beh' : ProgramBehavior}
    (himp : behavior_improves beh' beh) :
    beh' = beh ∨ ∃ t b, beh' = .GoesWrong t ∧ beh = behavior_app t b := by
  rcases himp with heq | ⟨t, hwrong, b, heqb⟩
  · exact Or.inl heq
  · exact Or.inr ⟨t, b, hwrong, heqb⟩

section Specifications

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.transf_c_program_preserves_spec`: CompCert compilation
    preserves safety-enforcing specifications. -/
theorem transf_c_program_preserves_spec (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (spec : specification)
    (htrans : Compiler.transf_c_program p = .ok tp)
    (hses : safety_enforcing_specification spec)
    (hcsat : c_program_satisfies_spec p spec) :
    asm_program_satisfies_spec tp spec := by
  intro beh hbeh
  rcases transf_c_program_preservation p tp htrans hbeh with
    ⟨beh', hcexec, himp⟩
  have hspec := hcsat beh' hcexec
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hspec
  · rw [hwrong] at hspec
    have hnw : not_wrong (ProgramBehavior.GoesWrong t) := hses _ hspec
    simp [not_wrong] at hnw

/-- `Complements.transf_c_program_preserves_initial_trace`: the ``initial
    trace'' liveness property is preserved by compilation. -/
theorem transf_c_program_preserves_initial_trace (p : Csyntax.program)
    (tp : Asm.program) [Cstrategy.StrategyDecisions (Csem.globalenv p)]
    (t : Trace) (htrans : Compiler.transf_c_program p = .ok tp)
    (hctrace : c_program_has_initial_trace p t) :
    asm_program_has_initial_trace tp t := by
  intro beh hbeh
  rcases transf_c_program_preservation p tp htrans hbeh with
    ⟨beh', hcexec, himp⟩
  have hpref := hctrace beh' hcexec
  rcases improves_cases himp with heq | ⟨t', b, hwrong, heqb⟩
  · exact heq ▸ hpref
  · rcases hpref with ⟨beh₁', heq'⟩
    rw [heq'] at hwrong
    cases beh₁' with
    | Terminates _ _ => simp [behavior_app] at hwrong
    | Diverges _ => simp [behavior_app] at hwrong
    | Reacts _ => simp [behavior_app] at hwrong
    | GoesWrong t₀ =>
      simp only [behavior_app, ProgramBehavior.GoesWrong.injEq] at hwrong
      subst hwrong
      exact ⟨behavior_app t₀ b, heqb.trans (behavior_app_assoc t t₀ b)⟩

end Specifications

/-! ## Extension to separate compilation

    CompCert's `SEPARATE_COMPILATION` section.  Coq defines `asm_program`
    as `proj1_sig compiled_linking_succeeds`; here the linked assembly
    program and its defining equation are taken as parameters, which is
    equivalent and avoids a `Type`-valued choice. -/

section SeparateCompilation

variable [ExternalCalls] [Compiler.CompilerPrinters] [CompilerOptions]
  [SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
  [Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
  [Inlining.InliningOracle] [Linearize.EnumerationOracle]
  [Allocation.RegallocOracle]

/-- `Complements.compiled_linking_succeeds`: linking the assembly units
    obtained by separate compilation succeeds. -/
theorem compiled_linking_succeeds (c_units : NList Csyntax.program)
    (asm_units : NList Asm.program) (c_program : Csyntax.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program) :
    ∃ asm_program, link_list asm_units = some asm_program := by
  rcases Compiler.separate_transf_c_program_correct c_units asm_units
    c_program hsep hlink with ⟨a, hA, _⟩
  exact ⟨a, hA⟩

/-- `Complements.separate_transf_c_program_preservation`: every behavior of
    the linked assembly program improves upon a behavior of the linked C
    program. -/
theorem separate_transf_c_program_preservation
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics asm_program) beh) :
    ∃ beh', ProgramBehaves (Csem.semantics c_program) beh' ∧
      behavior_improves beh' beh := by
  rcases Compiler.separate_transf_c_program_correct c_units asm_units
    c_program hsep hlink with ⟨a, hA, hsim⟩
  have heq : a = asm_program := Option.some.inj (hA.symm.trans hasm)
  subst heq
  exact backward_simulation_behavior_improves hsim hbeh

/-- `Complements.separate_transf_c_program_is_refinement`. -/
theorem separate_transf_c_program_is_refinement
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hsafe : ∀ beh, ProgramBehaves (Csem.semantics c_program) beh →
      not_wrong beh)
    {beh : ProgramBehavior}
    (hbeh : ProgramBehaves (Asm.semantics asm_program) beh) :
    ProgramBehaves (Csem.semantics c_program) beh := by
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hcexec
  · have hnw := hsafe beh' hcexec
    rw [hwrong] at hnw
    simp [not_wrong] at hnw

/-- `Complements.separate_transf_c_program_preserves_spec`. -/
theorem separate_transf_c_program_preserves_spec
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (spec : specification)
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hses : safety_enforcing_specification spec)
    (hcsat : c_program_satisfies_spec c_program spec) :
    asm_program_satisfies_spec asm_program spec := by
  intro beh hbeh
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  have hspec := hcsat beh' hcexec
  rcases improves_cases himp with heq | ⟨t, b, hwrong, _⟩
  · exact heq ▸ hspec
  · rw [hwrong] at hspec
    have hnw : not_wrong (ProgramBehavior.GoesWrong t) := hses _ hspec
    simp [not_wrong] at hnw

/-- `Complements.separate_transf_c_program_preserves_initial_trace`. -/
theorem separate_transf_c_program_preserves_initial_trace
    (c_units : NList Csyntax.program) (asm_units : NList Asm.program)
    (c_program : Csyntax.program) (asm_program : Asm.program)
    [Cstrategy.StrategyDecisions (Csem.globalenv c_program)]
    (t : Trace)
    (hsep : NListForall2
      (fun cu tcu => Compiler.transf_c_program cu = .ok tcu) c_units asm_units)
    (hlink : link_list c_units = some c_program)
    (hasm : link_list asm_units = some asm_program)
    (hctrace : c_program_has_initial_trace c_program t) :
    asm_program_has_initial_trace asm_program t := by
  intro beh hbeh
  rcases separate_transf_c_program_preservation c_units asm_units c_program
    asm_program hsep hlink hasm hbeh with ⟨beh', hcexec, himp⟩
  have hpref := hctrace beh' hcexec
  rcases improves_cases himp with heq | ⟨t', b, hwrong, heqb⟩
  · exact heq ▸ hpref
  · rcases hpref with ⟨beh₁', heq'⟩
    rw [heq'] at hwrong
    cases beh₁' with
    | Terminates _ _ => simp [behavior_app] at hwrong
    | Diverges _ => simp [behavior_app] at hwrong
    | Reacts _ => simp [behavior_app] at hwrong
    | GoesWrong t₀ =>
      simp only [behavior_app, ProgramBehavior.GoesWrong.injEq] at hwrong
      subst hwrong
      exact ⟨behavior_app t₀ b, heqb.trans (behavior_app_assoc t t₀ b)⟩

end SeparateCompilation

end Complements
end LCC
