/-
  A proof principle for closed Csyntax runs with observable events, over
  every nondeterministic Csem transition. A run has a goal, which is the
  result with all the events of the program. A state is reached with the
  events that have been emitted so far.
-/
import LCC.Cfrontend.C2CExit
import LCC.Cfrontend.C2CCallExpr

namespace LCC.Cfrontend.C2CProof
open Csem Smallstep

variable [ExternalCalls]

/-- Every execution from this state, where the events `O` have been emitted,
    ends with the result `r.1` and has then emitted `r.2`. -/
inductive Runs (ge : genv) (r : Int32 × Trace) : Trace → state → Prop where
  | done (m : Mem) : Runs ge r r.2 (.Returnstate (.Vint r.1) .Kstop m)
  | next {O : Trace} {s : state}
      (nonfinal : ∀ x, ¬final_state s x)
      (progress : ∃ t s', step ge s t s')
      (all : ∀ t s', step ge s t s' → Runs ge r (O ++ t) s') : Runs ge r O s

namespace Runs

variable {ge : genv} {r : Int32 × Trace} {O : Trace} {s s' : state} {t : Trace}

theorem unique_step (hstep : step ge s E0 s') (hnf : ∀ x, ¬final_state s x)
    (hdet : ∀ t z, step ge s t z → t = E0 ∧ z = s') (h : Runs ge r O s') : Runs ge r O s := by
  refine .next hnf ⟨_, s', hstep⟩ fun t z hs => ?_
  obtain ⟨rfl, rfl⟩ := hdet t z hs
  rwa [E0, List.append_nil]

theorem step_inv (h : Runs ge r O s) (hs : step ge s t s') : Runs ge r (O ++ t) s' := by
  cases h with
  | next _ _ all => exact all t s' hs
  | done => rcases hs with hs | hs <;> cases hs

theorem star_inv (h : Runs ge r O s) (hs : Star step ge s t s') : Runs ge r (O ++ t) s' := by
  induction hs generalizing O with
  | refl => rwa [E0, List.append_nil]
  | step hs _ heq ih =>
    have := ih (h.step_inv hs)
    rw [heq]
    rwa [List.append_assoc] at this

theorem no_divergence (h : Runs ge r O s) : ¬ForeverSilent step ge s := by
  induction h with
  | done =>
    intro hd
    obtain ⟨_, hs, _⟩ := foreverSilent_inv hd
    rcases hs with hs | hs <;> cases hs
  | next _ _ _ ih =>
    intro hd
    obtain ⟨s', hs, hd'⟩ := foreverSilent_inv hd
    exact ih E0 s' hs hd'

/-- What has been emitted is a part of the events of the goal. -/
theorem emitted (h : Runs ge r O s) : ∃ T, r.2 = O ++ T := by
  induction h with
  | done => exact ⟨[], (List.append_nil _).symm⟩
  | next _ hp _ ih =>
    obtain ⟨t, s', hs⟩ := hp
    obtain ⟨T, hT⟩ := ih t s' hs
    exact ⟨t ++ T, by rw [hT, List.append_assoc]⟩

/-- An infinite execution with infinitely many events would emit more than
    the goal has. -/
theorem not_reactive : ∀ (n : Nat) {O : Trace} {s : state} {T : TraceInf}, Runs ge r O s →
    r.2.length < O.length + n → ¬ ForeverReactive step ge s T
  | 0, O, _, _, h, hn, _ => by
    obtain ⟨T, hT⟩ := h.emitted
    rw [hT, List.length_append] at hn
    omega
  | n+1, O, s, T, h, hn, hr => by
    obtain ⟨s', t, T', hs, ht, hr, _⟩ := foreverReactive_inv hr
    refine not_reactive n (h.star_inv hs) ?_ hr
    have := List.length_pos_iff.mpr ht
    rw [List.length_append]
    omega

/-- The executions of all kinds, from a state with a goal. -/
theorem behavior {p : Csyntax.program} {beh : ProgramBehavior} (h : Runs (globalenv p) r [] s)
    (hb : StateBehaves (semantics p) s beh) : beh = .Terminates r.2 r.1 := by
  cases hb with
  | state_terminates _ _ _ hs hf =>
    have hx := h.star_inv hs
    rw [List.nil_append] at hx
    cases hf
    cases hx with
    | next hnf => exact False.elim (hnf _ (.final_state_intro _ _))
    | done => rfl
  | state_diverges _ _ hs hd => exact False.elim ((h.star_inv hs).no_divergence hd)
  | state_reacts _ hi =>
    exact False.elim (not_reactive (r.2.length + 1) h (by simp) hi)
  | state_goes_wrong _ _ hs hn hnf =>
    have hx := h.star_inv hs
    cases hx with
    | done => exact False.elim (hnf _ (.final_state_intro _ _))
    | next _ hp =>
      obtain ⟨_, _, hx⟩ := hp
      exact False.elim (hn _ _ hx)

theorem program {p : Csyntax.program} (hinit : initial_state p s)
    (h : Runs (globalenv p) r [] s) (beh : ProgramBehavior) :
    ProgramBehaves (semantics p) beh ↔ beh = .Terminates r.2 r.1 := by
  have forward : ∀ b, ProgramBehaves (semantics p) b → b = .Terminates r.2 r.1 := by
    intro b hb
    cases hb with
    | program_runs s' b hi hs =>
      obtain rfl := Exits.initial_unique hinit hi
      exact h.behavior hs
    | program_goes_initially_wrong hw => exact False.elim (hw s hinit)
  refine ⟨forward beh, ?_⟩
  rintro rfl
  obtain ⟨b, hb⟩ := program_behaves_exists (semantics p)
  exact forward b hb ▸ hb

/-! ## Steps of an activation -/

variable {f : Csyntax.function} {k : cont} {e : env} {m : Mem} {st : Csyntax.statement} {v : Val} {ty : Ctypes.type}

theorem of_statement (hs : sstep ge (.State f st k e m) E0 s')
    (hdet : ∀ t z, sstep ge (.State f st k e m) t z → t = E0 ∧ z = s')
    (h : Runs ge r O s') : Runs ge r O (.State f st k e m) := by
  refine unique_step (.inr hs) (by intro x hx; cases hx) ?_ h
  intro t z hz
  rcases hz with hz | hz
  · cases hz
  · exact hdet t z hz

theorem value (hs : sstep ge (.ExprState f (.Eval v ty) k e m) E0 s')
    (hdet : ∀ t z, sstep ge (.ExprState f (.Eval v ty) k e m) t z → t = E0 ∧ z = s')
    (h : Runs ge r O s') : Runs ge r O (.ExprState f (.Eval v ty) k e m) := by
  refine unique_step (.inr hs) (by intro x hx; cases hx) ?_ h
  intro t z hz
  rcases hz with hz | hz
  · have := Cexec.estep_not_val ge hz
    contradiction
  · exact hdet t z hz

theorem returned {C : Csyntax.expr → Csyntax.expr} (h : Runs ge r O (.ExprState f (C (.Eval v ty)) k e m)) :
    Runs ge r O (.Returnstate v (.Kcall f e C ty k) m) := by
  refine unique_step (.inr (.step_returnstate ..)) (by intro x hx; cases hx) ?_ h
  rintro t z (hz | hz) <;> cases hz
  exact ⟨rfl, rfl⟩

end Runs
end LCC.Cfrontend.C2CProof
