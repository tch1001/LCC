/-
  A proof principle for a closed Csyntax run with no observable events.
  We quantify over every nondeterministic Csem transition. In particular,
  exhibiting just one terminating path would not suffice here.
-/
import LCC.Cfrontend.Csem
import LCC.Common.Behaviors

namespace LCC.Cfrontend.C2CProof
open Csem Smallstep

variable [ExternalCalls]

/-- A well-founded tree of all executions. Every internal node has at least
    one outgoing edge and every leaf is a successful return of the same int. -/
inductive Exits (ge : genv) (r : Int32) : state → Prop where
  | done (m : Mem) : Exits ge r (.Returnstate (.Vint r) .Kstop m)
  | next {s : state}
      (nonfinal : ∀ x, ¬final_state s x)
      (progress : ∃ s', step ge s E0 s')
      (silent : ∀ t s', step ge s t s' → t = E0)
      (all : ∀ t s', step ge s t s' → Exits ge r s') :
      Exits ge r s

namespace Exits

variable {ge : genv} {r : Int32} {s s' : state} {t : Trace}

theorem unique_step (hstep : step ge s E0 s')
    (hnf : ∀ x, ¬final_state s x)
    (hdet : ∀ t z, step ge s t z → t = E0 ∧ z = s')
    (h : Exits ge r s') : Exits ge r s := by
  refine .next hnf ⟨s', hstep⟩ (fun t z hs => (hdet t z hs).1) ?_
  intro t z hs
  obtain ⟨_, rfl⟩ := hdet t z hs
  exact h

theorem step_inv (h : Exits ge r s) (hs : step ge s t s') :
    t = E0 ∧ Exits ge r s' := by
  cases h with
  | next _ _ silent hall => exact ⟨silent t s' hs, hall t s' hs⟩
  | done => rcases hs with hs | hs <;> cases hs

theorem star_inv (h : Exits ge r s) (hs : Star step ge s t s') :
    t = E0 ∧ Exits ge r s' := by
  induction hs with
  | refl => exact ⟨rfl, h⟩
  | step hs _ heq ih =>
    obtain ⟨rfl, hx⟩ := h.step_inv hs
    obtain ⟨rfl, hy⟩ := ih hx
    exact ⟨heq, hy⟩

theorem no_divergence (h : Exits ge r s) : ¬ForeverSilent step ge s := by
  induction h with
  | done =>
    intro hd
    obtain ⟨_, hs, _⟩ := foreverSilent_inv hd
    rcases hs with hs | hs <;> cases hs
  | next _ _ _ _ ih =>
    intro hd
    obtain ⟨s', hs, hd'⟩ := foreverSilent_inv hd
    exact ih E0 s' hs hd'

/-- The four constructors of StateBehaves cover finite execution,
    divergence, infinite observable traces and stuck executions. -/
theorem behavior {p : Csyntax.program} {beh : ProgramBehavior}
    (h : Exits (globalenv p) r s)
    (hb : StateBehaves (semantics p) s beh) :
    beh = .Terminates E0 r := by
  cases hb with
  | state_terminates _ _ _ hs hf =>
    obtain ⟨rfl, hx⟩ := h.star_inv hs
    cases hx with
    | next hnf => exact False.elim (hnf _ hf)
    | done => cases hf; rfl
  | state_diverges _ _ hs hd =>
    exact False.elim ((h.star_inv hs).2.no_divergence hd)
  | state_reacts _ hi =>
    obtain ⟨_, _, _, hs, hn, _⟩ := foreverReactive_inv hi
    exact False.elim (hn (h.star_inv hs).1)
  | state_goes_wrong _ _ hs hn hnf =>
    cases (h.star_inv hs).2 with
    | done => exact False.elim (hnf _ (.final_state_intro _ _))
    | next _ hp =>
      obtain ⟨_, hx⟩ := hp
      exact False.elim (hn _ _ hx)

omit [ExternalCalls] in
theorem initial_unique {p : Csyntax.program} (h : initial_state p s)
    (h' : initial_state p s') : s = s' := by
  cases h with
  | initial_state_intro b f m hm hb hf _ =>
    cases h' with
    | initial_state_intro b' f' m' hm' hb' hf' _ =>
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain rfl := Option.some.inj (hf.symm.trans hf')
      obtain rfl := Option.some.inj (hm.symm.trans hm')
      rfl

theorem program {p : Csyntax.program} (hinit : initial_state p s)
    (h : Exits (globalenv p) r s) (beh : ProgramBehavior) :
    ProgramBehaves (semantics p) beh ↔ beh = .Terminates E0 r := by
  have forward : ∀ b, ProgramBehaves (semantics p) b → b = .Terminates E0 r := by
    intro b hb
    cases hb with
    | program_runs s' b hi hs =>
      obtain rfl := initial_unique hinit hi
      exact h.behavior hs
    | program_goes_initially_wrong hw => exact False.elim (hw s hinit)
  refine ⟨forward beh, ?_⟩
  rintro rfl
  obtain ⟨b, hb⟩ := program_behaves_exists (semantics p)
  exact forward b hb ▸ hb

end Exits
end LCC.Cfrontend.C2CProof
