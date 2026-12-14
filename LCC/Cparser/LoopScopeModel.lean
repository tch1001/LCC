/-
  A hoisted computation may retain more initialized slots than a lexical
  source computation. The relation preserves every defined source read.
-/
import LCC.Cparser.ScopedLoopSemantics

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

def Includes (α β : State) : Prop := ∀ i v, α i = some v → β i = some v

theorem Includes.refl (α : State) : Includes α α := fun _ _ h => h

theorem Includes.put {α β : State} (h : Includes α β) (i : Nat) (v : Int32) :
    Includes (put α i v) (put β i v) := by
  intro j w hw
  unfold LoopProof.put at hw ⊢
  split
  · rwa [if_pos (by assumption)] at hw
  · rw [if_neg (by assumption)] at hw
    exact h _ _ hw

theorem Includes.restrict {ρ : Store} {β : State} (h : Includes (read ρ) β) (before : Store) :
    Includes (read (ScopedLoops.restrict before ρ)) β := by
  intro i v hv
  rw [ScopedLoops.read_restrict] at hv
  split at hv
  · exact h _ _ hv
  · contradiction

private theorem binary_refine {op : C.binary_operator} {x v : Int32}
    {f g : Unit → Option Int32} (h : ∀ y, f () = some y → g () = some y)
    (he : binary op x f = some v) : binary op x g = some v := by
  unfold binary at he ⊢
  split
  · rwa [if_pos (by assumption)] at he
  rw [if_neg (by assumption)] at he
  split
  · rwa [if_pos (by assumption)] at he
  rw [if_neg (by assumption)] at he
  cases hf : f () with
  | none => rw [hf] at he; contradiction
  | some y => rw [hf] at he; rw [h y hf]; exact he

theorem Includes.term {α β : State} (h : Includes α β) (a : Term) {v : Int32}
    (ha : a.eval α = some v) : a.eval β = some v := by
  induction a generalizing v with
  | invalid => contradiction
  | lit => exact ha
  | var => exact h _ _ ha
  | un op a ih =>
    rw [Term.eval] at ha ⊢
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp ha
    rw [ih hx]
    exact hy
  | bin op a b iha ihb =>
    rw [Term.eval] at ha ⊢
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp ha
    rw [iha hx]
    exact binary_refine (f := fun _ => b.eval α) (g := fun _ => b.eval β)
      (op := op) (x := x) (fun _ => ihb) hy
  | cond c a b ihc iha ihb =>
    rw [Term.eval] at ha ⊢
    obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp ha
    rw [ihc hx]
    simp only [bind, Option.bind_some]
    split
    · rw [if_pos (by assumption)] at hy
      exact ihb hy
    · rw [if_neg (by assumption)] at hy
      exact iha hy

theorem Includes.test {ρ : Store} {β : State} (h : Includes (read ρ) β)
    {a : C.exp} {b : Bool} (ht : Loops.test ρ a = some b) :
    (LoopProof.term a).truth β = some b := by
  rw [← term_test] at ht
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [Term.truth, h.term _ hx]
  rfl

theorem Includes.action {α β α' : State} (h : Includes α β) {a : Act}
    (ha : a.exec α = some α') : ∃ β', a.exec β = some β' ∧ Includes α' β' := by
  cases a with
  | invalid => contradiction
  | skip => cases ha; exact ⟨_, rfl, h⟩
  | assign i e =>
    rw [Act.exec] at ha
    obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp ha
    cases he
    exact ⟨_, by rw [Act.exec, h.term _ hx]; rfl, h.put _ _⟩
  | demand e =>
    rw [Act.exec] at ha
    obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp ha
    cases he
    exact ⟨_, by rw [Act.exec, h.term _ hx]; rfl, h⟩

inductive Matches : Flow → Exit → Prop where
  | normal {ρ σ} : Includes (read ρ) σ → Matches (.normal ρ) (.normal σ)
  | broken {ρ σ} : Includes (read ρ) σ → Matches (.broken ρ) (.broken σ)
  | continued {ρ σ} : Includes (read ρ) σ → Matches (.continued ρ) (.continued σ)
  | returned (v : Int32) : Matches (.returned v) (.returned v)

theorem Matches.leave {o : Flow} {z : Exit} (h : Matches o z) (before : Store) :
    Matches (ScopedLoops.leave before o) z := by
  cases h with
  | normal h => exact .normal (h.restrict _)
  | broken h => exact .broken (h.restrict _)
  | continued h => exact .continued (h.restrict _)
  | returned => exact .returned _

end LCC.Cparser.LoopProof
