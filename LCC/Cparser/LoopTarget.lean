/-
  Realizing a common computation tree using C2C's exact typed loop semantics.
  The proof works at the same fuel as the common tree, with writes restricted
  to the local slots available upon function entry.
-/
import LCC.Cparser.LoopCode

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

def Ready (ids : List Nat) : Flow → Prop
  | .normal ρ | .broken ρ | .continued ρ => Live ids ρ
  | .returned _ => True

def Realizes (ids : List Nat) (act : Option Flow) (o : Exit) : Prop :=
  ∃ p, act = some p ∧ project p = o ∧ Ready ids p

private theorem realize_next {ids : List Nat} {act : Option Flow} {x y : Exit}
    {k : Store → Option Flow} {K : State → Option Exit}
    (ha : Realizes ids act x) (h : x.next K = some y)
    (hk : ∀ τ, Live ids τ → K (read τ) = some y → Realizes ids (k τ) y) :
    Realizes ids (act >>= fun p => sequence p k) y := by
  obtain ⟨p, rfl, rfl, hp⟩ := ha
  cases p with
  | normal τ => exact hk τ hp h
  | _ => cases h; exact ⟨_, rfl, rfl, hp⟩

private theorem realize_again {ids : List Nat} {act : Option Flow} {x y : Exit}
    {k : Store → Option Flow} {K : State → Option Exit}
    (ha : Realizes ids act x) (h : x.again K = some y)
    (hk : ∀ τ, Live ids τ → K (read τ) = some y → Realizes ids (k τ) y) :
    Realizes ids (act >>= fun p => repeatFrom p k) y := by
  obtain ⟨p, rfl, rfl, hp⟩ := ha
  cases p with
  | normal τ | continued τ => exact hk τ hp h
  | _ => cases h; exact ⟨_, rfl, rfl, hp⟩

theorem target_realizes {ids : List Nat} {n : Nat} {ρ : Store} {s : C.stmt} {o : Exit}
    (ht : target ids s) (hl : Live ids ρ) (h : run n (read ρ) (lower s) = some o) :
    Realizes ids (Loops.run n ρ s) o := by
  induction n generalizing ρ s o with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, l⟩
    cases d <;> try contradiction
    case Sskip =>
      cases h
      exact ⟨.normal ρ, by simp [Loops.run, evalStmt, liftOutcome], rfl, hl⟩
    case Sbreak | Scontinue =>
      cases h
      exact ⟨_, rfl, rfl, hl⟩
    case Sdo e =>
      rw [lower, run] at h
      obtain ⟨σ, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨τ, hr, rfl, hv⟩ := effect_target hl ht he
      exact ⟨.normal τ, by simp [Loops.run, evalStmt, liftOutcome, hr], rfl, hv⟩
    case Sreturn a =>
      cases a with
      | none => contradiction
      | some e =>
        rw [lower, run, term_eval] at h
        obtain ⟨v, he, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨.returned v, by simp [Loops.run, evalStmt, liftOutcome, he], rfl, trivial⟩
    case Sseq s t =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      rw [lower, run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [Loops.run]
      exact realize_next (ih hx.1 hl hp) ho (fun _ => ih hx.2)
    case Sif a t f =>
      have hx := Bool.and_eq_true _ _ |>.mp ht
      rw [lower, run, term_test] at h
      rw [Loops.run]
      cases he : test ρ a with
      | none => simp [he] at h
      | some b =>
        cases b
        · rw [he] at h
          exact ih hx.2 hl h
        · rw [he] at h
          exact ih hx.1 hl h
    case Swhile a b =>
      rw [lower, run, term_test] at h
      rw [Loops.run]
      cases he : test ρ a with
      | none => simp [he] at h
      | some val =>
        cases val
        · rw [he] at h
          cases h
          exact ⟨_, rfl, rfl, hl⟩
        · rw [he] at h
          simp only [bind, Option.bind_some, if_true] at h ⊢
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          exact realize_again (ih (s := b) ht hl hp) ho
            (fun _ => ih (s := ⟨.Swhile a b, l⟩) ht)
    case Sdowhile b a =>
      rw [lower, run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      rw [Loops.run]
      refine realize_again (ih (s := b) ht hl hp) ho ?_
      intro τ hv hr
      rw [term_test] at hr
      cases he : test τ a with
      | none => simp [he] at hr
      | some v =>
        cases v
        · rw [he] at hr
          cases hr
          exact ⟨_, rfl, rfl, hv⟩
        · rw [he] at hr
          exact ih (s := ⟨.Sdowhile b a, l⟩) ht hv hr
    case Sfor i a j b =>
      simp only [target, Bool.and_eq_true] at ht
      rw [lower, run] at h
      obtain ⟨σ, hi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨τ, hτ, rfl, hv⟩ := clause_target hl ht.1.1 hi
      rw [term_test] at h
      rw [Loops.run, hτ]
      simp only [bind, Option.bind_some]
      cases he : test τ a with
      | none => simp [he] at h
      | some v =>
        cases v
        · rw [he] at h
          cases h
          exact ⟨_, rfl, rfl, hv⟩
        · rw [he] at h
          simp only [bind, Option.bind_some, if_true] at h ⊢
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          refine realize_again (ih ht.2 hv hp) ho ?_
          intro μ hu hr
          obtain ⟨ν, hj, hr⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨ω, hw, rfl, hl'⟩ := clause_target hu ht.1.2 hj
          rw [hw]
          have hn : target ids ⟨.Sfor ⟨.Sskip, l⟩ a j b, l⟩ :=
            Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl, ht.1.2⟩, ht.2⟩
          exact ih hn hl' hr

end LCC.Cparser.LoopProof
