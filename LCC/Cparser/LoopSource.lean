/-
  Successful evaluation of a pre-hoisting block implies convergence of
  its common symbolic tree. No result of running a target is assumed.
-/
import LCC.Cparser.LoopCode

namespace LCC.Cparser.LoopProof
open CSemantics CSemantics.Loops

private theorem chain {ρ : Store} {o p : Flow} {x y : Code}
    {k : Store → Option Flow} {join : Code → Code → Code}
    (hj : ∀ {σ : State} {u v : Exit}, Converges σ x u →
      (∀ τ, u = .normal τ → Converges τ y v) →
      ((∀ τ, u ≠ .normal τ) → v = u) → Converges σ (join x y) v)
    (h : Converges (read ρ) x (project o)) (hp : sequence o k = some p)
    (hk : ∀ τ, k τ = some p → Converges (read τ) y (project p)) :
    Converges (read ρ) (join x y) (project p) := by
  apply hj h
  · intro τ he
    cases o <;> try contradiction
    cases he
    exact hk _ hp
  · intro he
    cases o with
    | normal σ => exact False.elim (he (read σ) rfl)
    | _ => cases hp; rfl

private theorem again {ρ : Store} {o p : Flow} {x : Code}
    {k : Store → Option Flow} (K : Nat → State → Option Exit)
    (h : Converges (read ρ) x (project o))
    (hp : repeatFrom o k = some p)
    (hk : ∀ τ, k τ = some p → ∃ j, ∀ n ≥ j, K n (read τ) = some (project p)) :
    ∃ j, ∀ n ≥ j, (run n (read ρ) x >>= fun v => v.again (K n)) = some (project p) := by
  obtain ⟨i, hi⟩ := h
  cases o with
  | normal τ | continued τ =>
    obtain ⟨j, hj⟩ := hk τ hp
    refine ⟨max i j, fun n hn => ?_⟩
    rw [hi n (by omega)]
    exact hj n (by omega)
  | broken _ | returned _ =>
    cases hp
    refine ⟨i, fun n hn => ?_⟩
    rw [hi n hn]
    rfl

private theorem block {n : Nat}
    (ih : ∀ {ρ : Store} {s : C.stmt} {o : Flow}, source s →
      TypedLoops.run n ρ s = some o → Converges (read ρ) (lower s) (project o))
    {ss : List C.stmt} {ρ : Store} {o : Flow} (hs : sourceBlock ss)
    (h : TypedLoops.runBlock n ρ ss = some o) :
    Converges (read ρ) (lowerBlock ss) (project o) := by
  induction ss generalizing ρ o with
  | nil =>
    cases h
    exact Converges.step (k := 0) (fun _ _ => rfl)
  | cons s ss it =>
    rw [TypedLoops.runBlock_cons] at h
    obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
    have hx := Bool.and_eq_true _ _ |>.mp hs
    exact chain (join := cons) Converges.join (ih hx.1 hp) ho (fun _ => it hx.2)

theorem source_converges {n : Nat} {ρ : Store} {s : C.stmt} {o : Flow}
    (hs : source s) (h : TypedLoops.run n ρ s = some o) :
    Converges (read ρ) (lower s) (project o) := by
  induction n generalizing ρ s o with
  | zero => contradiction
  | succ n ih =>
    rcases s with ⟨d, l⟩
    cases d <;> try contradiction
    case Sskip =>
      simp [TypedLoops.run, evalStmt] at h
      subst o
      exact Converges.step (k := 0) (fun _ _ => rfl)
    case Sbreak | Scontinue =>
      cases h
      exact Converges.step (k := 0) (fun _ _ => rfl)
    case Sdecl d =>
      simp only [TypedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨τ, he, rfl⟩ := h
      apply Converges.step (k := 0)
      intro m _
      simp [lower, run, declare_source he, project, liftOutcome]
    case Sdo a =>
      simp only [TypedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
      obtain ⟨τ, he, rfl⟩ := h
      apply Converges.step (k := 0)
      intro m _
      simp [lower, run, effect_source he, project, liftOutcome]
    case Sreturn a =>
      cases a with
      | none => contradiction
      | some a =>
        simp only [TypedLoops.run, evalStmt, Functor.map, Option.map_map, Option.map_eq_some_iff] at h
        obtain ⟨v, he, rfl⟩ := h
        apply Converges.step (k := 0)
        intro m _
        simp [lower, run, he, project, liftOutcome]
    case Sblock ss => exact block (fun hs h => ih hs h) hs h
    case Sseq s t =>
      rw [TypedLoops.run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      have hx := Bool.and_eq_true _ _ |>.mp hs
      exact chain (join := Code.seq) Converges.seq (ih hx.1 hp) ho (fun _ => ih hx.2)
    case Sif a t f =>
      rw [TypedLoops.run] at h
      have hx := Bool.and_eq_true _ _ |>.mp hs
      cases he : test ρ a <;> simp [he] at h
      rename_i b
      cases b
      · obtain ⟨j, hj⟩ := ih hx.2 h
        apply Converges.step (k := j)
        intro m hm
        simp [lower, run, he, hj m hm]
      · obtain ⟨j, hj⟩ := ih hx.1 h
        apply Converges.step (k := j)
        intro m hm
        simp [lower, run, he, hj m hm]
    case Swhile a b =>
      rw [TypedLoops.run] at h
      cases he : test ρ a with
      | none => simp [he] at h
      | some val =>
        cases val with
        | false =>
          simp [he] at h
          subst o
          apply Converges.step (k := 0)
          intro m _
          simp [lower, run, he, project]
        | true =>
          simp only [he, bind, Option.bind_some, if_true] at h
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          let c := Code.wh (term a) (lower b)
          obtain ⟨j, hj⟩ := again (fun n σ => run n σ c) (ih (s := b) hs hp) ho
            (fun _ hk => ih (s := ⟨.Swhile a b, l⟩) hs hk)
          apply Converges.step (k := j)
          intro m hm
          rw [lower, run, term_test, he]
          exact hj m hm
    case Sdowhile b a =>
      rw [TypedLoops.run] at h
      obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
      let c := Code.post (lower b) (term a)
      let K := fun n σ => do
        if ← (term a).truth σ then run n σ c else some (.normal σ)
      have hk (τ : Store)
          (ht : (do if ← test τ a then TypedLoops.run n τ ⟨.Sdowhile b a, l⟩ else some (.normal τ)) = some o) :
          ∃ j, ∀ m ≥ j, K m (read τ) = some (project o) := by
        cases he : test τ a with
        | none => simp [he] at ht
        | some v =>
          cases v with
          | false =>
            simp [he] at ht
            subst o
            exact ⟨0, fun _ _ => by simp [K, he, project]⟩
          | true =>
            simp [he] at ht
            obtain ⟨j, hj⟩ := ih (s := ⟨.Sdowhile b a, l⟩) hs ht
            exact ⟨j, fun m hm => by simp [K, he, c]; exact hj m hm⟩
      obtain ⟨j, hj⟩ := again K (ih (s := b) hs hp) ho hk
      exact Converges.step (k := j) hj
    case Sfor i a j b =>
      simp only [source, Bool.and_eq_true] at hs
      rw [TypedLoops.run] at h
      obtain ⟨τ, hτ, h⟩ := Option.bind_eq_some_iff.mp h
      have hi := clause_source hs.1.1 hτ
      cases he : test τ a with
      | none => simp [he] at h
      | some v =>
        cases v with
        | false =>
          simp [he] at h
          subst o
          apply Converges.step (k := 0)
          intro m _
          simp [lower, run, hi, he, project]
        | true =>
          simp only [he, bind, Option.bind_some, if_true] at h
          obtain ⟨p, hp, ho⟩ := Option.bind_eq_some_iff.mp h
          let next : C.stmt := ⟨.Sfor ⟨.Sskip, l⟩ a j b, l⟩
          let K := fun m σ => do run m (← (clause j).exec σ) (lower next)
          have hk (μ : Store)
              (ht : (do TypedLoops.run n (← action μ j) next) = some o) :
              ∃ k, ∀ m ≥ k, K m (read μ) = some (project o) := by
            obtain ⟨ν, hν, hr⟩ := Option.bind_eq_some_iff.mp ht
            have hj := clause_source hs.1.2 hν
            have hn : source next := by simp [next, source, hs.1.2, hs.2]; rfl
            obtain ⟨k, hk⟩ := ih hn hr
            exact ⟨k, fun m hm => by simp [K, hj, hk m hm]⟩
          obtain ⟨k, hk⟩ := again K (ih hs.2 hp) ho hk
          apply Converges.step (k := k)
          intro m hm
          rw [lower, run, hi]
          simp only [bind, Option.bind_some, term_test, he, if_true]
          exact hk m hm

end LCC.Cparser.LoopProof
