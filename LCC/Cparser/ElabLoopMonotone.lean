/-
  A finite Cabs run gives a unique observation at all sufficiently
  large budgets. This result does not depend on validation or Elab.
-/
import LCC.Cparser.ElabLoopSemantics

namespace LCC.Cparser.ElabProof.Loops

private def ExtendsResult {α : Type} (a b : Option α) : Prop :=
  ∀ v, a = some v → b = some v

private theorem refl {α : Type} (a : Option α) : ExtendsResult a a := fun _ h => h

private theorem ExtendsResult.bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : ExtendsResult a b) (next : ∀ x, ExtendsResult (f x) (g x)) :
    ExtendsResult (a >>= f) (b >>= g) := by
  intro v run
  obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp run
  exact Option.bind_eq_some_iff.mpr ⟨x, h _ hx, next x _ hv⟩

private theorem ExtendsResult.repeat {a b : Option Flow} {f g : SourceStore → Option Flow}
    (h : ExtendsResult a b) (next : ∀ ρ, ExtendsResult (f ρ) (g ρ)) :
    ExtendsResult (a >>= fun x => repeatFrom x f) (b >>= fun x => repeatFrom x g) :=
  h.bind (by intro x; cases x <;> first | exact next _ | exact refl _)

private theorem ExtendsResult.close {a b : Option Flow} (ρ : SourceStore)
    (h : ExtendsResult a b) : ExtendsResult (Loops.close ρ a) (Loops.close ρ b) := by
  intro v run
  cases a with
  | none => contradiction
  | some x =>
      rw [h _ rfl]
      exact run

private theorem block_extends {n m}
    (step : ∀ ρ s, ExtendsResult (run n ρ s) (run m ρ s))
    (ρ : SourceStore) (ss : List statement) :
    ExtendsResult (runBlock n ρ ss) (runBlock m ρ ss) := by
  induction ss generalizing ρ with
  | nil => exact refl (some (Flow.normal ρ))
  | cons s ss ih =>
      rw [runBlock_cons, runBlock_cons]
      apply (step ρ s).bind
      intro x
      cases x <;> first | exact ih _ | exact refl _

private theorem for_extends {n m}
    (step : ∀ ρ s, ExtendsResult (run n ρ s) (run m ρ s))
    (ρ : SourceStore) (i c j : Option expression) (b : statement) (l : loc) :
    ExtendsResult (run (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l))
      (run (m+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l)) := by
  rw [run_for, run_for]
  apply (refl _).bind
  intro σ
  apply (refl _).bind
  rintro (_ | _)
  · exact refl _
  · apply (step σ b).repeat
    intro τ
    apply (refl _).bind
    exact fun _ => step _ _

private theorem run_extends {n m : Nat} (le : n ≤ m) (ρ : SourceStore) (s : statement) :
    ExtendsResult (run n ρ s) (run m ρ s) := by
  induction n generalizing m ρ s with
  | zero => intro _ h; contradiction
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          have step := ih (m := m) (by omega)
          cases s <;> try exact refl _
          case BLOCK ss l => exact .close ρ (block_extends step ρ (expandDecls ss))
          case If c a b l =>
            rw [run, run]
            apply (refl _).bind
            rintro (_ | _) <;> exact step _ _
          case WHILE c b l =>
            rw [run, run]
            apply (refl _).bind
            rintro (_ | _)
            · exact refl _
            · exact (step ρ b).repeat (fun _ => step _ _)
          case DOWHILE c b l =>
            rw [run, run]
            apply (step ρ b).repeat
            intro σ
            apply (refl _).bind
            rintro (_ | _)
            · exact refl _
            · exact step _ _
          case FOR i c j b l =>
            rcases i with _ | (a | d)
            · exact for_extends step ρ none c j b l
            · exact for_extends step ρ (some a) c j b l
            · exact .close ρ (block_extends step ρ (expandDecls (forBlock d c j b l)))

theorem run_mono {n m ρ s out} (h : run n ρ s = some out) (le : n ≤ m) :
    run m ρ s = some out :=
  run_extends le ρ s _ h

theorem runBlock_mono {n m ρ ss out} (h : runBlock n ρ ss = some out) (le : n ≤ m) :
    runBlock m ρ ss = some out :=
  block_extends (run_extends le) ρ ss _ h

theorem evalProgram_mono {n m src v} (h : evalProgram n src = some v) (le : n ≤ m) :
    evalProgram m src = some v := by
  obtain _ | _ | n := n
  · contradiction
  · contradiction
  obtain _ | _ | m := m
  · omega
  · omega
  rw [evalProgram] at h ⊢
  apply ExtendsResult.bind (refl (sourceBody src)) _ _ h
  intro ss
  apply (block_extends (run_extends (show n ≤ m by omega)) [] (expandDecls ss)).bind
  exact fun _ => refl _

theorem evalProgram_unique {n m src v w} (h : evalProgram n src = some v)
    (k : evalProgram m src = some w) : v = w := by
  rcases Nat.le_total n m with le | le
  · exact Option.some.inj ((evalProgram_mono h le).symm.trans k)
  · exact Option.some.inj (h.symm.trans (evalProgram_mono k le))

end LCC.Cparser.ElabProof.Loops
