/-
  Stability of ScalarSemantics. More budget, a callee with more results
  and a store that knows more variables never change a result.

  All three follow from one simulation. It is stated for any relation of
  stores that respects reads, updates and the end of a lifetime, so it
  gives equal final stores as well as larger ones.
-/
import LCC.Cparser.ScalarSemantics

namespace LCC.Cparser.CSemantics.Scalars
open Calls (Funs functions)

/-- Whenever `x` has a result, `y` has a related one. -/
def Fits {α β} (r : α → β → Prop) (x : Option α) (y : Option β) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ r a b

namespace Fits
variable {α β γ δ : Type _} {r : α → β → Prop} {s : γ → δ → Prop}

theorem none {y : Option β} : Fits r Option.none y := fun _ h => by cases h

theorem some {a : α} {b : β} (h : r a b) : Fits r (Option.some a) (Option.some b) :=
  fun _ e => by cases e; exact ⟨b, rfl, h⟩

theorem bind {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Fits r x y) (k : ∀ a b, r a b → Fits s (f a) (g b)) : Fits s (x >>= f) (y >>= g) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨b, hb, hr⟩ := h a ha
  obtain ⟨d, hd, hs⟩ := k a b hr c hc
  exact ⟨d, Option.bind_eq_some_iff.mpr ⟨b, hb, hd⟩, hs⟩

/-- A step that is the same on both sides. -/
theorem step {x : Option α} {f : α → Option γ} {g : α → Option δ}
    (k : ∀ a, x = Option.some a → Fits s (f a) (g a)) : Fits s (x >>= f) (x >>= g) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨d, hd, hs⟩ := k a ha c hc
  exact ⟨d, Option.bind_eq_some_iff.mpr ⟨a, ha, hd⟩, hs⟩

/-- A step whose results are kept. -/
theorem keep {x y : Option α} {f : α → Option γ} {g : α → Option δ}
    (h : ∀ a, x = Option.some a → y = Option.some a) (k : ∀ a, Fits s (f a) (g a)) :
    Fits s (x >>= f) (y >>= g) :=
  bind (r := Eq) (fun a e => ⟨a, h a e, rfl⟩) fun a _ e => by subst e; exact k a

theorem map {x : Option α} {y : Option β} {f : α → γ} {g : β → δ}
    (h : Fits r x y) (k : ∀ a b, r a b → s (f a) (g b)) : Fits s (f <$> x) (g <$> y) := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨b, hb, hr⟩ := h a ha
  exact ⟨g b, Option.map_eq_some_iff.mpr ⟨b, hb, rfl⟩, k a b hr⟩

theorem mono {r' : α → β → Prop} {x : Option α} {y : Option β} (h : Fits r x y)
    (k : ∀ a b, r a b → r' a b) : Fits r' x y := by
  intro a ha
  obtain ⟨b, hb, hr⟩ := h a ha
  exact ⟨b, hb, k a b hr⟩

theorem refl {r : α → α → Prop} (hr : ∀ a, r a a) (x : Option α) : Fits r x x :=
  fun a h => ⟨a, h, hr a⟩

end Fits

/-! ## Relations -/

def Oracle.Le (φ ψ : Oracle) : Prop := ∀ i vs v, φ i vs = some v → ψ i vs = some v

theorem Oracle.Le.refl (φ : Oracle) : φ.Le φ := fun _ _ _ h => h

theorem Oracle.Le.trans {φ ψ χ : Oracle} (h : φ.Le ψ) (k : ψ.Le χ) : φ.Le χ :=
  fun i vs v e => k i vs v (h i vs v e)

/-- `σ` knows at least the variables that `ρ` knows. -/
def Store.Le (ρ σ : Store) : Prop := ∀ i v, ρ i = some v → σ i = some v

theorem Store.Le.refl (ρ : Store) : ρ.Le ρ := fun _ _ h => h

/-- A relation that every operation on stores respects. -/
structure Respects (L : Store → Store → Prop) : Prop where
  read : ∀ {ρ σ}, L ρ σ → ∀ i v, ρ i = some v → σ i = some v
  set : ∀ {ρ σ}, L ρ σ → ∀ i v, L (ρ.set i v) (σ.set i v)
  clear : ∀ {ρ σ}, L ρ σ → ∀ is, L (ρ.clear is) (σ.clear is)

theorem respects_eq : Respects Eq where
  read h _ _ e := by subst h; exact e
  set h _ _ := by subst h; rfl
  clear h _ := by subst h; rfl

theorem respects_le : Respects Store.Le where
  read h := h
  set h i v j w e := by
    simp only [Store.set] at e ⊢
    split at e <;> rename_i hj
    · rw [if_pos hj]; exact e
    · rw [if_neg hj]; exact h j w e
  clear h is j w e := by
    simp only [Store.clear] at e ⊢
    split at e <;> rename_i hj
    · cases e
    · rw [if_neg hj]; exact h j w e

/-- Clearing one side only. -/
theorem Store.Le.drop {ρ σ : Store} (h : ρ.Le σ) (is : List Nat) : (ρ.clear is).Le σ := by
  intro j w e
  simp only [Store.clear] at e
  split at e
  · cases e
  · exact h j w e

/-- The same value and related stores. -/
def Pair {α} (L : Store → Store → Prop) (a b : α × Store) : Prop := a.1 = b.1 ∧ L a.2 b.2

/-- The same exit with related stores. -/
inductive Flow.Rel (L : Store → Store → Prop) : Flow → Flow → Prop
  | normal {ρ σ} : L ρ σ → Rel L (.normal ρ) (.normal σ)
  | broken {ρ σ} : L ρ σ → Rel L (.broken ρ) (.broken σ)
  | continued {ρ σ} : L ρ σ → Rel L (.continued ρ) (.continued σ)
  | returned (v) : Rel L (.returned v) (.returned v)
  | jumped (l) {ρ σ} : L ρ σ → Rel L (.jumped l ρ) (.jumped l σ)

theorem Flow.Rel.eq {o o' : Flow} (h : Flow.Rel Eq o o') : o = o' := by
  cases h <;> first | rfl | (rename_i h; cases h; rfl)

variable {φ ψ : Oracle} {L : Store → Store → Prop}

/-! ## Expressions -/

theorem fits_pure {α} {ρ σ : Store} (h : L ρ σ) (a : α) :
    Fits (Pair L) (pure (a, ρ)) (pure (a, σ)) := .some ⟨rfl, h⟩

theorem expressions_fit (hφ : φ.Le ψ) (hL : Respects L) :
    (∀ ρ e, ∀ σ, L ρ σ → Fits (Pair L) (evalExp φ ρ e) (evalExp ψ σ e)) ∧
    (∀ ρ as ts, ∀ σ, L ρ σ → Fits (Pair L) (evalArgs φ ρ as ts) (evalArgs ψ σ as ts)) := by
  apply evalExp.mutual_induct
    (motive_1 := fun ρ e => ∀ σ, L ρ σ → Fits (Pair L) (evalExp φ ρ e) (evalExp ψ σ e))
    (motive_2 := fun ρ as ts => ∀ σ, L ρ σ → Fits (Pair L) (evalArgs φ ρ as ts) (evalArgs ψ σ as ts))
  case case1 => intro ρ n k _ _ σ h; simp only [evalExp]; exact .some ⟨rfl, h⟩
  case case2 =>
    intro ρ id _ σ h
    simp only [evalExp]
    exact .keep (hL.read h id.stamp) fun _ => fits_pure h _
  case case3 =>
    intro ρ op e _ u hu ih σ h
    simp only [evalExp, hu]
    refine (ih σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .step fun _ _ => fits_pure h' _
  case case4 => intro ρ op e _ hu ih σ h; simp only [evalExp, hu]; exact ih σ h
  case case5 =>
    intro ρ op e _ d first hu σ h
    simp only [evalExp, hu]
    refine .step fun i _ => .keep (hL.read h i) fun old => ?_
    exact .step fun _ _ => fits_pure (hL.set h _ _) _
  case case6 => intro ρ op e _ hu σ h; simp only [evalExp, hu]; exact .none
  case case7 =>
    intro ρ op a b tyop _ o hb iha ihb σ h
    simp only [evalExp, hb]
    refine .step fun _ _ => (iha σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine (ihb ρ' σ' h').bind ?_
    rintro ⟨w, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
    exact .step fun _ _ => fits_pure h'' _
  case case8 =>
    intro ρ op a b tyop _ hb iha ihb σ h
    simp only [evalExp, hb]
    refine (iha σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact ihb ρ' σ' h'
  case case9 =>
    intro ρ op a b tyop _ hb iha ihb σ h
    simp only [evalExp, hb]
    refine (iha σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .step fun c _ => ?_
    cases c
    · exact fits_pure h' _
    · refine (ihb ρ' σ' h').bind ?_
      rintro ⟨w, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
      exact .step fun _ _ => fits_pure h'' _
  case case10 =>
    intro ρ op a b tyop _ hb iha ihb σ h
    simp only [evalExp, hb]
    refine (iha σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .step fun c _ => ?_
    cases c
    · refine (ihb ρ' σ' h').bind ?_
      rintro ⟨w, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
      exact .step fun _ _ => fits_pure h'' _
    · exact fits_pure h' _
  case case11 =>
    intro ρ op a b tyop _ hb ihb σ h
    simp only [evalExp, hb]
    refine .step fun i _ => .step fun _ _ => (ihb σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .step fun _ _ => fits_pure (hL.set h' _ _) _
  case case12 =>
    intro ρ op a b tyop _ o hb ihb σ h
    simp only [evalExp, hb]
    refine .step fun i _ => .step fun _ _ => (ihb σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .keep (hL.read h' i) fun old => ?_
    exact .step fun _ _ => .step fun _ _ => fits_pure (hL.set h' _ _) _
  case case13 => intro ρ op a b tyop _ hb σ h; simp only [evalExp, hb]; exact .none
  case case14 =>
    intro ρ c t f ty ihc iht ihf σ h
    simp only [evalExp]
    refine (ihc σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .step fun c _ => ?_
    cases c
    · refine (ihf ρ' σ' h').bind ?_
      rintro ⟨w, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
      exact .step fun _ _ => fits_pure h'' _
    · refine (iht ρ' σ' h').bind ?_
      rintro ⟨w, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
      exact .step fun _ _ => fits_pure h'' _
  case case15 =>
    intro ρ ty e _ ih σ h
    simp only [evalExp]
    refine (ih σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .step fun _ _ => fits_pure h' _
  case case16 =>
    intro ρ id _ ps args _ ih σ h
    simp only [evalExp]
    refine .step fun _ _ => (ih σ h).bind ?_
    rintro ⟨vs, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .keep (hφ id.stamp vs) fun _ => fits_pure h' _
  case case17 =>
    intro e ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ σ h
    rw [evalExp.eq_8 φ ρ e h₁ h₂ h₃ h₄ h₅ h₆ h₇]
    exact .none
  case case18 => intro ρ σ h; simp only [evalArgs]; exact .some ⟨rfl, h⟩
  case case19 =>
    intro ρ a as t ts iha ihas σ h
    simp only [evalArgs]
    refine (iha σ h).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .step fun w _ => (ihas ρ' σ' h').bind ?_
    rintro ⟨ws, ρ''⟩ ⟨_, σ''⟩ ⟨rfl, h''⟩
    exact fits_pure h'' _
  case case20 =>
    intro as ρ ts h₁ h₂ σ h
    rw [evalArgs.eq_3 φ ρ as ts h₁ h₂]
    exact .none

theorem evalExp_fits (hφ : φ.Le ψ) (hL : Respects L) {ρ σ : Store} (h : L ρ σ) (e : C.exp) :
    Fits (Pair L) (evalExp φ ρ e) (evalExp ψ σ e) := (expressions_fit hφ hL).1 ρ e σ h

theorem test_fits (hφ : φ.Le ψ) (hL : Respects L) {ρ σ : Store} (h : L ρ σ) (a : C.exp) :
    Fits (Pair L) (test φ a ρ) (test ψ a σ) := by
  refine (evalExp_fits hφ hL h a).bind ?_
  rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
  exact .step fun _ _ => fits_pure h' _

theorem snd_fits {x y : Option (Val × Store)} (h : Fits (Pair L) x y) :
    Fits L (Prod.snd <$> x) (Prod.snd <$> y) := h.map fun _ _ h => h.2

theorem declare_fits (hφ : φ.Le ψ) (hL : Respects L) {ρ σ : Store} (h : L ρ σ) (d : C.decl) :
    Fits L (declare φ ρ d) (declare ψ σ d) := by
  unfold declare
  split
  · exact .some (hL.clear h _)
  · exact snd_fits (evalExp_fits hφ hL h _)
  · exact .none

theorem action_fits (hφ : φ.Le ψ) (hL : Respects L) {ρ σ : Store} (h : L ρ σ) (s : C.stmt) :
    Fits L (action φ ρ s) (action ψ σ s) := by
  unfold action
  split
  · exact .some h
  · exact snd_fits (evalExp_fits hφ hL h _)
  · exact .none

/-! ## Statements -/

theorem andThen_fits {o o' : Flow} (h : Flow.Rel L o o') {f g : Store → Option Flow}
    (k : ∀ ρ σ, L ρ σ → Fits (Flow.Rel L) (f ρ) (g σ)) :
    Fits (Flow.Rel L) (andThen o f) (andThen o' g) := by
  cases h with
  | normal h => exact k _ _ h
  | broken h => exact .some (.broken h)
  | continued h => exact .some (.continued h)
  | returned v => exact .some (.returned v)
  | jumped l h => exact .some (.jumped l h)

theorem again_fits {o o' : Flow} (h : Flow.Rel L o o') {f g : Store → Option Flow}
    (k : ∀ ρ σ, L ρ σ → Fits (Flow.Rel L) (f ρ) (g σ)) :
    Fits (Flow.Rel L) (again o f) (again o' g) := by
  cases h with
  | normal h => exact k _ _ h
  | broken h => exact .some (.normal h)
  | continued h => exact k _ _ h
  | returned v => exact .some (.returned v)
  | jumped l h => exact .some (.jumped l h)

theorem switched_rel {o o' : Flow} (h : Flow.Rel L o o') :
    Flow.Rel L (switched o) (switched o') := by
  cases h <;> constructor <;> assumption

theorem leave_rel (hL : Respects L) {o o' : Flow} (h : Flow.Rel L o o') (ss : List C.stmt) :
    Flow.Rel L (leave ss o) (leave ss o') := by
  cases h with
  | normal h => exact .normal (hL.clear h _)
  | broken h => exact .broken (hL.clear h _)
  | continued h => exact .continued (hL.clear h _)
  | returned v => exact .returned v
  | jumped l h =>
    refine .jumped l ?_
    split
    · exact h
    · exact hL.clear h _

theorem loop_fits {head head' : Store → Option (Bool × Store)} {body body' : Store → Option Flow}
    {next next' : Store → Option Store}
    (h₁ : ∀ ρ σ, L ρ σ → Fits (Pair L) (head ρ) (head' σ))
    (h₂ : ∀ ρ σ, L ρ σ → Fits (Flow.Rel L) (body ρ) (body' σ))
    (h₃ : ∀ ρ σ, L ρ σ → Fits L (next ρ) (next' σ)) {n m : Nat} (hm : n ≤ m) :
    ∀ ρ σ, L ρ σ → Fits (Flow.Rel L) (loop head body next n ρ) (loop head' body' next' m σ) := by
  induction n generalizing m with
  | zero => intro ρ σ _; exact .none
  | succ n ih =>
    intro ρ σ h
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine (h₁ ρ σ h).bind ?_
    rintro ⟨b, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    cases b
    · exact .some (.normal h')
    · refine (h₂ ρ' σ' h').bind fun o o' ho => again_fits ho fun τ τ' ht => ?_
      exact (h₃ τ τ' ht).bind fun υ υ' hu => ih (by omega) υ υ' hu

theorem statements_fit (hφ : φ.Le ψ) (hL : Respects L) {R : C.typ} {n m : Nat} (hm : n ≤ m) :
    (∀ ρ s, ∀ σ, L ρ σ → Fits (Flow.Rel L) (run φ R n ρ s) (run ψ R m σ s)) ∧
    (∀ ρ ss, ∀ σ, L ρ σ → Fits (Flow.Rel L) (runList φ R n ρ ss) (runList ψ R m σ ss)) ∧
    (∀ t ρ s, ∀ σ, L ρ σ → Fits (Flow.Rel L) (resume φ R n t ρ s) (resume ψ R m t σ s)) ∧
    (∀ t ρ ss, ∀ σ, L ρ σ →
      Fits (Flow.Rel L) (resumeList φ R n t ρ ss) (resumeList ψ R m t σ ss)) := by
  have some_fits : ∀ ρ σ, L ρ σ → Fits L (some ρ) (some σ) := fun _ _ h => .some h
  apply run.mutual_induct
    (motive_1 := fun ρ s => ∀ σ, L ρ σ → Fits (Flow.Rel L) (run φ R n ρ s) (run ψ R m σ s))
    (motive_2 := fun ρ ss =>
      ∀ σ, L ρ σ → Fits (Flow.Rel L) (runList φ R n ρ ss) (runList ψ R m σ ss))
    (motive_3 := fun t ρ s =>
      ∀ σ, L ρ σ → Fits (Flow.Rel L) (resume φ R n t ρ s) (resume ψ R m t σ s))
    (motive_4 := fun t ρ ss =>
      ∀ σ, L ρ σ → Fits (Flow.Rel L) (resumeList φ R n t ρ ss) (resumeList ψ R m t σ ss))
  case case1 => intro ρ _ σ h; simp only [run]; exact .some (.normal h)
  case case2 =>
    intro ρ e _ σ h
    simp only [run]
    refine (evalExp_fits hφ hL h e).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .some (.normal h')
  case case3 =>
    intro ρ d _ σ h
    simp only [run]
    exact (declare_fits hφ hL h d).map fun _ _ h => .normal h
  case case4 =>
    intro ρ e _ σ h
    simp only [run]
    refine (evalExp_fits hφ hL h e).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    exact .step fun w _ => .some (.returned w)
  case case5 => intro ρ _ σ h; simp only [run]; exact .some (.broken h)
  case case6 => intro ρ _ σ h; simp only [run]; exact .some (.continued h)
  case case7 => intro ρ l _ σ h; simp only [run]; exact .some (.jumped l h)
  case case8 => intro ρ l s _ ih σ h; simp only [run]; exact ih σ h
  case case9 =>
    intro ρ s t _ ihs iht σ h
    simp only [run]
    exact (ihs σ h).bind fun _ _ ho => andThen_fits ho iht
  case case10 =>
    intro ρ a s t _ ihs iht σ h
    simp only [run]
    refine (test_fits hφ hL h a).bind ?_
    rintro ⟨b, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    cases b
    · exact iht ρ' σ' h'
    · exact ihs ρ' σ' h'
  case case11 =>
    intro ρ a b _ ih σ h
    simp only [run]
    exact loop_fits (fun _ _ h => test_fits hφ hL h a) ih some_fits hm ρ σ h
  case case12 =>
    intro ρ b a _ ih₁ ih σ h
    simp only [run]
    exact (ih₁ σ h).bind fun _ _ ho => again_fits ho
      (loop_fits (fun _ _ h => test_fits hφ hL h a) ih some_fits hm)
  case case13 =>
    intro ρ i a j b _ ih σ h
    simp only [run]
    exact (action_fits hφ hL h i).bind
      (loop_fits (fun _ _ h => test_fits hφ hL h a) ih (fun _ _ h => action_fits hφ hL h j) hm)
  case case14 =>
    intro ρ e b _ ih σ h
    simp only [run]
    refine (evalExp_fits hφ hL h e).bind ?_
    rintro ⟨v, ρ'⟩ ⟨_, σ'⟩ ⟨rfl, h'⟩
    refine .step fun wz _ => ?_
    rcases wz with ⟨wide, z⟩
    dsimp only
    cases select wide z b with
    | none => exact .some (.normal h')
    | some t => exact (ih ρ' t σ' h').map fun _ _ => switched_rel
  case case15 =>
    intro ρ ss _ ih σ h
    simp only [run]
    exact (ih _ (hL.clear h _)).map fun _ _ ho => leave_rel hL ho ss
  case case16 =>
    intro s ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ σ _
    rw [run.eq_16 φ R n ρ s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅]
    exact .none
  case case17 => intro t ρ l s _ ht ih σ h; simp only [resume, ht, if_true]; exact ih σ h
  case case18 =>
    intro t ρ l s _ ht ih σ h
    simp only [resume, ht]
    exact ih σ h
  case case19 =>
    intro t ρ a b _ ht iha ihb σ h
    simp only [resume, ht, if_true]
    exact (iha σ h).bind fun _ _ ho => andThen_fits ho ihb
  case case20 =>
    intro t ρ a b _ ht ihb σ h
    simp only [resume, ht]
    exact ihb σ h
  case case21 =>
    intro t ρ _ a b _ ht iha σ h
    simp only [resume, ht, if_true]
    exact iha σ h
  case case22 =>
    intro t ρ _ a b _ ht ihb σ h
    simp only [resume, ht]
    exact ihb σ h
  case case23 =>
    intro t ρ a b _ ih₁ ih σ h
    simp only [resume]
    exact (ih₁ σ h).bind fun _ _ ho => again_fits ho
      (loop_fits (fun _ _ h => test_fits hφ hL h a) ih some_fits hm)
  case case24 =>
    intro t ρ b a _ ih₁ ih σ h
    simp only [resume]
    exact (ih₁ σ h).bind fun _ _ ho => again_fits ho
      (loop_fits (fun _ _ h => test_fits hφ hL h a) ih some_fits hm)
  case case25 =>
    intro t ρ _ a j b _ ih₁ ih σ h
    simp only [resume]
    exact (ih₁ σ h).bind fun _ _ ho => again_fits ho fun ρ σ h =>
      (action_fits hφ hL h j).bind
        (loop_fits (fun _ _ h => test_fits hφ hL h a) ih (fun _ _ h => action_fits hφ hL h j) hm)
  case case26 =>
    intro t ρ _ b _ ht ih σ h
    simp only [resume, ht, if_true]
    exact (ih σ h).map fun _ _ => switched_rel
  case case27 =>
    intro t ρ _ b _ ht σ h
    simp only [resume, ht]
    exact .none
  case case28 =>
    intro t ρ ss _ ih σ h
    simp only [resume]
    exact (ih σ h).map fun _ _ ho => leave_rel hL ho ss
  case case29 =>
    intro s t ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ σ _
    rw [resume.eq_9 φ R n t ρ s h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈]
    exact .none
  case case30 => intro ρ σ h; simp only [runList]; exact .some (.normal h)
  case case31 =>
    intro ρ s ss ih ihs σ h
    simp only [runList]
    exact (ih σ h).bind fun _ _ ho => andThen_fits ho ihs
  case case32 => intro t ρ σ h; simp only [resumeList]; exact .none
  case case33 =>
    intro t ρ s ss ht ih ihs σ h
    simp only [resumeList, ht, if_true]
    exact (ih σ h).bind fun _ _ ho => andThen_fits ho ihs
  case case34 =>
    intro t ρ s ss ht ihs σ h
    simp only [resumeList, ht]
    exact ihs σ h

/-! ## Functions -/

theorem finish_fits (enter enter' : String → Store → Option Flow)
    (h : ∀ l ρ σ, L ρ σ → Fits (Flow.Rel L) (enter l ρ) (enter' l σ)) {n m : Nat} (hm : n ≤ m)
    {o o' : Flow} (ho : Flow.Rel L o o') {v : Val} (hv : finish enter n o = some v) :
    finish enter' m o' = some v := by
  induction n generalizing m o o' with
  | zero => cases ho <;> cases hv; unfold finish; rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    cases ho <;> try cases hv
    · unfold finish; rfl
    · rename_i l ρ σ hs
      rw [finish] at hv ⊢
      obtain ⟨o, hr, hv⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨o', hr', ho⟩ := h l ρ σ hs o hr
      exact Option.bind_eq_some_iff.mpr ⟨o', hr', ih (by omega) ho hv⟩

theorem runFun_mono (hφ : φ.Le ψ) {n m : Nat} (hm : n ≤ m) {f : C.fundef} {vs : List Val}
    {v : Val} (h : runFun φ n f vs = some v) : runFun ψ m f vs = some v := by
  obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ρ, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  have hs := statements_fit (R := f.fd_ret) hφ respects_eq hm
  obtain ⟨o', h₄, ho⟩ := hs.1 ρ f.fd_body ρ rfl o h₃
  exact Option.bind_eq_some_iff.mpr ⟨_, h₁, Option.bind_eq_some_iff.mpr ⟨ρ, h₂,
    Option.bind_eq_some_iff.mpr ⟨o', h₄,
      finish_fits _ _ (fun l ρ σ e => hs.2.2.1 (.label l) ρ f.fd_body σ e) hm ho h⟩⟩⟩

theorem call_succ (E : Funs) (n i : Nat) (vs : List Val) :
    call E (n+1) i vs = (E.lookup i).bind fun f => runFun (call E n) n f vs := rfl

theorem call_mono (E : Funs) {n m : Nat} (hm : n ≤ m) : (call E n).Le (call E m) := by
  induction n generalizing m with
  | zero => intro _ _ _ h; cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    intro i vs v h
    rw [call_succ] at h ⊢
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨f, hf, runFun_mono (ih (by omega)) (by omega) h⟩

theorem runProgram_iff {n : Nat} {p : C.program} {v : Int32} :
    runProgram n p = some v ↔
      ∃ f, findMain p = some [f] ∧ runFun (call (functions p) n) n f [] = some (.Vint v) := by
  unfold runProgram
  constructor
  · intro h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i f
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    cases h
    exact ⟨f, hf, hw⟩
  · rintro ⟨f, hf, h⟩
    rw [hf]
    exact Option.bind_eq_some_iff.mpr ⟨[f], rfl, Option.bind_eq_some_iff.mpr ⟨_, h, rfl⟩⟩

theorem runProgram_mono {n m : Nat} (hm : n ≤ m) {p : C.program} {v : Int32}
    (h : runProgram n p = some v) : runProgram m p = some v := by
  obtain ⟨f, hf, h⟩ := runProgram_iff.mp h
  exact runProgram_iff.mpr ⟨f, hf, runFun_mono (call_mono _ hm) hm h⟩

/-- A program has at most one result. -/
theorem Returns.unique {p : C.program} {v w : Int32} (h : Returns p v) (k : Returns p w) :
    v = w := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact Option.some.inj ((runProgram_mono (Nat.le_max_left n m) h).symm.trans
    (runProgram_mono (Nat.le_max_right n m) k))

theorem returns_iff {p : C.program} {v : Int32} :
    Returns p v ↔ ∃ n, ∀ m ≥ n, runProgram m p = some v :=
  ⟨fun ⟨n, h⟩ => ⟨n, fun _ hm => runProgram_mono hm h⟩, fun ⟨n, h⟩ => ⟨n, h n (Nat.le_refl n)⟩⟩

/-! ## Exact forms -/

theorem run_mono (hφ : φ.Le ψ) {R : C.typ} {n m : Nat} (hm : n ≤ m) {ρ : Store} {s : C.stmt}
    {o : Flow} (h : run φ R n ρ s = some o) : run ψ R m ρ s = some o := by
  obtain ⟨o', h', ho⟩ := (statements_fit hφ respects_eq hm).1 ρ s ρ rfl o h
  rw [ho.eq]; exact h'

theorem resume_mono (hφ : φ.Le ψ) {R : C.typ} {n m : Nat} (hm : n ≤ m) {t : Target} {ρ : Store}
    {s : C.stmt} {o : Flow} (h : resume φ R n t ρ s = some o) : resume ψ R m t ρ s = some o := by
  obtain ⟨o', h', ho⟩ := (statements_fit hφ respects_eq hm).2.2.1 t ρ s ρ rfl o h
  rw [ho.eq]; exact h'

theorem evalExp_mono (hφ : φ.Le ψ) {ρ σ : Store} {e : C.exp} {v : Val}
    (h : evalExp φ ρ e = some (v, σ)) : evalExp ψ ρ e = some (v, σ) := by
  obtain ⟨⟨_, _⟩, h', rfl, rfl⟩ := evalExp_fits hφ respects_eq rfl e _ h
  exact h'

end LCC.Cparser.CSemantics.Scalars
