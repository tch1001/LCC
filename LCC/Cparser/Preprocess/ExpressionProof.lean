import LCC.Cparser.Preprocess.Expression
import LCC.Cparser.Preprocess.MacroComplete

namespace LCC.Cparser.Preprocess.Expression

/-- Big-step evaluation of the precedence grammar given by `view`. Every
    operand needs a derivation, even one that C does not evaluate. -/
inductive Evaluates : Tokens → Nat → Prop
  | scalar : view ts = some (.scalar s) → number s = some n → Evaluates ts n
  | group : view ts = some (.group body) → Evaluates body n → Evaluates ts n
  | negate : view ts = some (.negate body) → Evaluates body n →
      Evaluates ts (if n == 0 then 1 else 0)
  | binary : view ts = some (.binary op left right) →
      Evaluates left x → Evaluates right y → applyOp op x y = some n → Evaluates ts n
  | choice : view ts = some (.choice test yes no) →
      Evaluates test b → Evaluates yes x → Evaluates no y → Evaluates ts (if b == 0 then y else x)

theorem eval_sound (h : eval fuel ts = some n) : Evaluates ts n := by
  induction fuel generalizing ts n with
  | zero => contradiction
  | succ fuel ih =>
    rw [eval] at h
    obtain ⟨parsed, grammar, result⟩ := Option.bind_eq_some_iff.mp h
    cases parsed with
    | scalar => exact .scalar grammar result
    | group => exact .group grammar (ih result)
    | negate =>
      obtain ⟨_, operand, eq⟩ := Option.bind_eq_some_iff.mp result
      cases Option.some.inj eq
      exact .negate grammar (ih operand)
    | binary =>
      obtain ⟨_, left, after⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, right, op⟩ := Option.bind_eq_some_iff.mp after
      exact .binary grammar (ih left) (ih right) op
    | choice =>
      obtain ⟨_, test, after⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, yes, after⟩ := Option.bind_eq_some_iff.mp after
      obtain ⟨_, no, eq⟩ := Option.bind_eq_some_iff.mp after
      cases Option.some.inj eq
      exact .choice grammar (ih test) (ih yes) (ih no)

theorem Evaluates.complete (h : Evaluates ts n) :
    Sufficient (fun fuel => eval fuel ts = some n) := by
  induction h with
  | scalar grammar valid =>
    refine ⟨1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [eval, grammar, valid]
  | group grammar _ ih | negate grammar _ ih =>
    obtain ⟨m, ok⟩ := ih
    refine ⟨m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have operand := ok fuel (by omega)
      simp [eval, grammar, operand]
  | binary grammar _ _ valid left right =>
    obtain ⟨m, leftOK⟩ := left
    obtain ⟨k, rightOK⟩ := right
    refine ⟨max m k + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have x := leftOK fuel (by omega)
      have y := rightOK fuel (by omega)
      simp [eval, grammar, x, y, valid]
  | choice grammar _ _ _ test yes no =>
    obtain ⟨m, testOK⟩ := test
    obtain ⟨k, yesOK⟩ := yes
    obtain ⟨l, noOK⟩ := no
    refine ⟨max m (max k l) + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have b := testOK fuel (by omega)
      have x := yesOK fuel (by omega)
      have y := noOK fuel (by omega)
      simp [eval, grammar, b, x, y]

theorem Evaluates.unique (a : Evaluates ts n) (b : Evaluates ts m) : n = m := by
  induction a generalizing m <;> cases b <;> grind

private theorem bounded_lt (h : bounded value = some n) : n < 2^63 := by
  unfold bounded at h
  split at h
  · cases h; assumption
  · contradiction

private theorem fold_range {chars : Chars} (f : Nat → Char → Option Nat)
    (step : ∀ value c result, f value c = some result → result < 2^63)
    (init : start < 2^63) (h : chars.foldlM f start = some n) : n < 2^63 := by
  induction chars generalizing start with
  | nil => cases Option.some.inj h; exact init
  | cons c cs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_, next, rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih (step _ _ _ next) rest

theorem digits_lt (h : digits base cs = some n) : n < 2^63 := by
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp h
  apply fold_range _ _ (show 0 < 2^63 by decide) result
  intro value c out computed
  obtain ⟨_, _, after⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨_, _, valid⟩ := Option.bind_eq_some_iff.mp after
  exact bounded_lt valid

theorem number_lt (h : number s = some n) : n < 2^63 := by
  unfold number at h
  split at h
  · cases h; decide
  · dsimp only at h
    split at h <;> exact digits_lt h

theorem applyOp_lt (h : applyOp op x y = some n) : n < 2^63 := by
  unfold applyOp at h
  split at h
  all_goals first
    | contradiction
    | exact bounded_lt h
    | (split at h <;> first | contradiction | exact bounded_lt h | (cases h; decide))

/-- Every value in every accepted expression derivation lies in the
    common nonnegative range of signed and unsigned 64-bit integers. -/
theorem Evaluates.lt (h : Evaluates ts n) : n < 2^63 := by
  induction h with
  | scalar _ valid => exact number_lt valid
  | group _ _ ih => exact ih
  | negate => split <;> decide
  | binary _ _ _ valid => exact applyOp_lt valid
  | choice _ _ _ _ _ hx hy => split <;> assumption

theorem eval_lt (h : eval fuel ts = some n) : n < 2^63 :=
  (eval_sound h).lt

end LCC.Cparser.Preprocess.Expression
