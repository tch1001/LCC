import LCC.Cparser.Preprocess.Expression
import LCC.Cparser.Preprocess.MacroComplete

namespace LCC.Cparser.Preprocess.Expression

/-- Big-step evaluation of the precedence grammar given by `view`. Every
    operand needs a derivation, even in a logical short-circuit position. -/
inductive Evaluates : Tokens → Nat → Prop
  | scalar : view ts = some (.scalar s) → number s = some n → Evaluates ts n
  | group : view ts = some (.group body) → Evaluates body n → Evaluates ts n
  | negate : view ts = some (.negate body) → Evaluates body n →
      Evaluates ts (if n == 0 then 1 else 0)
  | binary : view ts = some (.binary op left right) →
      Evaluates left x → Evaluates right y → applyOp op x y = some n → Evaluates ts n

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

theorem Evaluates.unique (a : Evaluates ts n) (b : Evaluates ts m) : n = m := by
  induction a generalizing m <;> cases b <;> grind

end LCC.Cparser.Preprocess.Expression
