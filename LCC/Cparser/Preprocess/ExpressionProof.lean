import LCC.Cparser.Preprocess.Expression
import LCC.Cparser.Preprocess.MacroComplete

namespace LCC.Cparser.Preprocess.Expression

/-- Big-step evaluation of the precedence grammar given by `view`. Every
    operand needs a derivation, even one that C does not evaluate. -/
inductive Evaluates : Tokens → Value → Prop
  | scalar : view ts = some (.scalar s) → number s = some n → Evaluates ts n
  | group : view ts = some (.group body) → Evaluates body n → Evaluates ts n
  | unary : view ts = some (.unary op body) → Evaluates body x → applyUnary op x = some n → Evaluates ts n
  | binary : view ts = some (.binary op left right) →
      Evaluates left x → Evaluates right y → applyOp op x y = some n → Evaluates ts n
  | choice : view ts = some (.choice test yes no) →
      Evaluates test b → Evaluates yes x → Evaluates no y → choose b x y = some n → Evaluates ts n

theorem eval_sound (h : eval fuel ts = some n) : Evaluates ts n := by
  induction fuel generalizing ts n with
  | zero => contradiction
  | succ fuel ih =>
    rw [eval] at h
    obtain ⟨parsed, grammar, result⟩ := Option.bind_eq_some_iff.mp h
    cases parsed with
    | scalar => exact .scalar grammar result
    | group => exact .group grammar (ih result)
    | unary =>
      obtain ⟨_, operand, op⟩ := Option.bind_eq_some_iff.mp result
      exact .unary grammar (ih operand) op
    | binary =>
      obtain ⟨_, left, after⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, right, op⟩ := Option.bind_eq_some_iff.mp after
      exact .binary grammar (ih left) (ih right) op
    | choice =>
      obtain ⟨_, test, after⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨_, yes, after⟩ := Option.bind_eq_some_iff.mp after
      obtain ⟨_, no, op⟩ := Option.bind_eq_some_iff.mp after
      exact .choice grammar (ih test) (ih yes) (ih no) op

theorem Evaluates.complete (h : Evaluates ts n) :
    Sufficient (fun fuel => eval fuel ts = some n) := by
  induction h with
  | scalar grammar valid =>
    refine ⟨1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · simp [eval, grammar, valid]
  | group grammar _ ih =>
    obtain ⟨m, ok⟩ := ih
    refine ⟨m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have operand := ok fuel (by omega)
      simp [eval, grammar, operand]
  | unary grammar _ valid ih =>
    obtain ⟨m, ok⟩ := ih
    refine ⟨m + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have operand := ok fuel (by omega)
      simp [eval, grammar, operand, valid]
  | binary grammar _ _ valid left right =>
    obtain ⟨m, leftOK⟩ := left
    obtain ⟨k, rightOK⟩ := right
    refine ⟨max m k + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have x := leftOK fuel (by omega)
      have y := rightOK fuel (by omega)
      simp [eval, grammar, x, y, valid]
  | choice grammar _ _ _ valid test yes no =>
    obtain ⟨m, testOK⟩ := test
    obtain ⟨k, yesOK⟩ := yes
    obtain ⟨l, noOK⟩ := no
    refine ⟨max m (max k l) + 1, ?_⟩
    rintro (_ | fuel) bound
    · omega
    · have b := testOK fuel (by omega)
      have x := yesOK fuel (by omega)
      have y := noOK fuel (by omega)
      simp [eval, grammar, b, x, y, valid]

theorem Evaluates.unique (a : Evaluates ts n) (b : Evaluates ts m) : n = m := by
  induction a generalizing m <;> cases b <;> grind

theorem Value.exact_range (h : Value.exact u n = some v) : v.InRange := by
  unfold Value.exact at h
  split at h
  · cases h; assumption
  · contradiction

theorem Value.make_range (h : Value.make u n = some v) : v.InRange :=
  Value.exact_range h

theorem Value.truth_range : (Value.truth b).InRange := by
  cases b <;> decide

theorem constant_range (h : constant unsigned decimal n = some v) : v.InRange := by
  unfold constant at h
  split at h
  · exact Value.exact_range h
  · split at h
    · cases h
    · exact Value.exact_range h

theorem number_range (h : number s = some v) : v.InRange := by
  unfold number at h
  split at h
  · cases h; decide
  · obtain ⟨⟨decimal, n⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact constant_range h

theorem applyOp_range (h : applyOp op x y = some v) : v.InRange := by
  unfold applyOp at h
  dsimp only at h
  split at h
  all_goals first
    | contradiction
    | exact Value.make_range h
    | (cases h; exact Value.truth_range)
    | skip
  all_goals first
    | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
       exact Value.make_range h)
    | (split at h
       · first
         | exact Value.make_range h
         | (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; exact Value.make_range h)
       · contradiction)

theorem applyUnary_range (h : applyUnary op x = some v) : v.InRange := by
  unfold applyUnary at h
  split at h
  all_goals first
    | contradiction
    | exact Value.make_range h
    | (cases h; exact Value.truth_range)

/-- Every value in every accepted derivation is one of its type. -/
theorem Evaluates.range (h : Evaluates ts v) : v.InRange := by
  induction h with
  | scalar _ valid => exact number_range valid
  | group _ _ ih => exact ih
  | unary _ _ valid => exact applyUnary_range valid
  | binary _ _ _ valid => exact applyOp_range valid
  | choice _ _ _ _ valid => exact Value.make_range valid

theorem eval_range (h : eval fuel ts = some v) : v.InRange :=
  (eval_sound h).range

end LCC.Cparser.Preprocess.Expression
