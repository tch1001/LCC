/-
  LCC — Lean C Compiler
  Port of MenhirLib `Validator_classes.v` — the `IsValidator` typeclass
  relating a specification (`Prop`) to an executable boolean validator.

  Conventions:
  - Coq uses `IsValidator` together with `Hint Extern` scripts and
    `Derive` to *synthesize* the boolean validators of
    `Validator_safe.v` / `Validator_complete.v` by typeclass search.
    Lean has no counterpart of those `Hint Extern` synthesis scripts
    (they unify evars against lambdas / synthesize `match`es), so in
    this port the validators are written out explicitly in
    `Validator_safe.lean` / `Validator_complete.lean`, and the instances
    below are used as ordinary lemmas in the hand-written soundness
    proofs.  The three `Hint Extern` declarations of the Coq file
    therefore have no Lean counterpart.
-/
import LCC.MenhirLib.Alphabet

namespace LCC.MenhirLib

/-- `Validator_classes.IsValidator`: `b` is a sound boolean validator
    for the proposition `P`. -/
class IsValidator (P : Prop) (b : Bool) : Prop where
  is_validator : b = true → P

export IsValidator (is_validator)

/-- `Validator_classes.is_validator_true`. -/
instance is_validator_true : IsValidator True true where
  is_validator _ := trivial

/-- `Validator_classes.is_validator_false`. -/
instance is_validator_false : IsValidator False false where
  is_validator h := Bool.noConfusion h

/-- `Validator_classes.is_validator_eq_true`. -/
instance is_validator_eq_true (b : Bool) : IsValidator (b = true) b where
  is_validator h := h

/-- `Validator_classes.is_validator_and`. -/
instance is_validator_and (P1 : Prop) (b1 : Bool) (P2 : Prop) (b2 : Bool)
    [IsValidator P1 b1] [IsValidator P2 b2] :
    IsValidator (P1 ∧ P2) (if b1 then b2 else false) where
  is_validator h := by
    cases hb1 : b1
    · rw [hb1] at h; exact Bool.noConfusion h
    · rw [hb1] at h
      exact ⟨is_validator hb1, is_validator (show b2 = true from h)⟩

/-- `Validator_classes.is_validator_comparable_leibniz_eq`. -/
instance is_validator_comparable_leibniz_eq (A : Type) [Comparable A]
    [ComparableLeibnizEq A] (x y : A) :
    IsValidator (x = y) (compare_eqb x y) where
  is_validator h := compare_eqb_iff.mp h

/-- `Validator_classes.is_validator_comparable_eq_impl`. -/
instance is_validator_comparable_eq_impl (A : Type) [Comparable A] (x y : A)
    (P : Prop) (b : Bool) [IsValidator P b] :
    IsValidator (x = y → P) (if compare_eqb x y then b else true) where
  is_validator h hxy := by
    subst hxy
    rw [compare_eqb_refl] at h
    exact is_validator (show b = true from h)

/-- `Validator_classes.is_validator_forall_finite`.  As in Coq, this is
    a lemma rather than an instance (Coq needs a `Hint Extern` to
    instantiate `b` with a lambda; we apply it manually). -/
theorem is_validator_forall_finite (A : Type) (P : A → Prop) (b : A → Bool)
    [Finite A] (H : ∀ x : A, IsValidator (P x) (b x)) :
    IsValidator (∀ x : A, P x) ((all_list (A := A)).all b) where
  is_validator h x :=
    (H x).is_validator (List.all_eq_true.mp h x (all_list_forall x))

/-- Specialization of Coq's `forallb_forall` (one direction) to a
    `Finite`'s `all_list`; used pervasively by the hand-written
    validators of `Validator_safe.lean` / `Validator_complete.lean`. -/
theorem all_list_all_correct {β : Type} [Finite β] {p : β → Bool}
    (h : (all_list (A := β)).all p = true) (x : β) : p x = true :=
  List.all_eq_true.mp h x (all_list_forall x)

end LCC.MenhirLib
