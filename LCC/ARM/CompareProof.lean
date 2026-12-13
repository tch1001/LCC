/- Condition flags for ARM signed, unsigned and pointer comparisons. -/
import LCC.ARM.OperationProof

namespace LCC.ARM.Asmgen

open Asm Asm.Preg

private theorem flip_lt (x y : Int32) :
    I32.lt y x = (!I32.lt x y && !I32.eq x y) := by
  apply Bool.eq_iff_iff.mpr
  simp [I32.lt, BitVec.slt_eq_decide, I32.eq, ← BitVec.toInt_inj]
  omega

private theorem flip_ltu (x y : Int32) :
    I32.ltu y x = (!I32.ltu x y && !I32.eq x y) := by
  apply Bool.eq_iff_iff.mpr
  simp [I32.ltu, BitVec.ult_eq_decide, I32.eq, ← BitVec.toNat_inj]
  omega

theorem signed_flags (rs : Regset) (vp : ValidPtr) (c : Comparison) (x y : Int32) :
    eval_testcond (cond_for_signed_cmp c) (compare_int rs (Vint x) (Vint y) vp) =
      some (I32.cmp c x y) := by
  cases c <;>
    simp only [cond_for_signed_cmp, eval_testcond, compare_int, set_flags, Val.negative, Val.sub,
      Val.sub_overflow, Val.cmpu, Val.cmpu_bool, I32.cmpu, I32.cmp, flip_lt x y] <;>
    cases I32.eq x y <;>
    simp only [Val.of_optbool, Vtrue, Vfalse, bind, Option.bind, I32.lt_sub_overflow] <;>
    cases I32.lt x y <;> rfl

theorem unsigned_flags (rs : Regset) (neg ov : Val) (c : Comparison) (x y : Int32) :
    eval_testcond (cond_for_unsigned_cmp c)
      (set_flags rs neg (Val.of_optbool (some (I32.eq x y)))
        (Val.of_optbool (some (!I32.ltu x y))) ov) = some (I32.cmpu c x y) := by
  cases c <;> simp only [I32.cmpu, flip_ltu x y] <;>
    cases I32.eq x y <;> cases I32.ltu x y <;> rfl

theorem compare_signed_correct (rs : Regset) (vp : ValidPtr) (c : Comparison)
    {x y x' y' : Val} {b : Bool} (hx : Lessdef x x') (hy : Lessdef y y')
    (h : Val.cmp_bool c x y = some b) :
    eval_testcond (cond_for_signed_cmp c) (compare_int rs x' y' vp) = some b := by
  cases x <;> cases y <;> try contradiction
  obtain hbad|rfl := hx <;> try contradiction
  obtain hbad|rfl := hy <;> try contradiction
  exact (signed_flags rs vp c _ _).trans h

private theorem different_flags (rs : Regset) (neg ov : Val)
    {c : Comparison} {b : Bool} (h : Val.cmp_different_blocks c = some b) :
    eval_testcond (cond_for_unsigned_cmp c) (set_flags rs neg Vfalse Vundef ov) = some b := by
  cases c <;> cases h <;> rfl

theorem compare_unsigned_correct (rs : Regset) (vp : ValidPtr) (c : Comparison)
    {x y x' y' : Val} {b : Bool} (hx : Lessdef x x') (hy : Lessdef y y')
    (h : Val.cmpu_bool vp c x y = some b) :
    eval_testcond (cond_for_unsigned_cmp c) (compare_int rs x' y' vp) = some b := by
  obtain rfl|rfl := hx
  · contradiction
  obtain rfl|rfl := hy
  · cases x <;> contradiction
  cases x <;> cases y <;> try contradiction
  case Vint.Vint a d => exact (unsigned_flags rs _ _ c a d).trans h
  all_goals simp only [Val.cmpu_bool] at h
  case Vint.Vptr | Vptr.Vint =>
    split at h <;> try contradiction
    next e =>
      simp only [compare_int, Val.cmpu, Val.cmpu_bool, if_pos e]
      exact different_flags rs _ _ h
  case Vptr.Vptr x a y d =>
    split at h
    next he =>
      split at h <;> try contradiction
      next valid =>
        simp only [compare_int, Val.cmpu, Val.cmpu_bool, if_pos he, if_pos valid]
        exact (unsigned_flags rs _ _ c a d).trans h
    next he =>
      split at h <;> try contradiction
      next valid =>
        simp only [compare_int, Val.cmpu, Val.cmpu_bool, if_neg he, if_pos valid]
        exact different_flags rs _ _ h

end LCC.ARM.Asmgen
