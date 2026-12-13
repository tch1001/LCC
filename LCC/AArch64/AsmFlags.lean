/- Flag computations for signed/unsigned integers, pointer comparisons
   and IEEE comparisons (including unordered floating-point operands). -/
import LCC.AArch64.AsmRounded

namespace LCC.AArch64.Asmgen
open Asm

/- The signed subtraction flag identity is independent of the target.
   The I32 version is already in Lib.Integers. Use the same argument as
   I32.lt_sub_overflow and the I64 proof in LCC/X86/Asmgenproof1. -/
private theorem i64_signed_sub_cases (x y : Int64) :
    ((I64.sub x y).toInt = x.toInt - y.toInt ∧
       -9223372036854775808 ≤ x.toInt - y.toInt ∧
       x.toInt - y.toInt ≤ 9223372036854775807) ∨
    ((I64.sub x y).toInt = x.toInt - y.toInt - 18446744073709551616 ∧
       9223372036854775807 < x.toInt - y.toInt) ∨
    ((I64.sub x y).toInt = x.toInt - y.toInt + 18446744073709551616 ∧
       x.toInt - y.toInt < -9223372036854775808) := by
  have hx : -9223372036854775808 ≤ x.toInt ∧
      x.toInt ≤ 9223372036854775807 := I64.signed_range x
  have hy : -9223372036854775808 ≤ y.toInt ∧
      y.toInt ≤ 9223372036854775807 := I64.signed_range y
  have hs : (I64.sub x y).toInt =
      (x.toInt - y.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  rw [Int.bmod_eq_emod] at hs
  split at hs <;> omega

private theorem i64_lt_sub_overflow (x y : Int64) :
    I64.xor (I64.sub_overflow x y I64.zero)
        (I64.negative (I64.sub x y)) =
      if I64.lt x y then I64.one else I64.zero := by
  unfold I64.sub_overflow I64.negative
  simp only [I64.signed, I64.min_signed, I64.max_signed]
  simp only [show (I64.zero : Int64).toInt = 0 from by decide, Int.sub_zero]
  have hlt : I64.lt x y = decide (x.toInt < y.toInt) :=
    BitVec.slt_eq_decide
  have hlts : I64.lt (I64.sub x y) I64.zero =
      decide ((I64.sub x y).toInt < 0) := by
    rw [show I64.lt (I64.sub x y) I64.zero =
        decide ((I64.sub x y).toInt < (I64.zero : Int64).toInt)
          from BitVec.slt_eq_decide,
      show (I64.zero : Int64).toInt = 0 from by decide]
  rw [hlt, hlts]
  have hrx : -9223372036854775808 ≤ x.toInt ∧
      x.toInt ≤ 9223372036854775807 := I64.signed_range x
  have hry : -9223372036854775808 ≤ y.toInt ∧
      y.toInt ≤ 9223372036854775807 := I64.signed_range y
  rcases i64_signed_sub_cases x y with
      ⟨hv, h₁, h₂⟩ | ⟨hv, h₁⟩ | ⟨hv, h₁⟩
  · rw [if_pos ⟨h₁, h₂⟩]
    by_cases hc : x.toInt < y.toInt
    · rw [if_pos (decide_eq_true (show (I64.sub x y).toInt < 0 by omega)),
        if_pos (decide_eq_true hc)]
      decide
    · rw [if_neg (by simp only [decide_eq_true_eq]; omega),
        if_neg (by simp only [decide_eq_true_eq]; omega)]
      decide
  · rw [if_neg (by rintro ⟨-, h₃⟩; omega),
      if_pos (decide_eq_true (show (I64.sub x y).toInt < 0 by omega)),
      if_neg (by simp only [decide_eq_true_eq]; omega)]
    decide
  · rw [if_neg (by rintro ⟨h₃, -⟩; omega),
      if_neg (by simp only [decide_eq_true_eq]; omega),
      if_pos (decide_eq_true (show x.toInt < y.toInt by omega))]
    decide

private theorem int64_sub_overflow (x y : Int64) :
    I32.xor
        (I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)))
        (I32.repr (I64.unsigned (I64.negative (I64.sub x y)))) =
      if I64.lt x y then I32.one else I32.zero := by
  have hmap :
      I32.xor
          (I32.repr (I64.unsigned (I64.sub_overflow x y I64.zero)))
          (I32.repr (I64.unsigned (I64.negative (I64.sub x y)))) =
        I32.repr (I64.unsigned
          (I64.xor (I64.sub_overflow x y I64.zero)
            (I64.negative (I64.sub x y)))) := by
    simp [I64.xor, I32.xor, I64.unsigned, I32.repr]
  rw [hmap, i64_lt_sub_overflow]
  cases I64.lt x y <;> decide

private def by_flags (c : Comparison) (eq lt : Bool) : Bool :=
  match c with
  | .Ceq => eq
  | .Cne => !eq
  | .Clt => lt
  | .Cle => lt || eq
  | .Cgt => !(lt || eq)
  | .Cge => !lt

private theorem unsigned_order {w : Nat} (x y : BitVec w) :
    (x.ult y || x == y) = !y.ult x := by
  by_cases h : x = y
  · subst y; simp [BitVec.ult_eq_decide]
  · have diff : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases lt : x.toNat < y.toNat
    · simp [BitVec.ult_eq_decide, lt, show ¬y.toNat < x.toNat by omega]
    · simp [h, BitVec.ult_eq_decide, lt, show y.toNat < x.toNat by omega]

private theorem signed_order {w : Nat} (x y : BitVec w) :
    (x.slt y || x == y) = !y.slt x := by
  rw [← BitVec.sle_eq_slt_or_eq, BitVec.sle_eq_not_slt]

private theorem signed_test (c : Comparison) (rs : Regset) (n v : Int32)
    (carry : Val) (eq lt : Bool) (sign : I32.xor v n = if lt then I32.one else I32.zero) :
    eval_testcond (cond_for_signed_cmp c)
      (set_flags rs (.Vint n) (Val.of_bool eq) carry (.Vint v)) =
      some (by_flags c eq lt) := by
  cases c <;> cases eq <;> cases lt <;>
    simp [eval_testcond, cond_for_signed_cmp, flag, set_flags, Val.of_bool, Vtrue, Vfalse,
      by_flags, sign] <;> decide

private theorem unsigned_test (c : Comparison) (rs : Regset) (n v : Val) (eq lt : Bool) :
    eval_testcond (cond_for_unsigned_cmp c)
      (set_flags rs n (Val.of_bool eq) (Val.of_bool (!lt)) v) =
      some (by_flags c eq lt) := by
  cases c <;> cases eq <;> cases lt <;> rfl

private theorem opt_some (b : Bool) : Val.of_optbool (some b) = Val.of_bool b := by
  cases b <;> rfl

theorem signed32_test (c : Comparison) (rs : Regset) (m : Mem) (x y : Val) {b : Bool}
    (h : Val.cmp_bool c x y = some b) :
    eval_testcond (cond_for_signed_cmp c) (compare_int rs x y m) = some b := by
  cases x <;> cases y <;> simp only [Val.cmp_bool] at h <;> try contradiction
  rename_i x y
  cases h
  simp only [compare_int, Val.negative, Val.sub_overflow, Val.sub, Val.cmpu, Val.cmpu_bool,
    I32.cmpu, opt_some]
  rw [signed_test c _ _ _ _ _ _ (I32.lt_sub_overflow x y)]
  have rev : (I32.lt x y || I32.eq x y) = !I32.lt y x := signed_order x y
  cases c <;> simp [by_flags, I32.cmp, rev]

theorem signed64_test (c : Comparison) (rs : Regset) (m : Mem) (x y : Val) {b : Bool}
    (h : Val.cmpl_bool c x y = some b) :
    eval_testcond (cond_for_signed_cmp c) (compare_long rs x y m) = some b := by
  cases x <;> cases y <;> simp only [Val.cmpl_bool] at h <;> try contradiction
  rename_i x y
  cases h
  simp only [compare_long, Val.negativel, Val.subl_overflow, Val.subl, Val.cmplu,
    Val.cmplu_bool, I64.cmpu, Option.map_some, Val.maketotal]
  rw [signed_test c _ _ _ _ _ _ (int64_sub_overflow x y)]
  have rev : (I64.lt x y || I64.eq x y) = !I64.lt y x := signed_order x y
  cases c <;> simp [by_flags, I64.cmp, rev]

theorem unsigned32_test (c : Comparison) (rs : Regset) (m : Mem) (x y : Val) {b : Bool}
    (h : Val.cmpu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_testcond (cond_for_unsigned_cmp c) (compare_int rs x y m) = some b := by
  cases x <;> cases y <;> simp [Val.cmpu_bool, LCC.Archi.ptr64] at h
  rename_i x y
  subst b
  simp only [compare_int, Val.cmpu, Val.cmpu_bool, I32.cmpu, opt_some]
  rw [unsigned_test]
  have rev : (I32.ltu x y || I32.eq x y) = !I32.ltu y x := unsigned_order x y
  cases c <;> simp [by_flags, rev]

private theorem compare_u64 (c : Comparison) (rs : Regset) (n v : Val) (x y : Int64) :
    eval_testcond (cond_for_unsigned_cmp c)
      (set_flags rs n (Val.of_bool (I64.cmpu .Ceq x y)) (Val.of_bool (I64.cmpu .Cge x y)) v) =
      some (I64.cmpu c x y) := by
  simp only [I64.cmpu]
  rw [unsigned_test]
  have rev : (I64.ltu x y || I64.eq x y) = !I64.ltu y x := unsigned_order x y
  cases c <;> simp [by_flags, rev]

theorem unsigned64_test (c : Comparison) (rs : Regset) (m : Mem) (x y : Val) {b : Bool}
    (h : Val.cmplu_bool (Mem.valid_pointer m) c x y = some b) :
    eval_testcond (cond_for_unsigned_cmp c) (compare_long rs x y m) = some b := by
  cases x <;> cases y <;>
    simp only [Val.cmplu_bool, LCC.Archi.ptr64, Bool.not_true, Bool.false_eq_true, if_false] at h <;>
    try contradiction
  all_goals
    simp only [compare_long, Val.cmplu, Val.cmplu_bool, LCC.Archi.ptr64, Bool.not_true,
      Bool.false_eq_true, if_false]
    repeat' split at h
    all_goals
      first
      | contradiction
      | (cases h; exact compare_u64 c rs _ _ _ _)
      | skip
  all_goals
    simp_all only [if_pos, POfs.cmpu, Option.map_some, Val.maketotal]
    first
    | (cases h; exact compare_u64 c rs _ _ _ _)
    | (cases c <;> simp only [Val.cmp_different_blocks] at h <;> cases h <;> rfl)

private theorem floating_test (c : Comparison) (rs : Regset) (ord : Option Ordering) :
    let t := set_flags rs (Val.of_bool (cmpOfComparison .Clt ord))
      (Val.of_bool (cmpOfComparison .Ceq ord)) (Val.of_bool (!cmpOfComparison .Clt ord))
      (Val.of_bool (!orderedOfComparison ord))
    eval_testcond (cond_for_float_cmp c) t = some (cmpOfComparison c ord) ∧
    eval_testcond (cond_for_float_not_cmp c) t = some (!cmpOfComparison c ord) := by
  cases ord with
  | none => cases c <;> exact ⟨rfl, rfl⟩
  | some ord => cases ord <;> cases c <;> exact ⟨rfl, rfl⟩

theorem float_test (c : Comparison) (rs : Regset) (x y : Val) :
    eval_testcond (cond_for_float_cmp c) (compare_float rs x y) = Val.cmpf_bool c x y ∧
    eval_testcond (cond_for_float_not_cmp c) (compare_float rs x y) =
      (Val.cmpf_bool c x y).map Bool.not := by
  cases x <;> cases y <;> first | exact floating_test c rs (Float.compare _ _) | cases c <;> exact ⟨rfl, rfl⟩

theorem single_test (c : Comparison) (rs : Regset) (x y : Val) :
    eval_testcond (cond_for_float_cmp c) (compare_single rs x y) = Val.cmpfs_bool c x y ∧
    eval_testcond (cond_for_float_not_cmp c) (compare_single rs x y) =
      (Val.cmpfs_bool c x y).map Bool.not := by
  cases x <;> cases y <;> first | exact floating_test c rs (Float32'.compare _ _) | cases c <;> exact ⟨rfl, rfl⟩

end LCC.AArch64.Asmgen
