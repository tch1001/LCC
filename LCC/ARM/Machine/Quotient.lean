/-
  Integer division by way of double precision. A quotient of two integers of
  at most 32 bits, rounded to 53 bits, has the same integer part as the
  exact quotient: the rounding error is smaller than the distance of the
  exact quotient to the next integer above it.
-/
import LCC.Lib.IEEE754_extra_reals2
import LCC.Flocq.Reals.BSN_DivSqrt
import LCC.Lib.Floats

namespace LCC.ARM.A32

open LCC.Flocq LCC.Flocq.BinaryFloat

private theorem small_generic (n : Int) (h : |n| ≤ 2 ^ 32) :
    generic_format radix2 (fexp 53 1024) (n : ℝ) :=
  (integer_representable_n 53 1024 n (by rw [abs_le] at h; omega)).2

/-- Two positive operands. The rounded quotient lies between the integer
    part of the exact one and the next integer. -/
private theorem rounded_pos (a b : Int) (ha0 : 0 < a) (ha : a ≤ 2 ^ 32) (hb0 : 0 < b)
    (hb : b ≤ 2 ^ 32) :
    Ztrunc (round radix2 (fexp 53 1024) (round_mode .mode_NE) ((a : ℝ) / (b : ℝ)))
      = Int.tdiv a b := by
  have ra : (0 : ℝ) < a := by exact_mod_cast ha0
  have rb : (0 : ℝ) < b := by exact_mod_cast hb0
  have ra' : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have rb' : (b : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hb
  have ha' : (a : ℝ) ≤ 2 ^ 32 := by exact_mod_cast ha
  have pos : (0 : ℝ) < a / b := div_pos ra rb
  have value : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha0.le
  rw [value]
  have n0 : 0 ≤ a / b := Int.ediv_nonneg ha0.le hb0.le
  have nle : a / b ≤ a := Int.ediv_le_self b ha0.le
  have low : ((a / b : Int) : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ rb]
    exact_mod_cast Int.ediv_mul_le a hb0.ne'
  have high : (a : ℝ) / b + 1 / b ≤ ((a / b : Int) : ℝ) + 1 := by
    rw [← add_div, div_le_iff₀ rb]
    have : a + 1 ≤ (a / b + 1) * b := by
      have := Int.lt_ediv_add_one_mul_self a hb0
      omega
    exact_mod_cast this
  have least : bpow radix2 (emin 53 1024 + ((53 : Nat) : Int) - 1) ≤ |(a : ℝ) / b| := by
    rw [abs_of_pos pos]
    calc bpow radix2 (emin 53 1024 + ((53 : Nat) : Int) - 1)
        ≤ bpow radix2 (-32) := bpow_le radix2 (by decide)
      _ = 1 / 2 ^ 32 := by
        show ((2 : Int) : ℝ) ^ (-32 : Int) = _
        norm_num
      _ ≤ (a : ℝ) / b := div_le_div₀ ra.le ra' rb rb'
  haveI : Prec_gt_0 ((53 : Nat) : Int) := ⟨by decide⟩
  obtain ⟨eps, small, eq⟩ := relative_error_FLT_ex radix2 (emin 53 1024) ((53 : Nat) : Int)
    (round_mode .mode_NE) ((a : ℝ) / b) least
  rw [← fexp_eq_FLT_exp] at eq
  have below : ((a / b : Int) : ℝ) ≤
      round radix2 (fexp 53 1024) (round_mode .mode_NE) ((a : ℝ) / b) :=
    round_ge_generic radix2 _ _ _ _ (small_generic _ (by rw [abs_of_nonneg n0]; omega)) low
  have small' : eps < 1 / 2 ^ 52 := by
    refine lt_of_lt_of_le (abs_lt.mp small).2 (le_of_eq ?_)
    show ((2 : Int) : ℝ) ^ (-((53 : Nat) : Int) + 1) = _
    norm_num
  have error : (a : ℝ) / b * eps < 1 / b := by
    calc (a : ℝ) / b * eps < a / b * (1 / 2 ^ 52) := mul_lt_mul_of_pos_left small' pos
      _ ≤ 2 ^ 32 / b * (1 / 2 ^ 52) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right ha' rb.le
      _ = 1 / b * (1 / 2 ^ 20) := by ring
      _ ≤ 1 / b * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num
      _ = 1 / b := mul_one _
  have above : round radix2 (fexp 53 1024) (round_mode .mode_NE) ((a : ℝ) / b)
      < ((a / b : Int) : ℝ) + 1 := by
    rw [eq, mul_add, mul_one]
    linarith
  have r0 : (0 : ℝ) ≤ ((a / b : Int) : ℝ) := by exact_mod_cast n0
  rw [Ztrunc_floor (r0.trans below)]
  exact Int.floor_eq_iff.mpr ⟨below, above⟩

private theorem rounded_neg (x : ℝ) :
    Ztrunc (round radix2 (fexp 53 1024) (round_mode .mode_NE) (-x)) =
      -Ztrunc (round radix2 (fexp 53 1024) (round_mode .mode_NE) x) := by
  have e : round radix2 (fexp 53 1024) (round_mode .mode_NE) (-x) =
      -round radix2 (fexp 53 1024) (round_mode .mode_NE) x :=
    round_NE_opp radix2 (fexp 53 1024) x
  rw [e, Ztrunc_opp]

private theorem rounded (a b : Int) (ha : |a| ≤ 2 ^ 32) (hb : |b| ≤ 2 ^ 32) (nz : b ≠ 0) :
    Ztrunc (round radix2 (fexp 53 1024) (round_mode .mode_NE) ((a : ℝ) / (b : ℝ)))
      = Int.tdiv a b := by
  rw [abs_le] at ha hb
  rcases lt_trichotomy a 0 with a0 | rfl | a0
  · rcases lt_or_gt_of_ne nz with b0 | b0
    · have := rounded_pos (-a) (-b) (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_tdiv_neg] at this
      rw [← this]
      push_cast
      rw [neg_div_neg_eq]
    · have := rounded_pos (-a) b (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_tdiv] at this
      push_cast at this
      rw [neg_div, rounded_neg] at this
      omega
  · rw [Int.zero_tdiv, Int.cast_zero, zero_div, round_0, ← Int.cast_zero, Ztrunc_IZR]
  · rcases lt_or_gt_of_ne nz with b0 | b0
    · have := rounded_pos a (-b) (by omega) (by omega) (by omega) (by omega)
      rw [Int.tdiv_neg] at this
      push_cast at this
      rw [div_neg, rounded_neg] at this
      omega
    · exact rounded_pos a b a0 (by omega) b0 (by omega)

/-- The conversion of the double-precision quotient towards zero is the
    integer quotient, whatever the rule for not-a-numbers. -/
theorem quotient (nan : Float → Float → {x : Float // x.is_nan = true}) (a b : Int)
    (ha : |a| ≤ 2 ^ 32) (hb : |b| ≤ 2 ^ 32) (nz : b ≠ 0) :
    ZofB (Bdiv nan .mode_NE (BofZ a) (BofZ b) : Float) = some (Int.tdiv a b) := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  haveI : PrecLtEmax 53 1024 := ⟨by decide⟩
  obtain ⟨va, fa, _⟩ := BofZ_representable (prec := 53) (emax := 1024) a
    (integer_representable_n 53 1024 a (by rw [abs_le] at ha; omega))
  obtain ⟨vb, _, _⟩ := BofZ_representable (prec := 53) (emax := 1024) b
    (integer_representable_n 53 1024 b (by rw [abs_le] at hb; omega))
  have rb : (b : ℝ) ≠ 0 := by exact_mod_cast nz
  have d := Bdiv_correct nan .mode_NE (BofZ a) (BofZ b) (by rw [vb]; exact rb)
  rw [va, vb] at d
  have bound : |(a : ℝ) / b| ≤ ((2 ^ 32 : Int) : ℝ) := by
    rw [abs_div]
    have one : (1 : ℝ) ≤ |(b : ℝ)| := by
      have : 1 ≤ |b| := Int.one_le_abs nz
      exact_mod_cast this
    have ha' : |(a : ℝ)| ≤ ((2 ^ 32 : Int) : ℝ) := by exact_mod_cast ha
    exact (div_le_self (abs_nonneg _) one).trans ha'
  have finite : |round radix2 (fexp 53 1024) (round_mode .mode_NE) ((a : ℝ) / b)|
      < bpow radix2 ((1024 : Nat) : Int) := by
    refine lt_of_le_of_lt (abs_round_le_generic radix2 _ _ _ _
      (small_generic (2 ^ 32) (by decide)) bound) ?_
    calc (((2 : Int) ^ 32 : Int) : ℝ) = bpow radix2 32 := by
          show _ = ((2 : Int) : ℝ) ^ (32 : Int)
          norm_num
      _ < _ := bpow_lt radix2 (by decide)
  rw [if_pos (Rlt_bool_true finite)] at d
  rw [ZofB_correct, d.2.1, fa, if_pos rfl, d.1, rounded a b ha hb nz]

theorem to_intu_quotient (nan : Float → Float → {x : Float // x.is_nan = true})
    (a b : Int32) (nz : I32.eq b I32.zero = false) :
    Float.to_intu (Bdiv nan .mode_NE (Float.of_intu a) (Float.of_intu b)) =
      some (I32.divu a b) := by
  have la := a.isLt
  have lb := b.isLt
  have nz' : (b.toNat : Int) ≠ 0 := by
    intro h
    have : b = I32.zero := BitVec.eq_of_toNat_eq (by show b.toNat = 0; omega)
    rw [this] at nz
    exact absurd nz (by decide)
  have q := quotient nan (I32.unsigned a) (I32.unsigned b)
    (by show |((a.toNat : Nat) : Int)| ≤ _; rw [abs_of_nonneg (by omega)]; omega)
    (by show |((b.toNat : Nat) : Int)| ≤ _; rw [abs_of_nonneg (by omega)]; omega) nz'
  have v : (I32.unsigned a).tdiv (I32.unsigned b) = ((a.toNat / b.toNat : Nat) : Int) := by
    show ((a.toNat : Nat) : Int).tdiv ((b.toNat : Nat) : Int) = _
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    norm_cast
  have small : a.toNat / b.toNat ≤ a.toNat := Nat.div_le_self _ _
  unfold Float.to_intu Float.of_intu
  rw [ZofB_range_intro _ 0 I32.max_unsigned _ (q.trans (congrArg some v)) (Int.natCast_nonneg _)
    (by show _ ≤ (4294967295 : Int); omega)]
  refine congrArg some (BitVec.eq_of_toNat_eq ?_)
  show (BitVec.ofInt 32 ((a.toNat / b.toNat : Nat) : Int)).toNat = (a / b).toNat
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega)]

theorem to_int_quotient (nan : Float → Float → {x : Float // x.is_nan = true})
    (a b : Int32) (nz : I32.eq b I32.zero = false)
    (over : (I32.eq a (I32.repr I32.min_signed) && I32.eq b I32.mone) = false) :
    Float.to_int (Bdiv nan .mode_NE (Float.of_int a) (Float.of_int b)) =
      some (I32.divs a b) := by
  have la := a.toInt_lt
  have ga := a.le_toInt
  have lb := b.toInt_lt
  have gb := b.le_toInt
  have nz' : b.toInt ≠ 0 := by
    intro h
    have : b = I32.zero := BitVec.eq_of_toInt_eq h
    rw [this] at nz
    exact absurd nz (by decide)
  have q := quotient nan (I32.signed a) (I32.signed b)
    (by show |a.toInt| ≤ _; rw [abs_le]; omega)
    (by show |b.toInt| ≤ _; rw [abs_le]; omega) nz'
  have small : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_le_self _ _
  have not_min : a.toInt.tdiv b.toInt ≠ 2147483648 := by
    intro h
    have a' : a.toInt = -2147483648 := by omega
    have b' : b.toInt = -1 := by
      have abs : a.toInt.natAbs / b.toInt.natAbs = 2147483648 := by
        have := Int.natAbs_tdiv a.toInt b.toInt
        rw [h] at this
        exact this.symm
      have one : b.toInt.natAbs = 1 := by
        rw [a'] at abs
        by_contra ne
        have two : 2 ≤ b.toInt.natAbs := by omega
        have := Nat.div_lt_self (n := 2147483648) (k := b.toInt.natAbs) (by decide) two
        change 2147483648 / b.toInt.natAbs = 2147483648 at abs
        omega
      rcases Int.natAbs_eq b.toInt with e | e
      · rw [one] at e
        rw [e, a'] at h
        exact absurd h (by decide)
      · rw [one] at e; exact e
    have ea : a = I32.repr I32.min_signed := BitVec.eq_of_toInt_eq (a'.trans (by decide))
    have eb : b = I32.mone := BitVec.eq_of_toInt_eq (b'.trans (by decide))
    rw [ea, eb] at over
    exact absurd over (by decide)
  unfold Float.to_int Float.of_int
  rw [ZofB_range_intro _ I32.min_signed I32.max_signed _ q
    (by show (-2147483648 : Int) ≤ a.toInt.tdiv b.toInt; omega)
    (by show a.toInt.tdiv b.toInt ≤ (2147483647 : Int); omega)]
  refine congrArg some (BitVec.eq_of_toInt_eq ?_)
  show (BitVec.ofInt 32 (a.toInt.tdiv b.toInt)).toInt = (a.sdiv b).toInt
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

end LCC.ARM.A32
