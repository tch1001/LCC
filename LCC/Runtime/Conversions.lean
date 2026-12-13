/-
  x86-64 SysV unsigned conversions in runtime/x86_64/i64_{utod,utof,dtou}.S.
  These algorithms only use signed conversions. Their specification is the
  standard builtin selected by LCC.Common.Builtins for each runtime symbol.
-/
import LCC.Lib.Floats_reals
import LCC.Common.Builtins

namespace LCC.Runtime.X86

open Flocq BinaryFloat

/-- The sign bit tested by TESTQ/JS. -/
def highBit (x : Int64) : Bool := x.msb

/-- SHR, AND, OR preserve the lost low bit as a sticky bit. -/
def halfOdd (x : Int64) : Int64 :=
  I64.or (I64.shru x I64.one) (I64.and x I64.one)

def utod (x : Int64) : Float :=
  if highBit x then
    let y := Float.of_long (halfOdd x)
    Float.add y y
  else Float.of_long x

def utof (x : Int64) : Float32' :=
  if highBit x then
    let y := Float32'.of_long (halfOdd x)
    Float32'.add y y
  else Float32'.of_long x

/-- The exact two eight-byte literals in the ELF read-only section. -/
def floatBias : Float := Float.of_bits (I64.repr 0x43e0000000000000)
def intBias : Int64 := I64.repr 0x8000000000000000

/-- UCOMISD, JNB, (SUBSD), CVTTSD2SIQ, (ADDQ). CVTTSD2SIQ is partial
    here. The specification only requires defined unsigned conversions. -/
def dtou (x : Float) : Option Int64 :=
  if Float.cmp .Cge x floatBias then
    (Float.to_long (Float.sub x floatBias)).map (I64.add · intBias)
  else Float.to_long x

private theorem signComparison (x : Int64) :
    I64.ltu x (I64.repr I64.half_modulus) = !highBit x := by
  simp only [I64.ltu, BitVec.ult_eq_decide, highBit, BitVec.msb_eq_decide]
  rw [show (I64.repr I64.half_modulus).toNat = 2 ^ 63 by decide]
  simp [← decide_not]

theorem utod_correct (x : Int64) : utod x = Float.of_longu x := by
  unfold utod
  have h := signComparison x
  cases hx : highBit x <;> rw [hx] at h
  · exact (Float.of_longu_of_long_1 x h).symm
  · rw [if_pos rfl, Float.mul2_add]
    exact (Float.of_longu_of_long_2 x h).symm

private theorem or_one (n : Nat) :
    n ||| 1 = if n % 2 = 1 then n else n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp only [Nat.testBit_zero]; split_ifs <;> simp <;> omega
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (1 : Nat) / 2 = 0 by rfl, Nat.zero_testBit, Bool.or_false]
    split_ifs
    · rfl
    · congr 1; omega

/-- In the high half, the signed CVTSI operand is both positive and
    large enough for exact rescaling of a rounded binary32. -/
theorem halfOdd_spec (x : Int64) (hx : highBit x = true) :
    (2 : Int) ^ 62 ≤ I64.signed (halfOdd x) ∧
    I64.signed (halfOdd x) * 2 = int_round_odd (I64.unsigned x) 1 := by
  have hhi := signComparison x
  rw [hx] at hhi
  simp only [I64.ltu, BitVec.ult_eq_decide, Bool.not_true,
    decide_eq_false_iff_not, not_lt] at hhi
  rw [show (I64.repr I64.half_modulus).toNat = 9223372036854775808 by decide] at hhi
  have hbound := x.isLt
  have hnat : (halfOdd x).toNat =
      if x.toNat % 2 = 0 then x.toNat / 2
      else if (x.toNat / 2) % 2 = 1 then x.toNat / 2 else x.toNat / 2 + 1 := by
    simp only [halfOdd, I64.or, I64.shru, I64.and, BitVec.toNat_or, BitVec.toNat_and,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
    rw [show I64.one.toNat = 1 by decide, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod, pow_one]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
    · rw [h, Nat.or_zero, if_pos rfl]
    · rw [h, or_one, if_neg (by decide : ¬ (1 : Nat) = 0)]
  have hlt : 2 * (halfOdd x).toNat < 2 ^ 64 := by rw [hnat]; split_ifs <;> omega
  unfold I64.signed I64.unsigned int_round_odd
  rw [BitVec.toInt_eq_toNat_of_lt hlt, hnat]
  norm_num
  split_ifs <;> omega

theorem utof_correct (x : Int64) : utof x = Float32'.of_longu x := by
  unfold utof
  split
  · rename_i hx
    obtain ⟨hge, heq⟩ := halfOdd_spec x hx
    have hle := (I64.signed_range (halfOdd x)).2
    have hu := I64.unsigned_range x
    simp only [I64.max_signed, I64.modulus] at hle hu
    rw [Float32'.mul2_add]
    unfold Float32'.mul Float32'.of_int Float32'.of_long Float32'.of_longu
    rw [show I32.signed (I32.repr 2) = 2 ^ 1 by decide,
        BofZ_mult_2p _ _ 1 (abs_le.mpr ⟨by norm_num; omega, by norm_num; omega⟩)
          (by rw [abs_of_nonneg (by omega)]; norm_num; omega) (by norm_num), pow_one, heq]
    exact (BofZ_round_odd (I64.unsigned x) 1 (by norm_num)
      (abs_le.mpr ⟨by norm_num; omega, by norm_num; omega⟩) (by norm_num)
      (by rw [abs_of_nonneg hu.1]; simp only [highBit, BitVec.msb_eq_decide,
           decide_eq_true_eq] at hx; unfold I64.unsigned; norm_num; omega)).symm
  · rename_i hx
    simp [highBit, BitVec.msb_eq_decide] at hx
    unfold Float32'.of_long Float32'.of_longu I64.signed I64.unsigned
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

theorem floatBias_eq : floatBias = BofZ I64.half_modulus := by
  have h : Float.to_bits (BofZ I64.half_modulus) = I64.repr 0x43e0000000000000 := by
    decide +kernel
  rw [floatBias, ← h, Float.of_to_bits]

private theorem biasRep : integer_representable 53 1024 I64.half_modulus :=
  integer_representable_2p 53 1024 63 (by norm_num)

/-- A short Sterbenz proof. The difference is smaller than both operands,
    so its exponent fits even before normalizing the integer mantissa. -/
private theorem exactDifference {e : Int → Int} [Valid_exp e] [Monotone_exp e]
    (x y : ℝ) (fx : generic_format radix2 e x) (fy : generic_format radix2 e y)
    (hxy : y ≤ x ∧ x ≤ 2 * y) : generic_format radix2 e (x - y) := by
  let rep := fun z : ℝ =>
    (⟨Ztrunc (scaled_mantissa radix2 e z), cexp radix2 e z⟩ : FlocqFloat radix2)
  refine generic_format_F2R' _ _ _ (Operations.Fminus radix2 (rep x) (rep y)) ?_ ?_
  · rw [Operations.F2R_minus, ← show x = F2R (rep x) from fx,
      ← show y = F2R (rep y) from fy]
  · intro hn
    rw [Operations.Fminus, Operations.Fexp_Fplus]
    change e (mag radix2 (x - y)) ≤ min (e (mag radix2 x)) (e (mag radix2 y))
    apply le_min <;> apply Monotone_exp.monotone_exp <;> apply mag_le_abs _ _ _ hn <;>
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] <;> linarith

/-- The upper branch subtracts exactly by Sterbenz. The ordinary
    ZofB_range_minus lemma assumes a threshold ≤ 2^precision, which
    does not hold for 2^63 in binary64. -/
private theorem subtract_bias (x : Float) (p : Int)
    (hp : ZofB x = some p) (hlo : 0 ≤ p) (hhi : p ≤ I64.max_unsigned)
    (hx : (I64.half_modulus : ℝ) ≤ x.B2R) :
    ZofB (Float.sub x floatBias) = some (p - I64.half_modulus) := by
  have hq : (0 : ℝ) ≤ (I64.half_modulus : ℝ) := by norm_num [I64.half_modulus]
  have hupper : ((p + 1 : Int) : ℝ) ≤ (I64.half_modulus : ℝ) * 2 := by
    exact_mod_cast (show p + 1 ≤ I64.half_modulus * 2 by
      unfold I64.half_modulus; unfold I64.max_unsigned at hhi; omega)
  have hrange := (ZofB_range_nonneg x p hp hlo).2
  rw [ZofB_correct] at hp
  split at hp
  · rename_i hfin
    have htr := Option.some.inj hp
    have hexact : round radix2 (fexp 53 1024) (round_mode .mode_NE)
        (x.B2R - (I64.half_modulus : ℝ)) = x.B2R - (I64.half_modulus : ℝ) := by
      apply round_generic
      exact exactDifference _ _ (generic_format_B2R x) biasRep.2 ⟨hx, by linarith⟩
    obtain ⟨heq, hfinite, _⟩ := BofZ_representable _ biasRep
    have hsub := Bminus_correct Float.binop_nan .mode_NE x (BofZ I64.half_modulus) hfin hfinite
    rw [heq, hexact] at hsub
    have hbound : |x.B2R - (I64.half_modulus : ℝ)| < bpow radix2 ((1024 : Nat) : Int) := by
      have hpow : (I64.half_modulus : ℝ) = bpow radix2 63 := by
        rw [← IZR_Zpower radix2 (by norm_num : (0 : Int) ≤ 63),
            Zpower_of_nonneg _ (by norm_num)]
        norm_num [radix2, I64.half_modulus, show Int.toNat 63 = 63 by decide]
      have hlt := bpow_lt radix2 (by decide : (63 : Int) < ((1024 : Nat) : Int))
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [if_pos (Rlt_bool_true hbound)] at hsub
    unfold Float.sub
    rw [floatBias_eq, ZofB_correct, if_pos hsub.2.1, hsub.1,
      Ztrunc_floor (by linarith), Zfloor_minus, ← Ztrunc_floor (by linarith : 0 ≤ x.B2R),
      htr]
  · simp at hp

theorem dtou_correct (x : Float) (n : Int64) (h : Float.to_longu x = some n) :
    dtou x = some n := by
  unfold Float.to_longu at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlo, hhi, hz⟩ := ZofB_range_inversion _ _ _ _ hp
  obtain ⟨heq, hfinite, _⟩ := BofZ_representable _ biasRep
  have hx : x.is_finite = true := by
    rw [ZofB_correct] at hz
    split at hz
    · assumption
    · simp at hz
  have hcmp : Float.cmp .Cge x floatBias = true ↔ (I64.half_modulus : ℝ) ≤ x.B2R := by
    unfold Float.cmp Float.compare
    rw [floatBias_eq, Bcompare_correct _ _ hx hfinite, heq]
    cases hc : Rcompare x.B2R (I64.half_modulus : ℝ) with
    | lt => simp [cmpOfComparison, not_le.mpr (Rcompare_Lt_inv hc)]
    | eq => simp [cmpOfComparison, (Rcompare_Eq_inv hc).ge]
    | gt => simp [cmpOfComparison, (Rcompare_Gt_inv hc).le]
  unfold dtou Float.to_long
  rw [if_congr hcmp rfl rfl]
  split
  · rename_i hge
    have hs := subtract_bias x p hz hlo hhi hge
    unfold I64.max_unsigned at hhi
    rw [ZofB_range_intro _ _ _ _ hs (by unfold I64.half_modulus I64.min_signed; omega)
      (by unfold I64.half_modulus I64.max_signed; omega), Option.map_some, Option.map_some]
    apply congrArg some
    change BitVec.ofInt 64 (p - I64.half_modulus) + BitVec.ofInt 64 I64.half_modulus =
      BitVec.ofInt 64 p
    rw [← BitVec.ofInt_add, sub_add_cancel]
  · rename_i hlt
    have hle : p < I64.half_modulus := by
      rcases Int.lt_or_eq_of_le hlo with hpos | hzero
      · have := lt_of_le_of_lt (ZofB_range_pos _ _ hz hpos).1 (lt_of_not_ge hlt)
        exact_mod_cast this
      · unfold I64.half_modulus; omega
    unfold I64.half_modulus at hle
    rw [ZofB_range_intro _ _ _ _ hz (by unfold I64.min_signed; omega)
      (by unfold I64.max_signed; omega)]
    rfl

theorem utod_builtin (x : Int64) :
    builtin_function_sem (.BI_standard .BI_i64_utod) [.Vlong x] =
      some (.Vfloat (utod x)) := by rw [utod_correct]; rfl

theorem utof_builtin (x : Int64) :
    builtin_function_sem (.BI_standard .BI_i64_utof) [.Vlong x] =
      some (.Vsingle (utof x)) := by rw [utof_correct]; rfl

theorem dtou_builtin (x : Float) (n : Int64)
    (h : builtin_function_sem (.BI_standard .BI_i64_dtou) [.Vfloat x] = some (.Vlong n)) :
    dtou x = some n := by
  change (Float.to_longu x).map Val.Vlong = some (.Vlong n) at h
  simpa using dtou_correct x n (by simpa using h)

end LCC.Runtime.X86
