/- Conversion of a double precision number to a 64-bit integer, by its two
   halves: the high half is the integer part of the number divided by 2^32,
   and the low half that of the rest. Both computations are exact. -/
import LCC.Lib.IEEE754_extra_reals2
import LCC.Flocq.Reals.BSN_Arith
import LCC.Lib.Floats

namespace LCC.ARM.A32
open LCC.Flocq LCC.Flocq.BinaryFloat

private abbrev Generic (x : ℝ) : Prop := generic_format radix2 (fexp 53 1024) x
private noncomputable abbrev rounded (x : ℝ) : ℝ := round radix2 (fexp 53 1024) (round_mode .mode_NE) x

private theorem two_bpow (e : Int) : bpow radix2 e = (2 : ℝ) ^ e := by
  show ((2 : Int) : ℝ) ^ e = _
  norm_num

private theorem p32 : (2 : ℝ) ^ (-32 : Int) = 1 / 4294967296 := by norm_num

private theorem p64 : (2 : ℝ) ^ (64 : Int) = 18446744073709551616 := by norm_num

/-- The number as an integer times a power of 2. -/
private theorem Generic.shape {x : ℝ} (h : Generic x) : ∃ m e : Int, x = m * 2 ^ e ∧ |m| < 9007199254740992 ∧ -1074 ≤ e := by
  haveI : Prec_gt_0 ((53 : Nat) : Int) := ⟨by decide⟩
  rw [Generic, fexp_eq_FLT_exp] at h
  obtain ⟨⟨m, e⟩, hx, hm, he⟩ := FLT_format_generic radix2 _ _ x h
  refine ⟨m, e, ?_, ?_, he⟩
  · rw [hx, F2R, two_bpow]
  · exact hm

private theorem Generic.of {x : ℝ} {m e : Int} (h : x = m * 2 ^ e) (hm : |m| < 9007199254740992) (he : -1074 ≤ e) : Generic x := by
  haveI : Prec_gt_0 ((53 : Nat) : Int) := ⟨by decide⟩
  rw [Generic, fexp_eq_FLT_exp]
  exact generic_format_FLT radix2 _ _ x ⟨⟨m, e⟩, by rw [h, F2R, two_bpow], hm, he⟩

private theorem bounds {x : ℝ} (h : 0 ≤ Ztrunc x) : -1 < x ∧ (x < 0 → Ztrunc x = 0) ∧ (0 ≤ x → (Ztrunc x : ℝ) ≤ x ∧ x < Ztrunc x + 1) := by
  have neg : x < 0 → Ztrunc x = 0 := fun lt => by
    have := Ztrunc_le lt.le
    rw [show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Ztrunc_IZR] at this
    omega
  refine ⟨?_, neg, fun ge => ?_⟩
  · by_cases lt : x < 0
    · exact (Ztrunc_range_zero x (neg lt)).1
    · linarith
  · rw [Ztrunc_floor ge]
    exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩

private theorem trunc_eq {x : ℝ} {n : Int} (h : (n : ℝ) ≤ x) (h' : x < n + 1) (n0 : 0 ≤ n) : Ztrunc x = n := by
  have : (0 : ℝ) ≤ n := by exact_mod_cast n0
  rw [Ztrunc_floor (this.trans h)]
  exact Int.floor_eq_iff.mpr ⟨h, h'⟩

/-- The high half, computed with a rounding. -/
private theorem high_half {x : ℝ} (g : Generic x) (h : 0 ≤ Ztrunc x) : Ztrunc (rounded (x * 2 ^ (-32 : Int))) = Ztrunc x / 4294967296 := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  obtain ⟨above, neg, pos⟩ := bounds h
  have half : Generic (1 / 2) := .of (m := 1) (e := -1) (by norm_num) (by norm_num) (by norm_num)
  by_cases small : x < 2147483648
  · have z : Ztrunc x / 4294967296 = 0 := by
      by_cases x0 : x < 0
      · rw [neg x0]; rfl
      · have := (pos (not_lt.mp x0)).1.trans_lt small
        have : Ztrunc x < 2147483648 := by exact_mod_cast this
        omega
    have near : |x * 2 ^ (-32 : Int)| ≤ 1 / 2 := by
      rw [p32, abs_le]; constructor <;> linarith
    have r := abs_round_le_generic radix2 (fexp 53 1024) (round_mode .mode_NE) _ _ half near
    have : |Ztrunc (rounded (x * 2 ^ (-32 : Int)))| ≤ 0 := by
      rw [← Ztrunc_abs]
      refine (Ztrunc_le r).trans (le_of_eq ?_)
      exact trunc_eq (by norm_num) (by norm_num) (le_refl 0)
    rw [z]
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  · have big := not_lt.mp small
    obtain ⟨low, high⟩ := pos (by linarith)
    obtain ⟨m, e, hx, hm, he⟩ := g.shape
    have he' : -1074 ≤ e - 32 := by
      by_contra lt
      have : (2 : ℝ) ^ e ≤ 2 ^ (-1042 : Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have m1 : (m : ℝ) ≤ 9007199254740992 := by exact_mod_cast (le_abs_self m).trans hm.le
      have : x ≤ 9007199254740992 * 2 ^ (-1042 : Int) := by
        rw [hx]
        refine (mul_le_mul_of_nonneg_right m1 (zpow_nonneg (by norm_num) _)).trans ?_
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      have : (9007199254740992 : ℝ) * 2 ^ (-1042 : Int) < 1 := by
        rw [show (9007199254740992 : ℝ) = 2 ^ (53 : Int) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
      linarith
    have exact_ : Generic (x * 2 ^ (-32 : Int)) := .of (m := m) (e := e - 32)
      (by rw [hx, mul_assoc, ← zpow_add₀ (by norm_num)]; rfl) hm he'
    rw [rounded, round_generic radix2 _ _ _ exact_, p32]
    have parts := Int.emod_add_mul_ediv (Ztrunc x) 4294967296
    have r0 := Int.emod_nonneg (Ztrunc x) (show (4294967296 : Int) ≠ 0 by norm_num)
    have r1 := Int.emod_lt_of_pos (Ztrunc x) (show (0 : Int) < 4294967296 by norm_num)
    have l : (4294967296 : ℝ) * (Ztrunc x / 4294967296 : Int) ≤ Ztrunc x := by exact_mod_cast (show 4294967296 * (Ztrunc x / 4294967296) ≤ Ztrunc x by omega)
    have u : (Ztrunc x : ℝ) + 1 ≤ 4294967296 * ((Ztrunc x / 4294967296 : Int) + 1) := by
      exact_mod_cast (show Ztrunc x + 1 ≤ 4294967296 * (Ztrunc x / 4294967296 + 1) by omega)
    exact trunc_eq (by linarith) (by linarith) (by omega)

/-- The rest is a number of the format, so that the subtraction is exact. -/
private theorem low_half {x : ℝ} (g : Generic x) (h : 0 ≤ Ztrunc x) :
    Generic (x - ((Ztrunc x / 4294967296 * 4294967296 : Int) : ℝ)) ∧
      Ztrunc (x - ((Ztrunc x / 4294967296 * 4294967296 : Int) : ℝ)) = Ztrunc x % 4294967296 := by
  obtain ⟨above, neg, pos⟩ := bounds h
  by_cases x0 : x < 0
  · rw [neg x0]; simpa [neg x0] using g
  obtain ⟨low, high⟩ := pos (not_lt.mp x0)
  have r0 := Int.emod_nonneg (Ztrunc x) (show (4294967296 : Int) ≠ 0 by norm_num)
  have r1 := Int.emod_lt_of_pos (Ztrunc x) (show (0 : Int) < 4294967296 by norm_num)
  have parts : Ztrunc x = Ztrunc x / 4294967296 * 4294967296 + Ztrunc x % 4294967296 := by omega
  have parts' : (Ztrunc x : ℝ) = ((Ztrunc x / 4294967296 * 4294967296 : Int) : ℝ) + (Ztrunc x % 4294967296 : Int) := by exact_mod_cast parts
  have q0 : (0 : ℝ) ≤ ((Ztrunc x / 4294967296 * 4294967296 : Int) : ℝ) := by exact_mod_cast (show 0 ≤ Ztrunc x / 4294967296 * 4294967296 by omega)
  have r0' : (0 : ℝ) ≤ (Ztrunc x % 4294967296 : Int) := by exact_mod_cast r0
  generalize Ztrunc x / 4294967296 * 4294967296 = q at *
  refine ⟨?_, trunc_eq (by linarith) (by linarith) r0⟩
  obtain ⟨m, e, hx, hm, he⟩ := g.shape
  by_cases e0 : 0 ≤ e
  · have int : x = ((m * 2 ^ e.toNat : Int) : ℝ) := by
      rw [hx]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg e0]
    have z : Ztrunc x = m * 2 ^ e.toNat := by rw [int, Ztrunc_IZR]
    refine .of (m := Ztrunc x % 4294967296) (e := 0) ?_ (by rw [abs_of_nonneg r0]; omega) (by norm_num)
    rw [zpow_zero, mul_one]
    have : x = Ztrunc x := by rw [z]; exact int
    linarith
  · have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have shifted : (q : ℝ) = ((q * 2 ^ (-e).toNat : Int) : ℝ) * 2 ^ e := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    have eq : x - q = ((m - q * 2 ^ (-e).toNat : Int) : ℝ) * 2 ^ e := by
      rw [Int.cast_sub, sub_mul, ← shifted, ← hx]
    refine .of eq ?_ he
    have m0 : (0 : ℝ) ≤ ((m - q * 2 ^ (-e).toNat : Int) : ℝ) := by
      by_contra lt
      have := mul_neg_of_neg_of_pos (not_le.mp lt) p
      linarith
    have m0 : 0 ≤ m - q * 2 ^ (-e).toNat := by exact_mod_cast m0
    have q0 : 0 ≤ q := by exact_mod_cast q0
    have : 0 ≤ q * 2 ^ (-e).toNat := by positivity
    rw [abs_of_nonneg m0]
    exact lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_abs_self m) hm)

/-! ## On numbers of the format -/

private theorem less_big {x : ℝ} (h : |x| ≤ 2 ^ (64 : Int)) : |rounded x| < bpow radix2 ((1024 : Nat) : Int) := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  have g : Generic (2 ^ (64 : Int)) := .of (m := 1) (e := 64) (by norm_num) (by norm_num) (by norm_num)
  refine (abs_round_le_generic radix2 _ _ _ _ g h).trans_lt ?_
  rw [two_bpow]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

variable (mul sub : Float → Float → {x : Float // x.is_nan = true})

/-- The high half of the integer part of `x`, for any `inv` that is 2^-32. -/
theorem truncate_high {x inv : Float} {z : Int} (h : ZofB_range x 0 18446744073709551615 = some z) (hinv : inv.B2R = 2 ^ (-32 : Int))
    (finite : inv.is_finite = true) : ZofB (Bmult mul .mode_NE x inv) = some (z / 4294967296) := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  haveI : PrecLtEmax 53 1024 := ⟨by decide⟩
  rw [ZofB_range_correct] at h
  split at h <;> cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨fx, z0⟩, z1⟩ := ok
  have g := generic_format_B2R (prec := 53) (emax := 1024) x
  obtain ⟨above, neg, pos⟩ := bounds z0
  have mult := Bmult_correct mul .mode_NE x inv
  rw [hinv] at mult
  have big : |x.B2R * 2 ^ (-32 : Int)| ≤ 2 ^ (64 : Int) := by
    have z1' : (Ztrunc x.B2R : ℝ) ≤ 18446744073709551615 := by exact_mod_cast z1
    have : x.B2R < 18446744073709551616 := by
      by_cases x0 : x.B2R < 0
      · linarith
      · linarith [(pos (not_lt.mp x0)).2]
    rw [p32, p64, abs_le]
    constructor <;> linarith
  rw [if_pos (Rlt_bool_true (less_big big))] at mult
  rw [ZofB_correct, mult.2.1, fx, finite, if_pos (by rfl), mult.1]
  exact congrArg some (high_half g z0)

/-- The low half: the integer part of what is left. -/
theorem truncate_low {x : Float} {z : Int} (h : ZofB_range x 0 18446744073709551615 = some z) :
    ZofB (Bminus sub .mode_NE x (BofZ (z / 4294967296 * 4294967296))) = some (z % 4294967296) := by
  haveI : PrecGt0 53 := ⟨by decide⟩
  haveI : PrecLtEmax 53 1024 := ⟨by decide⟩
  rw [ZofB_range_correct] at h
  split at h <;> cases h
  rename_i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨fx, z0⟩, z1⟩ := ok
  have g := generic_format_B2R (prec := 53) (emax := 1024) x
  obtain ⟨gen, value⟩ := low_half g z0
  obtain ⟨above, neg, pos⟩ := bounds z0
  have rep : integer_representable 53 1024 (Ztrunc x.B2R / 4294967296 * 4294967296) :=
    integer_representable_n2p 53 1024 (Ztrunc x.B2R / 4294967296) 32 ⟨by norm_num; omega, by norm_num; omega⟩ (by norm_num)
  obtain ⟨v, f, -⟩ := BofZ_representable (prec := 53) (emax := 1024) _ rep
  have minus := Bminus_correct sub .mode_NE x (BofZ (Ztrunc x.B2R / 4294967296 * 4294967296)) fx f
  rw [v] at minus
  have q0 : (0 : ℝ) ≤ ((Ztrunc x.B2R / 4294967296 * 4294967296 : Int) : ℝ) := by exact_mod_cast (show 0 ≤ Ztrunc x.B2R / 4294967296 * 4294967296 by omega)
  have q1 : ((Ztrunc x.B2R / 4294967296 * 4294967296 : Int) : ℝ) ≤ 18446744073709551615 := by
    exact_mod_cast (show Ztrunc x.B2R / 4294967296 * 4294967296 ≤ 18446744073709551615 by omega)
  have big : |x.B2R - ((Ztrunc x.B2R / 4294967296 * 4294967296 : Int) : ℝ)| ≤ 2 ^ (64 : Int) := by
    have z1' : (Ztrunc x.B2R : ℝ) ≤ 18446744073709551615 := by exact_mod_cast z1
    have : x.B2R < 18446744073709551616 := by
      by_cases x0 : x.B2R < 0
      · linarith
      · linarith [(pos (not_lt.mp x0)).2]
    rw [p64, abs_le]
    constructor <;> linarith
  rw [if_pos (Rlt_bool_true (less_big big))] at minus
  rw [ZofB_correct, minus.2.1, if_pos rfl, minus.1, round_generic radix2 _ _ _ gen, value]

end LCC.ARM.A32
