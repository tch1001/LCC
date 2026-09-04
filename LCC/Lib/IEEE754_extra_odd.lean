/-
  LCC — Lean C Compiler
  Port of the round-to-odd fragment of CompCert `lib/IEEE754_extra.v`:
  `round_odd_flt`, `round_odd_fix`, `Zrnd_odd_int` and `BofZ_round_odd`
  (the theorem behind `Float.of_longu`/`Float32.of_long*`: converting a
  64-bit integer to a float can go through a round-to-odd truncation of
  the low bits first).

  Source of truth: /home/degen2/lcc/lib/IEEE754_extra.v (CompCert a354849),
  lines 492–640; Flocq's `Prop/Round_odd.v` is ported in
  LCC/Flocq/Reals/Round_odd.lean.

  ## What this file relies on

  * `LCC/Lib/IEEE754_extra.lean` (Mathlib-free kernel): the computable
    `int_round_odd` and its integer lemmas `int_round_odd_le`,
    `int_round_odd_exact`, `int_upper_bound_eq`.  The theorems here are
    stated against those kernel definitions, not re-defined ones.
  * `LCC/Lib/IEEE754_extra_reals.lean`: `BofZ_finite`, `BofZ_finite_equal`.
  * `LCC/Flocq/Reals/Round_odd.lean`: `Zrnd_odd`, `valid_rnd_odd`,
    `round_N_odd`.

  ## Adaptations (see docs/progress/Flocq-BSN.md §2)

  * `prec`/`emax` are the kernel's `Nat` parameters, with the
    `PrecGt0`/`PrecLtEmax` classes; Coq's extra hypothesis `prec > 1` is the
    explicit argument `1 < prec`.
  * `round_odd_flt`'s `prec'`/`emin'` are `Int` (they are arbitrary Flocq
    format parameters); `round_odd_fix`'s `p` is an `Int` with `0 ≤ p`
    (as in Coq), while `BofZ_round_odd`'s `p` is a `Nat` (Coq: `0 ≤ p ≤
    emax - prec`) so that `2^(prec + p + 1)` is a plain `Int` power, matching
    `int_round_odd_bits`'s convention in the kernel file.
  * `Zrnd_odd_int` writes Coq's `2^p` as `2 ^ p.toNat` — exactly the
    kernel's `int_round_odd` spelling.  It is named `Zrnd_odd_int'` here:
    `LCC.Flocq.Zrnd_odd_int` is Flocq's unfolding helper in `Round_odd.lean`
    (a different statement), and both share the `LCC.Flocq` namespace.
-/

import LCC.Flocq.Reals.Round_odd
import LCC.Lib.IEEE754_extra_reals

namespace LCC.Flocq

noncomputable section

/-! ## Small bridges -/

/-- The kernel's radix is even (Coq: `Even_beta` for `radix2`). -/
private theorem radix2_even : radix2.val % 2 = 0 := by
  norm_num [radix2]

/-- `bpow radix2` of a natural exponent is the cast of the integer power
    (private copy of the same helper in LCC/Lib/IEEE754_extra_reals.lean). -/
private theorem bpow2_natCast (k : Nat) :
    bpow radix2 (k : Int) = (((2 : Int) ^ k : Int) : ℝ) := by
  rw [← IZR_Zpower radix2 (by positivity : (0 : Int) ≤ (k : Int)),
    Zpower_of_nonneg _ (by positivity)]
  simp [radix2]

/-! ## Rounding to odd the argument of `BofZ` — IEEE754_extra.v:490–640 -/

/-- `IEEE754_extra.round_odd_flt` (IEEE754_extra.v:492): rounding to odd in
    a wider FLT format (`prec' ≥ prec + 2`, `emin' ≤ emin - 2`) and then to
    nearest in the kernel's format is rounding to nearest directly. -/
theorem round_odd_flt (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (prec' emin' : Int) (x : ℝ) (choice : Int → Bool)
    (hprec : 1 < (prec : Int)) (hprec' : 1 < prec')
    (hpp : (prec : Int) + 2 ≤ prec') (hemin : emin' ≤ emin prec emax - 2) :
    round radix2 (fexp prec emax) (Znearest choice)
        (round radix2 (FLT_exp emin' prec') Zrnd_odd x) =
      round radix2 (fexp prec emax) (Znearest choice) x := by
  haveI : Prec_gt_0 prec' := ⟨by omega⟩
  haveI : Exists_NE radix2 (fexp prec emax) :=
    exists_NE_FLT radix2 (emin prec emax) (prec : Int) (Or.inr hprec)
  haveI : Exists_NE radix2 (FLT_exp emin' prec') :=
    exists_NE_FLT radix2 emin' prec' (Or.inr hprec')
  exact round_N_odd radix2 radix2_even (fexp prec emax) (FLT_exp emin' prec') choice
    (fun e => by
      show FLT_exp emin' prec' e ≤ fexp prec emax e - 2
      unfold FLT_exp fexp
      omega) x

/-- `IEEE754_extra.round_odd_fix` (IEEE754_extra.v:507): for `|x| ≥
    2^(prec + p + 1)`, rounding to odd at exponent `p` (FIX format) and then
    to nearest is rounding to nearest directly. -/
theorem round_odd_fix (prec emax : Nat) [PrecGt0 prec] [PrecLtEmax prec emax]
    (x : ℝ) (p : Int) (choice : Int → Bool)
    (hprec : 1 < (prec : Int)) (hp : 0 ≤ p)
    (hx : bpow radix2 ((prec : Int) + p + 1) ≤ |x|) :
    round radix2 (fexp prec emax) (Znearest choice)
        (round radix2 (FIX_exp p) Zrnd_odd x) =
      round radix2 (fexp prec emax) (Znearest choice) x := by
  by_cases hx0 : x = 0
  · rw [hx0, round_0]
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have hp0 := PrecGt0.out (prec := prec)
  have PREC : (prec : Int) + p + 2 ≤ mag radix2 x := by
    have := mag_le_abs radix2 (bpow radix2 ((prec : Int) + p + 1)) x
      (bpow_gt_0 _ _).ne' (by rw [abs_of_pos (bpow_gt_0 _ _)]; exact hx)
    rw [mag_bpow] at this
    omega
  have CANON : cexp radix2 (FLT_exp (emin prec emax - 2) (mag radix2 x - p)) x =
      cexp radix2 (FIX_exp p) x := by
    unfold cexp FLT_exp FIX_exp emin
    omega
  have RND : round radix2 (FIX_exp p) Zrnd_odd x =
      round radix2 (FLT_exp (emin prec emax - 2) (mag radix2 x - p)) Zrnd_odd x := by
    unfold round scaled_mantissa
    rw [CANON]
  rw [RND]
  exact round_odd_flt prec emax _ _ x choice hprec (by omega) (by omega) le_rfl

/-- `IEEE754_extra.Zrnd_odd_int` (IEEE754_extra.v:546): `Zrnd_odd` on
    `n * 2^(-p)`, scaled back, is the kernel's integer `int_round_odd`.

    Named `Zrnd_odd_int'` because `LCC.Flocq.Zrnd_odd_int` is already taken by
    the Flocq unfolding helper in `Round_odd.lean` (`x = IZR (Zfloor x) →
    Zrnd_odd x = Zfloor x`, the `left` branch of Coq's `Req_EM_T`); CompCert's
    same-named lemma is a different statement and lives in the same
    namespace here. -/
theorem Zrnd_odd_int' (n p : Int) (hp : 0 ≤ p) :
    Zrnd_odd ((n : ℝ) * bpow radix2 (-p)) * 2 ^ p.toNat = int_round_odd n p := by
  unfold int_round_odd
  set P : Int := 2 ^ p.toNat with hP
  have hP0 : (0 : Int) < P := by positivity
  have hPR : bpow radix2 p = (P : ℝ) := by
    rw [← IZR_Zpower radix2 hp, Zpower_of_nonneg _ hp]
    simp [radix2, hP]
  obtain ⟨q, hq⟩ : ∃ q, n / P = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, n % P = r := ⟨_, rfl⟩
  have hdiv : n = q * P + r := by
    rw [← hq, ← hr]
    have := Int.emod_def n P
    linarith
  have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg n hP0.ne'
  have hrP : r < P := hr ▸ Int.emod_lt_of_pos n hP0
  rw [hq, hr]
  have hpos : 0 < bpow radix2 (-p) := bpow_gt_0 _ _
  have hbinv : bpow radix2 p * bpow radix2 (-p) = 1 := by
    rw [← bpow_plus, show p + -p = 0 by ring]
    exact zpow_zero _
  have hsplit : (n : ℝ) * bpow radix2 (-p) = (q : ℝ) + (r : ℝ) * bpow radix2 (-p) := by
    rw [hdiv]
    push_cast
    rw [← hPR, add_mul, mul_assoc, hbinv, mul_one]
  have hr_lt : (r : ℝ) * bpow radix2 (-p) < 1 := by
    have : (r : ℝ) < bpow radix2 p := by
      rw [hPR]
      exact_mod_cast hrP
    calc (r : ℝ) * bpow radix2 (-p) < bpow radix2 p * bpow radix2 (-p) :=
          mul_lt_mul_of_pos_right this hpos
      _ = 1 := hbinv
  have hr_ge : 0 ≤ (r : ℝ) * bpow radix2 (-p) :=
    mul_nonneg (by exact_mod_cast hr0) hpos.le
  have hfl : Zfloor ((n : ℝ) * bpow radix2 (-p)) = q := by
    rw [hsplit]
    apply Zfloor_imp
    push_cast
    constructor <;> linarith
  by_cases hint : (n : ℝ) * bpow radix2 (-p) =
      ((Zfloor ((n : ℝ) * bpow radix2 (-p)) : Int) : ℝ)
  · rw [Zrnd_odd_int hint, hfl]
    rw [hfl] at hint
    have hr_eq : (r : ℝ) * bpow radix2 (-p) = 0 := by linarith
    have hr0' : r = 0 := by
      rcases mul_eq_zero.mp hr_eq with h | h
      · exact_mod_cast h
      · exact absurd h hpos.ne'
    rw [if_pos (Or.inl hr0')]
  · have hint' := hint
    rw [hfl] at hint'
    have hrne : r ≠ 0 := by
      intro h0
      apply hint'
      rw [hsplit, h0]
      simp
    by_cases hqe : q % 2 = 0
    · rw [Zrnd_odd_even hint (by rw [hfl]; exact hqe), Zceil_floor_neq (Ne.symm hint), hfl,
        if_neg (by omega)]
    · rw [Zrnd_odd_odd hint (by rw [hfl]; exact hqe), hfl, if_pos (Or.inr (by omega))]

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.BofZ_round_odd` (IEEE754_extra.v:610): for a large
    enough integer, `BofZ` may first round the low `p` bits to odd. -/
theorem BofZ_round_odd [PrecGt0 prec] [PrecLtEmax prec emax] (x : Int) (p : Nat)
    (hprec : 1 < prec)
    (hx : |x| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec))
    (hp : p ≤ emax - prec)
    (hxge : (2 : Int) ^ (prec + p + 1) ≤ |x|) :
    BofZ (prec := prec) (emax := emax) x = BofZ (int_round_odd x (p : Int)) := by
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have hp0 := PrecGt0.out (prec := prec)
  have DIV : (2 : Int) ^ p ∣ 2 ^ emax - 2 ^ (emax - prec) := by
    rw [int_upper_bound_eq prec emax hpe.le]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hp) _
  have YRANGE : |int_round_odd x (p : Int)| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec) := by
    have hB := int_round_odd_exact (p : Int) (2 ^ emax - 2 ^ (emax - prec))
      (by positivity) (by rw [Int.toNat_natCast]; exact DIV)
    have hB' := int_round_odd_exact (p : Int) (-(2 ^ emax - 2 ^ (emax - prec)))
      (by positivity) (by rw [Int.toNat_natCast]; exact dvd_neg.mpr DIV)
    rw [abs_le] at hx ⊢
    constructor
    · calc -((2 : Int) ^ emax - 2 ^ (emax - prec))
          = int_round_odd (-((2 : Int) ^ emax - 2 ^ (emax - prec))) (p : Int) := hB'.symm
        _ ≤ int_round_odd x (p : Int) := int_round_odd_le _ _ _ (by positivity) hx.1
    · calc int_round_odd x (p : Int)
          ≤ int_round_odd ((2 : Int) ^ emax - 2 ^ (emax - prec)) (p : Int) :=
            int_round_odd_le _ _ _ (by positivity) hx.2
        _ = _ := hB
  obtain ⟨X1, _, _⟩ := BofZ_finite (prec := prec) (emax := emax) x hx
  obtain ⟨Y1, _, _⟩ := BofZ_finite (prec := prec) (emax := emax) _ YRANGE
  apply BofZ_finite_equal _ _ hx YRANGE
  rw [X1, Y1]
  have H : ((int_round_odd x (p : Int) : Int) : ℝ) =
      round radix2 (FIX_exp (p : Int)) Zrnd_odd (x : ℝ) := by
    rw [← Zrnd_odd_int' x (p : Int) (by positivity)]
    unfold round scaled_mantissa cexp FIX_exp F2R
    simp only
    push_cast
    rw [Int.toNat_natCast, bpow2_natCast]
    norm_cast
  rw [H]
  symm
  have hxR : bpow radix2 ((prec : Int) + (p : Int) + 1) ≤ |(x : ℝ)| := by
    rw [show (prec : Int) + (p : Int) + 1 = ((prec + p + 1 : Nat) : Int) by push_cast; ring,
      bpow2_natCast, ← Int.cast_abs]
    exact_mod_cast hxge
  unfold round_mode
  exact round_odd_fix prec emax (x : ℝ) (p : Int) _ (by exact_mod_cast hprec) (by positivity) hxR

end BinaryFloat

end

end LCC.Flocq
