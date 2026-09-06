/-
  LCC — Lean C Compiler
  Port of the last arithmetic-dependent declarations of CompCert
  `lib/IEEE754_extra.v`: everything that `LCC/Lib/IEEE754_extra_reals.lean`
  (wave 2) had to leave as TODO markers (now `PORTED(...)` notes) because its Coq proof
  quotes `Bplus_correct` / `Bminus_correct` / `Bmult_correct` /
  `Bdiv_correct` / `Bcompare_correct`.

  Source of truth: /home/degen2/lcc/lib/IEEE754_extra.v (CompCert a354849),
  with Flocq 4.2.2 in /home/degen2/lcc/flocq.  Line numbers in the doc
  comments refer to that file.

  ## What this file relies on

  * `LCC/Lib/IEEE754_extra_reals.lean` (wave 2): `integer_representable` and
    its lemmas, `BofZ_finite`/`BofZ_representable`/`BofZ_exact`,
    `ZofB_correct`, `ZofB_range_nonneg`, `Zfloor_minus`,
    `Bexact_inverse_correct`, `Bconv_widen_exact`.
  * `LCC/Flocq/Reals/BSN_Arith.lean`: `BinaryFloat.Bplus_correct`,
    `Bminus_correct`, `Bmult_correct`, `Rcompare_F2R_cond_Zopp_*`.
  * `LCC/Flocq/Reals/BSN_DivSqrt.lean`: `BinaryFloat.Bdiv_correct`.
  * `LCC/Flocq/Reals/BSN_Compare.lean`: `BinaryFloat.Bcompare_correct`.

  ## Adaptations (on top of `IEEE754_extra_reals.lean`'s header)

  * The payload-level `*_correct` theorems take the NaN handler as an explicit
    argument and state overflow branches with `B2SF`; CompCert's `B2FF_inj`
    closing step is therefore `B2SF_inj_of_not_nan` (a private copy of the
    wave-2 lemma), with the non-NaN side supplied by `is_nan_binary_overflow`.
  * `sterbenz_aux` (Flocq `Prop/Sterbenz.v`) has no LCC port; the three
    lemmas `generic_format_plus`, `generic_format_plus_weak`, `sterbenz_aux`
    are proved here as private copies (generic in `beta`/`fexp`), exactly
    following the Coq proofs.
  * The exponent `p` of `BofZ_mult_2p` is a `Nat` (Coq: `0 <= p`), as for
    `integer_representable_2p`.
-/

import LCC.Lib.IEEE754_extra_reals
import LCC.Flocq.Reals.BSN_Arith
import LCC.Flocq.Reals.BSN_DivSqrt
import LCC.Flocq.Reals.BSN_Compare

namespace LCC.Flocq

noncomputable section

open Bracket

/-! ## Small bridges (private copies of `IEEE754_extra_reals.lean`'s) -/

/-- `bpow radix2` of a natural exponent is the cast of the integer power. -/
private theorem bpow2_natCast (k : Nat) :
    bpow radix2 (k : Int) = (((2 : Int) ^ k : Int) : ℝ) := by
  rw [← IZR_Zpower radix2 (by positivity : (0 : Int) ≤ (k : Int)),
    Zpower_of_nonneg _ (by positivity)]
  simp [radix2]

/-! ## Sterbenz — private port of Flocq `Prop/Sterbenz.v` -/

section Sterbenz

variable (beta : Radix) (fexp : Int → Int)

/-- Flocq `Sterbenz.generic_format_plus`. -/
private theorem generic_format_plus [Valid_exp fexp] [Monotone_exp fexp] (x y : ℝ)
    (Fx : generic_format beta fexp x) (Fy : generic_format beta fexp y)
    (Hxy : |x + y| ≤ bpow beta (min (mag beta x) (mag beta y))) :
    generic_format beta fexp (x + y) := by
  by_cases Zxy : x + y = 0
  · rw [Zxy]; exact generic_format_0 beta fexp
  by_cases Zx : x = 0
  · rw [Zx, zero_add]; exact Fy
  by_cases Zy : y = 0
  · rw [Zy, add_zero]; exact Fx
  rcases lt_or_eq_of_le Hxy with Hxy | Hxy
  · have Hx : x = F2R (⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩ :
        FlocqFloat beta) := Fx
    have Hy : y = F2R (⟨Ztrunc (scaled_mantissa beta fexp y), cexp beta fexp y⟩ :
        FlocqFloat beta) := Fy
    refine generic_format_F2R' beta fexp (x + y)
      (Operations.Fplus beta ⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩
        ⟨Ztrunc (scaled_mantissa beta fexp y), cexp beta fexp y⟩) ?_ ?_
    · rw [Operations.F2R_plus, ← Hx, ← Hy]
    · intro _
      rw [Operations.Fexp_Fplus]
      show cexp beta fexp (x + y) ≤ min (cexp beta fexp x) (cexp beta fexp y)
      unfold cexp
      have h1 : mag beta (x + y) ≤ min (mag beta x) (mag beta y) :=
        mag_le_bpow beta _ _ Zxy Hxy
      exact le_min
        (Monotone_exp.monotone_exp (fexp := fexp) _ _ (h1.trans (min_le_left _ _)))
        (Monotone_exp.monotone_exp (fexp := fexp) _ _ (h1.trans (min_le_right _ _)))
  · apply generic_format_abs_inv
    rw [Hxy]
    apply generic_format_bpow
    rcases min_choice (mag beta x) (mag beta y) with h | h <;> rw [h]
    · exact (Valid_exp.valid_exp (fexp := fexp) _).1 (mag_generic_gt beta fexp x Zx Fx)
    · exact (Valid_exp.valid_exp (fexp := fexp) _).1 (mag_generic_gt beta fexp y Zy Fy)

/-- Flocq `Sterbenz.generic_format_plus_weak`. -/
private theorem generic_format_plus_weak [Valid_exp fexp] [Monotone_exp fexp] (x y : ℝ)
    (Fx : generic_format beta fexp x) (Fy : generic_format beta fexp y)
    (Hxy : |x + y| ≤ min |x| |y|) :
    generic_format beta fexp (x + y) := by
  by_cases Zx : x = 0
  · rw [Zx, zero_add]; exact Fy
  by_cases Zy : y = 0
  · rw [Zy, add_zero]; exact Fx
  refine generic_format_plus beta fexp x y Fx Fy (Hxy.trans ?_)
  rcases le_total |x| |y| with h | h
  · rw [min_eq_left h, min_eq_left (mag_le_abs beta x y Zx h)]
    exact (bpow_mag_gt beta x).le
  · rw [min_eq_right h, min_eq_right (mag_le_abs beta y x Zy h)]
    exact (bpow_mag_gt beta y).le

/-- Flocq `Sterbenz.sterbenz_aux`. -/
private theorem sterbenz_aux [Valid_exp fexp] [Monotone_exp fexp] (x y : ℝ)
    (Fx : generic_format beta fexp x) (Fy : generic_format beta fexp y)
    (h : y ≤ x ∧ x ≤ 2 * y) :
    generic_format beta fexp (x - y) := by
  rw [sub_eq_add_neg]
  apply generic_format_plus_weak beta fexp x (-y) Fx (generic_format_opp beta fexp y Fy)
  have hy0 : 0 ≤ y := by linarith
  rw [abs_neg, ← sub_eq_add_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg hy0]
  exact le_min (by linarith) (by linarith)

end Sterbenz

namespace BinaryFloat

variable {prec emax : Nat}

/-- Lean-only: `B2SF` is injective on non-NaN floats (Coq's `B2FF_inj`,
    which is what CompCert uses to close the overflow branches; `B2SF`
    forgets the NaN payload, hence the hypothesis). -/
private theorem B2SF_inj_of_not_nan (x y : BinaryFloat prec emax)
    (hx : x.is_nan = false) (h : x.B2SF = y.B2SF) : x = y := by
  cases x <;> cases y <;> simp_all [B2SF, is_nan]

/-- Lean-only: a float whose `B2SF` is `binary_overflow …` is not a NaN. -/
private theorem not_nan_of_B2SF_overflow (x : BinaryFloat prec emax) (m : Mode) (s : Bool)
    (h : x.B2SF = binary_overflow prec emax m s) : x.is_nan = false := by
  rw [← is_nan_B2SF, h]
  exact is_nan_binary_overflow prec emax m s

/-- Lean-only closing step shared by `BofZ_plus`/`BofZ_minus`/`BofZ_mult`/
    `BofZ_mult_2p`: a float that satisfies the specification of `BofZ n`
    (`BofZ_correct`) *is* `BofZ n`. -/
private theorem eq_BofZ_of_spec [PrecGt0 prec] [PrecLtEmax prec emax]
    (f : BinaryFloat prec emax) (n : Int)
    (h : if Rlt_bool |round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ)|
          (bpow radix2 (emax : Int)) then
        f.B2R = round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ) ∧
          f.is_finite = true ∧ f.Bsign = decide (n < 0)
      else f.B2SF = binary_overflow prec emax .mode_NE (decide (n < 0))) :
    f = BofZ n := by
  have hz := BofZ_correct prec emax n
  split at h
  · rename_i hcond
    rw [if_pos hcond] at hz
    exact B2R_Bsign_inj _ _ h.2.1 hz.2.1 (h.1.trans hz.1.symm) (h.2.2.trans hz.2.2.symm)
  · rename_i hcond
    rw [if_neg hcond] at hz
    exact B2SF_inj_of_not_nan _ _ (not_nan_of_B2SF_overflow _ _ _ h) (h.trans hz.symm)

/-! ## Commutation of `BofZ` with `+`, `-`, `*` — IEEE754_extra.v:300–490 -/

/-- `IEEE754_extra.BofZ_plus` (IEEE754_extra.v:300). -/
theorem BofZ_plus [PrecGt0 prec] [PrecLtEmax prec emax]
    (plus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (p q : Int) (hp : integer_representable prec emax p)
    (hq : integer_representable prec emax q) :
    Bplus plus_nan .mode_NE (BofZ p) (BofZ q) = BofZ (p + q) := by
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec) (emax := emax) p hp
  obtain ⟨D, E, F⟩ := BofZ_representable (prec := prec) (emax := emax) q hq
  have hc := Bplus_correct plus_nan .mode_NE (BofZ p) (BofZ q) B E
  rw [A, D, C, F, ← Int.cast_add] at hc
  apply eq_BofZ_of_spec
  split at hc
  · rename_i hcond
    rw [if_pos hcond]
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [hc.2.2, show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Rcompare_IZR]
    unfold Zcompare
    by_cases h1 : p + q < 0
    · rw [if_pos h1, decide_eq_true h1]
    · rw [if_neg h1, decide_eq_false h1]
      by_cases h2 : p + q = 0
      · rw [if_pos h2]
        show (decide (p < 0) && decide (q < 0)) = false
        rcases (by omega : 0 ≤ p ∨ 0 ≤ q) with h3 | h3
        · rw [decide_eq_false (by omega : ¬ p < 0)]; rfl
        · rw [decide_eq_false (by omega : ¬ q < 0)]; exact Bool.and_false _
      · rw [if_neg h2]
  · rename_i hcond
    rw [if_neg hcond]
    obtain ⟨U, V⟩ := hc
    rw [U]
    congr 1
    by_cases h1 : p < 0
    · rw [decide_eq_true h1] at V ⊢
      have h2 : q < 0 := of_decide_eq_true V.symm
      rw [decide_eq_true (by omega : p + q < 0)]
    · rw [decide_eq_false h1] at V ⊢
      have h2 : ¬ q < 0 := of_decide_eq_false V.symm
      rw [decide_eq_false (by omega : ¬ p + q < 0)]

/-- `IEEE754_extra.BofZ_minus` (IEEE754_extra.v:331). -/
theorem BofZ_minus [PrecGt0 prec] [PrecLtEmax prec emax]
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (p q : Int) (hp : integer_representable prec emax p)
    (hq : integer_representable prec emax q) :
    Bminus minus_nan .mode_NE (BofZ p) (BofZ q) = BofZ (p - q) := by
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec) (emax := emax) p hp
  obtain ⟨D, E, F⟩ := BofZ_representable (prec := prec) (emax := emax) q hq
  have hc := Bminus_correct minus_nan .mode_NE (BofZ p) (BofZ q) B E
  rw [A, D, C, F, ← Int.cast_sub] at hc
  apply eq_BofZ_of_spec
  split at hc
  · rename_i hcond
    rw [if_pos hcond]
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [hc.2.2, show (0 : ℝ) = ((0 : Int) : ℝ) by norm_num, Rcompare_IZR]
    unfold Zcompare
    by_cases h1 : p - q < 0
    · rw [if_pos h1, decide_eq_true h1]
    · rw [if_neg h1, decide_eq_false h1]
      by_cases h2 : p - q = 0
      · rw [if_pos h2]
        show (decide (p < 0) && !decide (q < 0)) = false
        rcases (by omega : 0 ≤ p ∨ q < 0) with h3 | h3
        · rw [decide_eq_false (by omega : ¬ p < 0)]; rfl
        · rw [decide_eq_true h3]; exact Bool.and_false _
      · rw [if_neg h2]
  · rename_i hcond
    rw [if_neg hcond]
    obtain ⟨U, V⟩ := hc
    rw [U]
    congr 1
    by_cases h1 : p < 0
    · rw [decide_eq_true h1] at V ⊢
      have h2 : ¬ q < 0 := by
        intro h2; rw [decide_eq_true h2] at V; exact Bool.noConfusion V
      rw [decide_eq_true (by omega : p - q < 0)]
    · rw [decide_eq_false h1] at V ⊢
      have h2 : q < 0 := by
        by_contra h2; rw [decide_eq_false h2] at V; exact Bool.noConfusion V
      rw [decide_eq_false (by omega : ¬ p - q < 0)]

/-- The sign bookkeeping shared by `BofZ_mult` and `BofZ_mult_2p`
    (Coq's inline `SIGN` assertions): for `0 < q`,
    `xorb (p <? 0) (q <? 0) = (p * q <? 0)`. -/
private theorem xor_decide_lt_mul (p q : Int) (hq : 0 < q) :
    Bool.xor (decide (p < 0)) (decide (q < 0)) = decide (p * q < 0) := by
  rw [decide_eq_false (not_lt.mpr hq.le), Bool.xor_false]
  by_cases h : p < 0
  · rw [decide_eq_true h, decide_eq_true (mul_neg_of_neg_of_pos h hq)]
  · rw [decide_eq_false h,
      decide_eq_false (not_lt.mpr (mul_nonneg (not_lt.mp h) hq.le))]

/-- The closing step shared by `BofZ_mult` and `BofZ_mult_2p`: once
    `Bmult_correct`'s conclusion has been rewritten into the shape of
    `BofZ_correct (p * q)`, the two floats coincide. -/
private theorem Bmult_eq_BofZ_of_spec [PrecGt0 prec] [PrecLtEmax prec emax]
    (f : BinaryFloat prec emax) (n : Int)
    (h : if Rlt_bool |round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ)|
          (bpow radix2 (emax : Int)) then
        f.B2R = round radix2 (fexp prec emax) (round_mode .mode_NE) ((n : Int) : ℝ) ∧
          f.is_finite = (true && true) ∧
          (f.is_nan = false → f.Bsign = decide (n < 0))
      else f.B2SF = binary_overflow prec emax .mode_NE (decide (n < 0))) :
    f = BofZ n := by
  apply eq_BofZ_of_spec
  split at h
  · rename_i hcond
    rw [if_pos hcond]
    have hfin : f.is_finite = true := h.2.1
    exact ⟨h.1, hfin, h.2.2 (is_finite_not_is_nan f hfin)⟩
  · rename_i hcond
    rw [if_neg hcond]
    exact h

/-- `IEEE754_extra.BofZ_mult` (IEEE754_extra.v:365). -/
theorem BofZ_mult [PrecGt0 prec] [PrecLtEmax prec emax]
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (p q : Int) (hp : integer_representable prec emax p)
    (hq : integer_representable prec emax q) (hq0 : 0 < q) :
    Bmult mult_nan .mode_NE (BofZ p) (BofZ q) = BofZ (p * q) := by
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec) (emax := emax) p hp
  obtain ⟨D, E, F⟩ := BofZ_representable (prec := prec) (emax := emax) q hq
  have hc := Bmult_correct mult_nan .mode_NE (BofZ p) (BofZ q)
  rw [A, B, C, D, E, F, ← Int.cast_mul, xor_decide_lt_mul p q hq0] at hc
  exact Bmult_eq_BofZ_of_spec _ _ hc

/-- `IEEE754_extra.BofZ_mult_2p` (IEEE754_extra.v:412).  The exponent `p`
    is a `Nat` (Coq: `0 <= p`). -/
theorem BofZ_mult_2p [PrecGt0 prec] [PrecLtEmax prec emax]
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (x : Int) (p : Nat)
    (hx : |x| ≤ (2 : Int) ^ emax - 2 ^ (emax - prec))
    (hx2 : (2 : Int) ^ prec ≤ |x|)
    (hp : (p : Int) ≤ (emax : Int) - 1) :
    Bmult mult_nan .mode_NE (BofZ x) (BofZ (2 ^ p)) = BofZ (x * 2 ^ p) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have h2p : (0 : Int) < 2 ^ p := by positivity
  have h2prec : (0 : Int) < 2 ^ prec := by positivity
  by_cases hx0 : x = 0
  · subst hx0
    exact BofZ_mult mult_nan 0 (2 ^ p)
      (integer_representable_n prec emax 0 ⟨by omega, by omega⟩)
      (integer_representable_2p prec emax p hp) h2p
  · have hxR : ((x : Int) : ℝ) ≠ 0 := by exact_mod_cast hx0
    obtain ⟨A, B, C⟩ := BofZ_finite (prec := prec) (emax := emax) x hx
    obtain ⟨D, E, F⟩ := BofZ_representable (prec := prec) (emax := emax) (2 ^ p)
      (integer_representable_2p prec emax p hp)
    have h2pR : (((2 : Int) ^ p : Int) : ℝ) = bpow radix2 (p : Int) := (bpow2_natCast p).symm
    have hcast : ((x * 2 ^ p : Int) : ℝ) = ((x : Int) : ℝ) * bpow radix2 (p : Int) := by
      rw [Int.cast_mul, h2pR]
    -- `prec + 1 ≤ mag x`
    have hmag : (prec : Int) + 1 ≤ mag radix2 ((x : Int) : ℝ) := by
      apply mag_ge_bpow
      rw [show (prec : Int) + 1 - 1 = (prec : Int) by ring, bpow2_natCast, ← Int.cast_abs]
      exact_mod_cast hx2
    -- `cexp (x * 2^p) = cexp x + p`
    have H3 : cexp radix2 (fexp prec emax) ((x * 2 ^ p : Int) : ℝ)
        = cexp radix2 (fexp prec emax) ((x : Int) : ℝ) + (p : Int) := by
      unfold cexp
      rw [hcast, mag_mult_bpow radix2 _ _ hxR]
      unfold fexp emin
      omega
    -- `round x * 2^p = round (x * 2^p)`
    have H4 : ∀ rnd : ℝ → Int,
        round radix2 (fexp prec emax) rnd ((x : Int) : ℝ) * (((2 : Int) ^ p : Int) : ℝ)
          = round radix2 (fexp prec emax) rnd ((x * 2 ^ p : Int) : ℝ) := by
      intro rnd
      unfold round scaled_mantissa
      rw [H3, hcast, h2pR, neg_add, bpow_plus]
      have hpp : bpow radix2 (p : Int) * bpow radix2 (-(p : Int)) = 1 := by
        rw [← bpow_plus, add_neg_cancel]; exact zpow_zero _
      unfold F2R
      simp only
      rw [bpow_plus radix2 (cexp radix2 (fexp prec emax) ((x : Int) : ℝ)) (p : Int)]
      rw [show ((x : Int) : ℝ) * bpow radix2 (p : Int)
            * (bpow radix2 (-(cexp radix2 (fexp prec emax) ((x : Int) : ℝ)))
              * bpow radix2 (-(p : Int)))
          = ((x : Int) : ℝ) * bpow radix2 (-(cexp radix2 (fexp prec emax) ((x : Int) : ℝ)))
              * (bpow radix2 (p : Int) * bpow radix2 (-(p : Int))) by ring, hpp, mul_one]
      ring
    -- rounding is idempotent
    have H5 : ∀ (m : Mode) (y : ℝ),
        round radix2 (fexp prec emax) (round_mode m)
            (round radix2 (fexp prec emax) (round_mode m) y)
          = round radix2 (fexp prec emax) (round_mode m) y :=
      fun m y => round_generic radix2 _ _ _ (generic_format_round radix2 _ _ y)
    have hc := Bmult_correct mult_nan .mode_NE (BofZ x) (BofZ (2 ^ p))
    rw [A, B, C, D, E, F, H4, H5, xor_decide_lt_mul x (2 ^ p) h2p] at hc
    exact Bmult_eq_BofZ_of_spec _ _ hc

/-! A symmetric positive-factor corollary of the source `BofZ_mult` theorem.
    The positivity requirement remains on the factor supplied to
    `BofZ_mult`, so this does not alter the signed-zero behavior of IEEE
    multiplication at zero. -/

/-- `BofZ_mult` with its positive factor on the left, using the source
    `Bmult_commut` bridge (IEEE754_extra.v:365, 904). -/
theorem BofZ_mult_of_pos_left [PrecGt0 prec] [PrecLtEmax prec emax]
    (mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (p q : Int) (hp : integer_representable prec emax p)
    (hq : integer_representable prec emax q) (hp0 : 0 < p)
    (NAN : ∀ x y : BinaryFloat prec emax, mult_nan x y = mult_nan y x) :
    Bmult mult_nan .mode_NE (BofZ p) (BofZ q) = BofZ (p * q) := by
  calc
    Bmult mult_nan .mode_NE (BofZ p) (BofZ q) =
        Bmult mult_nan .mode_NE (BofZ q) (BofZ p) :=
      Bmult_commut mult_nan .mode_NE (BofZ p) (BofZ q) (NAN _ _)
    _ = BofZ (q * p) := BofZ_mult mult_nan q p hq hp hp0
    _ = BofZ (p * q) := by rw [Int.mul_comm]

end BinaryFloat

/-! ## `ZofB` and subtraction — IEEE754_extra.v:797–885 -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.ZofB_minus` (IEEE754_extra.v:797). -/
theorem ZofB_minus [PrecGt0 prec] [PrecLtEmax prec emax]
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec emax) (p q : Int)
    (h : ZofB f = some p) (hpq : 0 ≤ p ∧ p < 2 * q) (hq : q ≤ 2 ^ prec)
    (hqf : (q : ℝ) ≤ f.B2R) :
    ZofB (Bminus minus_nan m f (BofZ q)) = some (p - q) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  have h2prec : (0 : Int) < 2 ^ prec := by positivity
  have Q : -(2 : Int) ^ prec ≤ q ∧ q ≤ 2 ^ prec := ⟨by omega, hq⟩
  have RANGE := ZofB_range_nonneg f p h hpq.1
  rw [ZofB_correct] at h
  split at h
  · rename_i FIN
    have hp : Ztrunc f.B2R = p := Option.some.inj h
    have PQ2 : ((p + 1 : Int) : ℝ) ≤ (q : ℝ) * 2 := by
      exact_mod_cast (by omega : p + 1 ≤ q * 2)
    have EXACT : round radix2 (fexp prec emax) (round_mode m) (f.B2R - (q : ℝ))
        = f.B2R - (q : ℝ) := by
      apply round_generic
      apply sterbenz_aux radix2 (fexp prec emax) _ _ (generic_format_B2R f)
        (integer_representable_n prec emax q Q).2
      constructor
      · exact hqf
      · linarith [RANGE.2]
    obtain ⟨A, B, C⟩ := BofZ_exact (prec := prec) (emax := emax) q Q
    have hc := Bminus_correct minus_nan m f (BofZ q) FIN B
    rw [A, EXACT] at hc
    have hlt : |f.B2R - (q : ℝ)| < bpow radix2 (emax : Int) := by
      have hqR : (q : ℝ) ≤ bpow radix2 (prec : Int) := by
        rw [bpow2_natCast]; exact_mod_cast hq
      have hb : bpow radix2 (prec : Int) < bpow radix2 (emax : Int) :=
        bpow_lt radix2 (by omega)
      rw [abs_lt]
      constructor <;> linarith [RANGE.2]
    rw [if_pos (Rlt_bool_true hlt)] at hc
    obtain ⟨D, E, _⟩ := hc
    rw [ZofB_correct, if_pos E, D]
    congr 1
    have h0 : (0 : ℝ) ≤ f.B2R - (q : ℝ) := by linarith
    have h0' : (0 : ℝ) ≤ f.B2R := by
      have : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : Int) ≤ q)
      linarith
    rw [Ztrunc_floor h0, Zfloor_minus, ← Ztrunc_floor h0', hp]
  · exact absurd h (by simp)

/-- `IEEE754_extra.ZofB_range_minus` (IEEE754_extra.v:872). -/
theorem ZofB_range_minus [PrecGt0 prec] [PrecLtEmax prec emax]
    (minus_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec emax) (p q : Int)
    (h : ZofB_range f 0 (2 * q - 1) = some p) (hq : q ≤ 2 ^ prec)
    (hqf : (q : ℝ) ≤ f.B2R) :
    ZofB_range (Bminus minus_nan m f (BofZ q)) (-q) (q - 1) = some (p - q) := by
  obtain ⟨A, B, C⟩ := ZofB_range_inversion f _ _ p h
  exact ZofB_range_intro _ _ _ _
    (ZofB_minus minus_nan m f p q C ⟨A, by omega⟩ hq hqf) (by omega) (by omega)

end BinaryFloat

/-! ## Algebraic identities — IEEE754_extra.v:919–1075 -/

namespace BinaryFloat

variable {prec emax : Nat}

/-- `IEEE754_extra.Bmult2_Bplus` (IEEE754_extra.v:919): multiplication by 2
    is diagonal addition. -/
theorem Bmult2_Bplus [PrecGt0 prec] [PrecLtEmax prec emax]
    (plus_nan mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (f : BinaryFloat prec emax)
    (NAN : ∀ x y : BinaryFloat prec emax,
      x.is_nan = true → y.is_finite = true → plus_nan x x = mult_nan x y) :
    Bplus plus_nan m f f = Bmult mult_nan m f (BofZ 2) := by
  have hp0 := PrecGt0.out (prec := prec)
  have hpe := PrecLtEmax.out (prec := prec) (emax := emax)
  obtain ⟨A, B, C⟩ := BofZ_representable (prec := prec) (emax := emax) 2
    (by simpa using integer_representable_2p prec emax 1 (by omega))
  have hm := Bmult_correct mult_nan m f (BofZ 2)
  rw [A, B, C, show decide ((2 : Int) < 0) = false from rfl, Bool.xor_false,
    Bool.and_true] at hm
  by_cases FIN : f.is_finite = true
  · have hp := Bplus_correct plus_nan m f f FIN FIN
    have EQ : f.B2R * ((2 : Int) : ℝ) = f.B2R + f.B2R := by push_cast; ring
    rw [← EQ] at hp
    split at hp
    · rename_i hcond
      rw [if_pos hcond] at hm
      have hfin : (Bmult mult_nan m f (BofZ 2)).is_finite = true := by rw [hm.2.1, FIN]
      refine B2R_Bsign_inj _ _ hp.2.1 hfin (hp.1.trans hm.1.symm) ?_
      rw [hp.2.2, hm.2.2 (is_finite_not_is_nan _ hfin)]
      have hR : Rcompare (f.B2R * ((2 : Int) : ℝ)) 0 = Rcompare f.B2R 0 := by
        have := Rcompare_mult_r (z := ((2 : Int) : ℝ)) (by norm_num) f.B2R 0
        rwa [zero_mul] at this
      rw [hR]
      clear hp hm A B C EQ hcond hfin hR
      cases f with
      | B754_infinity s => exact Bool.noConfusion FIN
      | B754_nan s pl hp => exact Bool.noConfusion FIN
      | B754_zero s =>
        rw [B2R_zero, Rcompare_Eq rfl]
        cases m <;> simp [Bsign]
      | B754_finite s mf e hb =>
        rw [B2R_finite]
        cases s
        · rw [Rcompare_F2R_cond_Zopp_false]; rfl
        · rw [Rcompare_F2R_cond_Zopp_true]; rfl
    · rename_i hcond
      rw [if_neg hcond] at hm
      exact B2SF_inj_of_not_nan _ _ (not_nan_of_B2SF_overflow _ _ _ hp.1) (hp.1.trans hm.symm)
  · cases f with
    | B754_zero s => exact absurd rfl FIN
    | B754_finite s mf e hb => exact absurd rfl FIN
    | B754_infinity s =>
      -- `BofZ 2` is a finite positive float
      revert A B C
      generalize BofZ (prec := prec) (emax := emax) 2 = g
      intro A B C
      cases g with
      | B754_infinity s2 => exact Bool.noConfusion B
      | B754_nan s2 pl hp => exact Bool.noConfusion B
      | B754_zero s2 =>
        exfalso
        rw [B2R_zero] at A
        norm_num at A
      | B754_finite s2 m2 e2 h2 =>
        have hs2 : s2 = false := C
        subst hs2
        cases s <;> rfl
    | B754_nan s pl hp =>
      unfold Bplus Bmult
      rw [NAN _ _ rfl B]
      show SF2B _ (SFadd prec emax m .S754_nan .S754_nan) = SF2B _ (SFmul prec emax m .S754_nan _)
      rw [SFadd_nan_l, SFmul_nan_l]

/-- `IEEE754_extra.Bdiv_mult_inverse` (IEEE754_extra.v:1037): a division by
    an exact power of two is a multiplication by its inverse. -/
theorem Bdiv_mult_inverse [PrecGt0 prec] [PrecLtEmax prec emax]
    (div_nan mult_nan : BinaryFloat prec emax → BinaryFloat prec emax →
      { x : BinaryFloat prec emax // x.is_nan = true })
    (m : Mode) (x y z : BinaryFloat prec emax)
    (NAN : ∀ x y z : BinaryFloat prec emax,
      x.is_nan = true → y.is_finite = true → z.is_finite = true → div_nan x y = mult_nan x z)
    (h : Bexact_inverse y = some z) :
    Bdiv div_nan m x y = Bmult mult_nan m x z := by
  obtain ⟨A, B, C, D, E⟩ := Bexact_inverse_correct y z h
  have hm := Bmult_correct mult_nan m x z
  have hd := Bdiv_correct div_nan m x y D
  rw [div_eq_mul_inv, ← C, ← E] at hd
  by_cases FINX : x.is_finite = true
  · split at hd
    · rename_i hcond
      rw [if_pos hcond] at hm
      have hfd : (Bdiv div_nan m x y).is_finite = true := by rw [hd.2.1]; exact FINX
      have hfm : (Bmult mult_nan m x z).is_finite = true := by
        rw [hm.2.1, FINX, is_finite_strict_finite z B]; rfl
      refine B2R_Bsign_inj _ _ hfd hfm (hd.1.trans hm.1.symm) ?_
      rw [hd.2.2 (is_finite_not_is_nan _ hfd), hm.2.2 (is_finite_not_is_nan _ hfm)]
    · rename_i hcond
      rw [if_neg hcond] at hm
      exact B2SF_inj_of_not_nan _ _ (not_nan_of_B2SF_overflow _ _ _ hd) (hd.trans hm.symm)
  · clear hm hd
    cases y with
    | B754_zero _ => exact Bool.noConfusion A
    | B754_infinity _ => exact Bool.noConfusion A
    | B754_nan _ _ _ => exact Bool.noConfusion A
    | B754_finite sy my ey hy =>
      cases z with
      | B754_zero _ => exact Bool.noConfusion B
      | B754_infinity _ => exact Bool.noConfusion B
      | B754_nan _ _ _ => exact Bool.noConfusion B
      | B754_finite sz mz ez hz =>
        have hs : sz = sy := E
        cases x with
        | B754_zero _ => exact absurd rfl FINX
        | B754_finite _ _ _ _ => exact absurd rfl FINX
        | B754_infinity sx => subst hs; rfl
        | B754_nan sx pl hp =>
          unfold Bdiv Bmult
          rw [NAN (B754_nan sx pl hp) (B754_finite sy my ey hy) (B754_finite sz mz ez hz)
            rfl rfl rfl]
          show SF2B _ (SFdiv prec emax m .S754_nan _) = SF2B _ (SFmul prec emax m .S754_nan _)
          rw [SFdiv_nan_l, SFmul_nan_l]

end BinaryFloat

/-! ## Change of format and comparison — IEEE754_extra.v:1430 -/

namespace BinaryFloat

/-- Lean-only: `Bcompare` of a NaN (left) is `none`. -/
private theorem Bcompare_nan_l {prec emax : Nat} (x y : BinaryFloat prec emax)
    (h : x.is_nan = true) : Bcompare x y = none := by
  cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h

/-- Lean-only: `Bcompare` of a NaN (right) is `none`. -/
private theorem Bcompare_nan_r {prec emax : Nat} (x y : BinaryFloat prec emax)
    (h : y.is_nan = true) : Bcompare x y = none := by
  cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h

/-- Lean-only: widening a finite nonzero float yields a `B754_finite` of the
    same sign (the constructor-level reading of `Bconv_widen_exact`). -/
private theorem Bconv_widen_finite_shape {prec1 emax1 prec2 emax2 : Nat}
    [PrecGt0 prec1] [PrecGt0 prec2] [PrecLtEmax prec2 emax2]
    (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2)
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (s : Bool) (mf : Pos) (e : Int) (hb) :
    ∃ m' e' h', Bconv conv_nan m (B754_finite s mf e hb : BinaryFloat prec1 emax1)
      = B754_finite s m' e' h' := by
  obtain ⟨A, B, C⟩ := Bconv_widen_exact hprec hemax conv_nan m (B754_finite s mf e hb) rfl
  have hne : (B754_finite s mf e hb : BinaryFloat prec1 emax1).B2R ≠ 0 := by
    rw [B2R_finite]
    apply F2R_neq_0
    have := Pos.toNat_pos mf
    cases s <;> simp [cond_Zopp] <;> omega
  revert A B C
  generalize Bconv conv_nan m (B754_finite s mf e hb) = g
  intro A B C
  cases g with
  | B754_infinity _ => exact Bool.noConfusion B
  | B754_nan _ _ _ => exact Bool.noConfusion B
  | B754_zero _ => exact absurd A.symm (by rw [B2R_zero]; exact hne)
  | B754_finite s' m' e' h' =>
    have hs : s' = s := C
    subst hs
    exact ⟨m', e', h', rfl⟩

/-- `IEEE754_extra.Bcompare_Bconv_widen` (IEEE754_extra.v:1430). -/
theorem Bcompare_Bconv_widen {prec1 emax1 prec2 emax2 : Nat}
    [PrecGt0 prec1] [PrecGt0 prec2] [PrecLtEmax prec2 emax2]
    (hprec : prec1 ≤ prec2) (hemax : emax1 ≤ emax2)
    (conv_nan : BinaryFloat prec1 emax1 → { x : BinaryFloat prec2 emax2 // x.is_nan = true })
    (m : Mode) (x y : BinaryFloat prec1 emax1) :
    Bcompare (Bconv conv_nan m x) (Bconv conv_nan m y) = Bcompare x y := by
  by_cases hfin : x.is_finite = true ∧ y.is_finite = true
  · obtain ⟨hx, hy⟩ := hfin
    obtain ⟨A, B, C⟩ := Bconv_widen_exact hprec hemax conv_nan m x hx
    obtain ⟨D, E, F⟩ := Bconv_widen_exact hprec hemax conv_nan m y hy
    rw [Bcompare_correct _ _ B E, Bcompare_correct x y hx hy, A, D]
  · have key := Bconv_widen_finite_shape hprec hemax conv_nan m
    cases x with
    | B754_nan sx plx hpx =>
      rw [Bcompare_nan_l (Bconv conv_nan m (B754_nan sx plx hpx)) _
        (by simp only [Bconv]; exact is_nan_build_nan _), Bcompare_nan_l _ _ rfl]
    | B754_infinity sx =>
      cases y with
      | B754_nan sy ply hpy =>
        rw [Bcompare_nan_r _ (Bconv conv_nan m (B754_nan sy ply hpy))
          (by simp only [Bconv]; exact is_nan_build_nan _), Bcompare_nan_r _ _ rfl]
      | B754_infinity sy => rfl
      | B754_zero sy => rfl
      | B754_finite sy my ey hy =>
        obtain ⟨m', e', h', hg⟩ := key sy my ey hy
        rw [hg]
        rfl
    | B754_zero sx =>
      cases y with
      | B754_nan sy ply hpy =>
        rw [Bcompare_nan_r _ (Bconv conv_nan m (B754_nan sy ply hpy))
          (by simp only [Bconv]; exact is_nan_build_nan _), Bcompare_nan_r _ _ rfl]
      | B754_infinity sy => rfl
      | B754_zero sy => exact absurd ⟨rfl, rfl⟩ hfin
      | B754_finite sy my ey hy => exact absurd ⟨rfl, rfl⟩ hfin
    | B754_finite sx mx ex hx =>
      cases y with
      | B754_nan sy ply hpy =>
        rw [Bcompare_nan_r _ (Bconv conv_nan m (B754_nan sy ply hpy))
          (by simp only [Bconv]; exact is_nan_build_nan _), Bcompare_nan_r _ _ rfl]
      | B754_infinity sy =>
        obtain ⟨m', e', h', hg⟩ := key sx mx ex hx
        rw [hg]
        rfl
      | B754_zero sy => exact absurd ⟨rfl, rfl⟩ hfin
      | B754_finite sy my ey hy => exact absurd ⟨rfl, rfl⟩ hfin

end BinaryFloat

end

end LCC.Flocq
