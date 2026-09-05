/-
  LCC — Lean C Compiler
  Port of the `ulp`/`succ`/`pred` lemmas of Flocq `Core/FLX.v` and
  `Core/FLT.v` (Flocq 4.2.2) that could not live in LCC/Flocq/Reals/FLT.lean:
  `ulp`, `succ`, `pred` and `pred_pos` are defined in LCC/Flocq/Reals/Ulp.lean,
  which imports FLT.lean, so these corollaries sit here, above both.

  Sources of truth:
  - /home/degen2/lcc/flocq/Core/FLX.v (`ulp_FLX_le` … `pred_FLX_exact_shift`,
    lines 276-350)
  - /home/degen2/lcc/flocq/Core/FLT.v (`ulp_FLT_le` … `pred_FLT_exact_shift`,
    lines 324-432)

  Coverage: all 11 Coq declarations — `ulp_FLX_le`, `ulp_FLX_ge`,
  `ulp_FLX_exact_shift`, `succ_FLX_exact_shift`, `pred_FLX_exact_shift`,
  `ulp_FLT_le`, `ulp_FLT_gt`, `ulp_FLT_exact_shift`,
  `succ_FLT_exact_shift_pos`, `succ_FLT_exact_shift`, `pred_FLT_exact_shift`.
  Together with Ulp.lean's `Ulp_FIX_FLX_FLT` appendix and Round_NE.lean's
  `exists_NE_*`, this completes FIX.v/FLX.v/FLT.v.

  Conventions:
  - Coq section variables (`beta`, `emin`, `prec`) are explicit arguments;
    `Prec_gt_0 prec` is an instance-implicit, present only where the proof
    needs it (`ulp_FLX_0`/`ulp_FLT_0` at `x = 0`).
  - The two Coq `succ_*_exact_shift` proofs share their negative-`x` half
    (a `pred_pos` computation); it is factored into the Lean-only helper
    `pred_pos_exact_shift_of_ulp` below.
-/

import LCC.Flocq.Reals.Ulp

namespace LCC.Flocq

noncomputable section

/-! ## Shared helper (Lean-only) -/

/-- Lean-only helper (the negative-`x` branch of Coq `FLX.succ_FLX_exact_shift`
    and `FLT.succ_FLT_exact_shift`, which are textually identical): for
    `0 < y`, `pred_pos` commutes with scaling by `bpow e` as soon as the
    exponent function shifts by `e` at `mag y - 1` and `ulp` commutes with
    the scaling. -/
theorem pred_pos_exact_shift_of_ulp (beta : Radix) (fexp : Int → Int)
    (y : ℝ) (e : Int) (hy : 0 < y)
    (hfexp : fexp (mag beta y + e - 1) = fexp (mag beta y - 1) + e)
    (hulp : ulp beta fexp (y * bpow beta e) = ulp beta fexp y * bpow beta e) :
    pred_pos beta fexp (y * bpow beta e) = pred_pos beta fexp y * bpow beta e := by
  have he := bpow_gt_0 beta e
  unfold pred_pos
  rw [mag_mult_bpow beta y e hy.ne']
  have hb : bpow beta (mag beta y + e - 1) =
      bpow beta (mag beta y - 1) * bpow beta e := by
    rw [← bpow_plus]
    congr 1
    ring
  rw [hb, hfexp, bpow_plus]
  by_cases hy1 : y = bpow beta (mag beta y - 1)
  · have h1 : y * bpow beta e = bpow beta (mag beta y - 1) * bpow beta e := by
      rw [← hy1]
    rw [if_pos h1, if_pos hy1]
    ring
  · have h2 : y * bpow beta e ≠ bpow beta (mag beta y - 1) * bpow beta e :=
      fun h => hy1 (mul_right_cancel₀ he.ne' h)
    rw [if_neg h2, if_neg hy1, hulp]
    ring

/-! ## FLX — Coq `FLX.v` -/

section FLX_ulp

variable (beta : Radix) (prec : Int)

/-- Coq `FLX.ulp_FLX_le`. -/
theorem ulp_FLX_le [Prec_gt_0 prec] (x : ℝ) :
    ulp beta (FLX_exp prec) x ≤ |x| * bpow beta (1 - prec) := by
  by_cases hx : x = 0
  · rw [hx, ulp_FLX_0 beta prec, abs_zero, zero_mul]
  · rw [ulp_neq_0 beta _ x hx]
    unfold cexp FLX_exp
    rw [show mag beta x - prec = (mag beta x - 1) + (1 - prec) by ring, bpow_plus]
    exact mul_le_mul_of_nonneg_right (bpow_mag_le beta x hx) (bpow_ge_0 beta _)

/-- Coq `FLX.ulp_FLX_ge`. -/
theorem ulp_FLX_ge [Prec_gt_0 prec] (x : ℝ) :
    |x| * bpow beta (-prec) ≤ ulp beta (FLX_exp prec) x := by
  by_cases hx : x = 0
  · rw [hx, ulp_FLX_0 beta prec, abs_zero, zero_mul]
  · rw [ulp_neq_0 beta _ x hx]
    unfold cexp FLX_exp
    rw [sub_eq_add_neg, bpow_plus]
    exact mul_le_mul_of_nonneg_right (bpow_mag_gt beta x).le (bpow_ge_0 beta _)

/-- Coq `FLX.ulp_FLX_exact_shift`. -/
theorem ulp_FLX_exact_shift [Prec_gt_0 prec] (x : ℝ) (e : Int) :
    ulp beta (FLX_exp prec) (x * bpow beta e) =
      ulp beta (FLX_exp prec) x * bpow beta e := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, ulp_FLX_0 beta prec, zero_mul]
  · have hxe : x * bpow beta e ≠ 0 := mul_ne_zero hx (bpow_gt_0 beta e).ne'
    rw [ulp_neq_0 beta _ _ hxe, ulp_neq_0 beta _ x hx, ← bpow_plus]
    congr 1
    unfold cexp FLX_exp
    rw [mag_mult_bpow beta x e hx]
    ring

/-- Coq `FLX.succ_FLX_exact_shift`. -/
theorem succ_FLX_exact_shift [Prec_gt_0 prec] (x : ℝ) (e : Int) :
    succ beta (FLX_exp prec) (x * bpow beta e) =
      succ beta (FLX_exp prec) x * bpow beta e := by
  have he := bpow_gt_0 beta e
  rcases le_or_gt 0 x with Px | Nx
  · rw [succ_eq_pos beta _ _ (mul_nonneg Px he.le), succ_eq_pos beta _ x Px,
        add_mul, ulp_FLX_exact_shift beta prec x e]
  · have h1 : ¬ 0 ≤ x * bpow beta e := not_le.mpr (mul_neg_of_neg_of_pos Nx he)
    have h2 : ¬ 0 ≤ x := not_le.mpr Nx
    unfold succ
    rw [if_neg h1, if_neg h2,
        show -(x * bpow beta e) = (-x) * bpow beta e by ring,
        neg_mul (pred_pos beta (FLX_exp prec) (-x)) (bpow beta e), neg_inj]
    exact pred_pos_exact_shift_of_ulp beta _ (-x) e (neg_pos.mpr Nx)
      (by unfold FLX_exp; ring) (ulp_FLX_exact_shift beta prec (-x) e)

/-- Coq `FLX.pred_FLX_exact_shift`. -/
theorem pred_FLX_exact_shift [Prec_gt_0 prec] (x : ℝ) (e : Int) :
    pred beta (FLX_exp prec) (x * bpow beta e) =
      pred beta (FLX_exp prec) x * bpow beta e := by
  unfold pred
  rw [show -(x * bpow beta e) = (-x) * bpow beta e by ring,
      succ_FLX_exact_shift beta prec (-x) e]
  ring

end FLX_ulp

/-! ## FLT — Coq `FLT.v` -/

section FLT_ulp

variable (beta : Radix) (emin prec : Int)

/-- Coq `FLT.ulp_FLT_le`. -/
theorem ulp_FLT_le (x : ℝ) (hx : bpow beta (emin + prec - 1) ≤ |x|) :
    ulp beta (FLT_exp emin prec) x ≤ |x| * bpow beta (1 - prec) := by
  have Zx : x ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hx
    exact absurd hx (not_le.mpr (bpow_gt_0 beta _))
  rw [ulp_neq_0 beta _ x Zx, cexp_FLT_FLX beta emin prec x hx]
  unfold cexp FLX_exp
  rw [show mag beta x - prec = (mag beta x - 1) + (1 - prec) by ring, bpow_plus]
  exact mul_le_mul_of_nonneg_right (bpow_mag_le beta x Zx) (bpow_ge_0 beta _)

/-- Coq `FLT.ulp_FLT_gt`. -/
theorem ulp_FLT_gt [Prec_gt_0 prec] (x : ℝ) :
    |x| * bpow beta (-prec) < ulp beta (FLT_exp emin prec) x := by
  by_cases hx : x = 0
  · rw [hx, abs_zero, zero_mul, ulp_FLT_0 beta emin prec]
    exact bpow_gt_0 beta _
  · rw [ulp_neq_0 beta _ x hx]
    unfold cexp FLT_exp
    calc |x| * bpow beta (-prec)
        < bpow beta (mag beta x) * bpow beta (-prec) :=
          mul_lt_mul_of_pos_right (bpow_mag_gt beta x) (bpow_gt_0 beta _)
      _ = bpow beta (mag beta x - prec) := by
          rw [← bpow_plus, sub_eq_add_neg]
      _ ≤ bpow beta (max (mag beta x - prec) emin) := bpow_le beta (le_max_left _ _)

/-- Coq `FLT.ulp_FLT_exact_shift`. -/
theorem ulp_FLT_exact_shift (x : ℝ) (e : Int) (hx : x ≠ 0)
    (hm : emin + prec ≤ mag beta x) (he : emin + prec - mag beta x ≤ e) :
    ulp beta (FLT_exp emin prec) (x * bpow beta e) =
      ulp beta (FLT_exp emin prec) x * bpow beta e := by
  have hxe : x * bpow beta e ≠ 0 := mul_ne_zero hx (bpow_gt_0 beta e).ne'
  rw [ulp_neq_0 beta _ _ hxe, ulp_neq_0 beta _ x hx, ← bpow_plus]
  congr 1
  unfold cexp FLT_exp
  rw [mag_mult_bpow beta x e hx]
  omega

/-- Coq `FLT.succ_FLT_exact_shift_pos`. -/
theorem succ_FLT_exact_shift_pos (x : ℝ) (e : Int) (hx : 0 < x)
    (hm : emin + prec ≤ mag beta x) (he : emin + prec - mag beta x ≤ e) :
    succ beta (FLT_exp emin prec) (x * bpow beta e) =
      succ beta (FLT_exp emin prec) x * bpow beta e := by
  have hb := bpow_gt_0 beta e
  rw [succ_eq_pos beta _ _ (mul_nonneg hx.le hb.le), succ_eq_pos beta _ x hx.le,
      add_mul, ulp_FLT_exact_shift beta emin prec x e hx.ne' hm he]

/-- Coq `FLT.succ_FLT_exact_shift`. -/
theorem succ_FLT_exact_shift (x : ℝ) (e : Int) (hx : x ≠ 0)
    (hm : emin + prec + 1 ≤ mag beta x) (he : emin + prec - mag beta x + 1 ≤ e) :
    succ beta (FLT_exp emin prec) (x * bpow beta e) =
      succ beta (FLT_exp emin prec) x * bpow beta e := by
  have hb := bpow_gt_0 beta e
  rcases lt_or_gt_of_ne hx with Nx | Px
  · have h1 : ¬ 0 ≤ x * bpow beta e := not_le.mpr (mul_neg_of_neg_of_pos Nx hb)
    have h2 : ¬ 0 ≤ x := not_le.mpr Nx
    have hmo : mag beta (-x) = mag beta x := mag_opp beta x
    unfold succ
    rw [if_neg h1, if_neg h2,
        show -(x * bpow beta e) = (-x) * bpow beta e by ring,
        neg_mul (pred_pos beta (FLT_exp emin prec) (-x)) (bpow beta e), neg_inj]
    exact pred_pos_exact_shift_of_ulp beta _ (-x) e (neg_pos.mpr Nx)
      (by unfold FLT_exp; rw [hmo]; omega)
      (ulp_FLT_exact_shift beta emin prec (-x) e (neg_ne_zero.mpr hx)
        (by rw [hmo]; omega) (by rw [hmo]; omega))
  · exact succ_FLT_exact_shift_pos beta emin prec x e Px (by omega) (by omega)

/-- Coq `FLT.pred_FLT_exact_shift`. -/
theorem pred_FLT_exact_shift (x : ℝ) (e : Int) (hx : x ≠ 0)
    (hm : emin + prec + 1 ≤ mag beta x) (he : emin + prec - mag beta x + 1 ≤ e) :
    pred beta (FLT_exp emin prec) (x * bpow beta e) =
      pred beta (FLT_exp emin prec) x * bpow beta e := by
  have hmo : mag beta (-x) = mag beta x := mag_opp beta x
  unfold pred
  rw [show -(x * bpow beta e) = (-x) * bpow beta e by ring,
      succ_FLT_exact_shift beta emin prec (-x) e (neg_ne_zero.mpr hx)
        (by rw [hmo]; omega) (by rw [hmo]; omega)]
  ring

end FLT_ulp

end

end LCC.Flocq
