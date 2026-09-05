/-
  LCC — Lean C Compiler
  Port of Flocq `Core/FLX.v` + `Core/FLT.v` (Flocq 4.2.2), plus the minimal
  slice of `Core/FIX.v` that the FLT↔FIX underflow theorems need:
  fixed-precision (`FLX`), gradual-underflow (`FLT`), and fixed-point (`FIX`)
  format exponent functions, their `Valid_exp`/`Monotone_exp` instances, and
  the format equivalences / inclusions between them.

  Sources of truth:
  - /home/degen2/lcc/flocq/Core/FIX.v (subset)
  - /home/degen2/lcc/flocq/Core/FLX.v
  - /home/degen2/lcc/flocq/Core/FLT.v

  Conventions:
  - Coq `Inductive FLT_format`-style one-constructor predicates become
    existentials over `FlocqFloat beta`.
  - Coq section variables (`beta`, `emin`, `prec`) are explicit arguments;
    `Prec_gt_0` stays a class, used as an instance-implicit.

  Coverage (see docs/progress/Flocq-Reals-markers.md).  Everything in
  FIX.v/FLX.v/FLT.v that does not mention `ulp`/`succ`/`pred`/
  `negligible_exp`/`Exists_NE` is here.  The rest cannot live in this file
  (those notions are defined in LCC/Flocq/Reals/Ulp.lean and Round_NE.lean,
  which import this file):
  - ported in Ulp.lean (section `Ulp_FIX_FLX_FLT`): `ulp_FIX` (FIX.v:85),
    `negligible_exp_FLX` (FLX.v:210), `ulp_FLX_0` (:234), `ulp_FLX_1` (:240),
    `succ_FLX_1` (:246), `negligible_exp_FLT` (FLT.v:262), `ulp_FLT_0`
    (:282), `ulp_FLT_small` (:305), `ulp_FLT_pred_pos` (:436);
  - ported in Round_NE.lean: `exists_NE_FIX` (FIX.v:97), `exists_NE_FLX`
    (FLX.v:364), `exists_NE_FLT` (FLT.v:159);
  - TODO(flocq-reals): NOT ported anywhere yet — `ulp_FLX_le` (FLX.v:276),
    `ulp_FLX_ge` (:291), `ulp_FLX_exact_shift` (:305),
    `succ_FLX_exact_shift` (:320), `pred_FLX_exact_shift` (:344),
    `ulp_FLT_le` (FLT.v:324), `ulp_FLT_gt` (:349), `ulp_FLT_exact_shift`
    (:366), `succ_FLT_exact_shift_pos` (:381), `succ_FLT_exact_shift` (:394),
    `pred_FLT_exact_shift` (:419).  Nothing in Flocq's IEEE754/ layer nor in
    CompCert's lib/ uses them (they serve Flocq's Prop/ error-analysis
    files); their home is Ulp.lean's `Ulp_FIX_FLX_FLT` appendix, add them
    there on demand (all proofs are short given `ulp_neq_0`/`succ_eq_pos`/
    `mag_mult_bpow`).
-/

import LCC.Flocq.Reals.Generic_fmt

namespace LCC.Flocq

noncomputable section

/-- Coq `FLX.Prec_gt_0`. -/
class Prec_gt_0 (prec : Int) : Prop where
  prec_gt_0 : 0 < prec

export Prec_gt_0 (prec_gt_0)

/-! ## Fixed-point format — Coq `FIX.v` (subset) -/

section RND_FIX

variable (beta : Radix) (emin : Int)

/-- Coq `FIX.FIX_format`. -/
def FIX_format (x : ℝ) : Prop :=
  ∃ f : FlocqFloat beta, x = F2R f ∧ f.Fexp = emin

/-- Coq `FIX.FIX_exp`. -/
def FIX_exp (_e : Int) : Int := emin

/-- Coq `FIX.FIX_exp_valid`. -/
instance FIX_exp_valid : Valid_exp (FIX_exp emin) where
  valid_exp k := by
    unfold FIX_exp
    exact ⟨fun h => by omega, fun _ => ⟨le_refl _, fun _ _ => rfl⟩⟩

/-- Coq `FIX.FIX_exp_monotone`. -/
instance FIX_exp_monotone : Monotone_exp (FIX_exp emin) where
  monotone_exp _ _ _ := le_refl _

/-- Coq `FIX.generic_format_FIX`. -/
theorem generic_format_FIX (x : ℝ) (h : FIX_format beta emin x) :
    generic_format beta (FIX_exp emin) x := by
  obtain ⟨⟨xm, xe⟩, h1, h2⟩ := h
  rw [h1]
  apply generic_format_canonical
  unfold canonical cexp FIX_exp
  exact h2

/-- Coq `FIX.FIX_format_generic`. -/
theorem FIX_format_generic (x : ℝ) (h : generic_format beta (FIX_exp emin) x) :
    FIX_format beta emin x :=
  ⟨⟨Ztrunc (scaled_mantissa beta (FIX_exp emin) x),
    cexp beta (FIX_exp emin) x⟩, h, rfl⟩

/-- Coq `FIX.FIX_format_satisfies_any`. -/
theorem FIX_format_satisfies_any : satisfies_any (FIX_format beta emin) :=
  satisfies_any_eq _ _
    (fun x => ⟨FIX_format_generic beta emin x, generic_format_FIX beta emin x⟩)
    (generic_format_satisfies_any beta (FIX_exp emin))

end RND_FIX

/-- Coq `FIX.round_FIX_IZR`: with `FIX_exp 0` every rounding function fixes
    the integer part, `round (FIX_exp 0) f x = f x`.  Coq states it for
    `radix2` only; it holds for every radix and is stated so here
    (`round_FIX_IZR radix2` is Coq's). -/
theorem round_FIX_IZR (beta : Radix) (f : ℝ → Int) (x : ℝ) :
    round beta (FIX_exp 0) f x = ((f x : Int) : ℝ) := by
  unfold round F2R scaled_mantissa cexp FIX_exp
  simp only [neg_zero, bpow, zpow_zero, mul_one]

/-! ## Fixed-precision format (no underflow) — Coq `FLX.v` -/

section RND_FLX

variable (beta : Radix) (prec : Int)

/-- Coq `FLX.FLX_format`. -/
def FLX_format (x : ℝ) : Prop :=
  ∃ f : FlocqFloat beta, x = F2R f ∧ |f.Fnum| < Zpower beta.val prec

/-- Coq `FLX.FLX_exp`. -/
def FLX_exp (e : Int) : Int := e - prec

/-- Coq `FLX.FLX_exp_valid`. -/
instance FLX_exp_valid [Prec_gt_0 prec] : Valid_exp (FLX_exp prec) where
  valid_exp k := by
    have hp := Prec_gt_0.prec_gt_0 (prec := prec)
    unfold FLX_exp
    exact ⟨fun h => by omega, fun h => ⟨by omega, fun l hl => by omega⟩⟩

/-- Coq `FLX.FLX_exp_monotone`. -/
instance FLX_exp_monotone : Monotone_exp (FLX_exp prec) where
  monotone_exp ex ey h := by unfold FLX_exp; omega

/-- Helper (Coq inlines it in `FLX_format_generic` and
    `FLXN_format_generic`): the canonical FLX mantissa is `< beta ^ prec`. -/
theorem FLX_mantissa_bound [Prec_gt_0 prec] (x : ℝ)
    (h : generic_format beta (FLX_exp prec) x) :
    |Ztrunc (scaled_mantissa beta (FLX_exp prec) x)| < Zpower beta.val prec := by
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  have h1 := scaled_mantissa_lt_bpow beta (FLX_exp prec) x
  have h2 : mag beta x - cexp beta (FLX_exp prec) x = prec := by
    unfold cexp FLX_exp
    ring
  rw [h2] at h1
  have h3 : |((Ztrunc (scaled_mantissa beta (FLX_exp prec) x) : Int) : ℝ)| <
      bpow beta prec := by
    rw [← scaled_mantissa_generic beta (FLX_exp prec) x h]
    exact h1
  rw [← IZR_Zpower beta (by omega : (0:Int) ≤ prec)] at h3
  exact_mod_cast h3

/-- Coq `FLX.FLX_format_generic`. -/
theorem FLX_format_generic [Prec_gt_0 prec] (x : ℝ)
    (h : generic_format beta (FLX_exp prec) x) : FLX_format beta prec x :=
  ⟨⟨Ztrunc (scaled_mantissa beta (FLX_exp prec) x),
    cexp beta (FLX_exp prec) x⟩, h, FLX_mantissa_bound beta prec x h⟩

/-- Coq `FLX.generic_format_FLX`. -/
theorem generic_format_FLX (x : ℝ) (h : FLX_format beta prec x) :
    generic_format beta (FLX_exp prec) x := by
  obtain ⟨⟨mx, ex⟩, h1, h2⟩ := h
  rw [h1]
  apply generic_format_F2R
  intro hmx
  unfold cexp FLX_exp
  rw [mag_F2R beta mx ex hmx]
  have h3 := mag_le_Zpower beta mx prec hmx h2
  linarith

/-- Coq `FLX.FLX_format_satisfies_any`. -/
theorem FLX_format_satisfies_any [Prec_gt_0 prec] :
    satisfies_any (FLX_format beta prec) :=
  satisfies_any_eq _ _
    (fun x => ⟨FLX_format_generic beta prec x, generic_format_FLX beta prec x⟩)
    (generic_format_satisfies_any beta (FLX_exp prec))

/-- Coq `FLX.FIX_format_FLX`. -/
theorem FIX_format_FLX (x : ℝ) (e : Int)
    (hx : bpow beta (e - 1) ≤ |x| ∧ |x| ≤ bpow beta e)
    (h : FLX_format beta prec x) : FIX_format beta (e - prec) x := by
  obtain ⟨⟨xm, xe⟩, h1, h2⟩ := h
  refine ⟨⟨xm * Zpower beta.val (xe - e + prec), e - prec⟩, ?_, rfl⟩
  rw [h1]
  apply F2R_prec_normalize beta xm xe e prec h2
  rw [← h1]
  exact hx.1

/-- Coq `FLX.FLX_format_FIX`. -/
theorem FLX_format_FIX [Prec_gt_0 prec] (x : ℝ) (e : Int)
    (hx : bpow beta (e - 1) ≤ |x| ∧ |x| ≤ bpow beta e)
    (h : FIX_format beta (e - prec) x) : FLX_format beta prec x := by
  apply FLX_format_generic
  apply generic_inclusion beta (FIX_exp (e - prec)) (FLX_exp prec) e ?_ x hx
    (generic_format_FIX beta (e - prec) x h)
  unfold FIX_exp FLX_exp
  omega

/-- Coq `FLX.FLXN_format` (unbounded format with normal mantissas). -/
def FLXN_format (x : ℝ) : Prop :=
  ∃ f : FlocqFloat beta, x = F2R f ∧
    (x ≠ 0 → Zpower beta.val (prec - 1) ≤ |f.Fnum| ∧
      |f.Fnum| < Zpower beta.val prec)

/-- Coq `FLX.generic_format_FLXN`. -/
theorem generic_format_FLXN (x : ℝ) (h : FLXN_format beta prec x) :
    generic_format beta (FLX_exp prec) x := by
  obtain ⟨⟨mx, ex⟩, h1, h2⟩ := h
  by_cases hx0 : x = 0
  · rw [hx0]
    exact generic_format_0 beta (FLX_exp prec)
  · exact generic_format_FLX beta prec x ⟨⟨mx, ex⟩, h1, (h2 hx0).2⟩

/-- Coq `FLX.FLXN_format_generic`. -/
theorem FLXN_format_generic [Prec_gt_0 prec] (x : ℝ)
    (h : generic_format beta (FLX_exp prec) x) : FLXN_format beta prec x := by
  refine ⟨⟨Ztrunc (scaled_mantissa beta (FLX_exp prec) x),
    cexp beta (FLX_exp prec) x⟩, h, fun hx0 => ?_⟩
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  refine ⟨?_, FLX_mantissa_bound beta prec x h⟩
  apply Ztrunc_lub
  rw [← scaled_mantissa_abs beta (FLX_exp prec) x]
  unfold scaled_mantissa
  rw [cexp_abs]
  rw [IZR_Zpower beta (by omega : (0:Int) ≤ prec - 1)]
  have h1 : bpow beta (mag beta x - 1) ≤ |x| := bpow_mag_le beta x hx0
  have h2 : bpow beta (prec - 1) =
      bpow beta (mag beta x - 1) *
        bpow beta (-(cexp beta (FLX_exp prec) x)) := by
    rw [← bpow_plus]
    congr 1
    unfold cexp FLX_exp
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (bpow_ge_0 beta _)

/-- Coq `FLX.FLXN_format_satisfies_any`. -/
theorem FLXN_format_satisfies_any [Prec_gt_0 prec] :
    satisfies_any (FLXN_format beta prec) :=
  satisfies_any_eq _ _
    (fun x => ⟨FLXN_format_generic beta prec x, generic_format_FLXN beta prec x⟩)
    (generic_format_satisfies_any beta (FLX_exp prec))

/-- Coq `FLX.generic_format_FLX_1`. -/
theorem generic_format_FLX_1 [Prec_gt_0 prec] :
    generic_format beta (FLX_exp prec) 1 := by
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  have h := generic_format_bpow' beta (FLX_exp prec) 0
    (by unfold FLX_exp; omega)
  rwa [show bpow beta 0 = 1 from zpow_zero _] at h

/-- Coq `FLX.eq_0_round_0_FLX` (proved directly through
    `exp_small_round_0`; the Coq proof detours through `negligible_exp`). -/
theorem eq_0_round_0_FLX [Prec_gt_0 prec] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) (h : round beta (FLX_exp prec) rnd x = 0) : x = 0 := by
  by_contra hx0
  have h1 := bpow_mag_le beta x hx0
  have h2 := bpow_mag_gt beta x
  have h3 := exp_small_round_0 beta (FLX_exp prec) rnd x (mag beta x) ⟨h1, h2⟩ h
  unfold FLX_exp at h3
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  omega

/-- Coq `FLX.gt_0_round_gt_0_FLX`. -/
theorem gt_0_round_gt_0_FLX [Prec_gt_0 prec] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) (hx : 0 < x) : 0 < round beta (FLX_exp prec) rnd x := by
  have K : 0 ≤ round beta (FLX_exp prec) rnd x :=
    round_ge_0 beta (FLX_exp prec) rnd x hx.le
  rcases lt_or_eq_of_le K with h | h
  · exact h
  · exact absurd (eq_0_round_0_FLX beta prec rnd x h.symm) (ne_of_gt hx)

end RND_FLX

/-! ## Floating-point format with gradual underflow — Coq `FLT.v` -/

section RND_FLT

variable (beta : Radix) (emin prec : Int)

/-- Coq `FLT.FLT_format`. -/
def FLT_format (x : ℝ) : Prop :=
  ∃ f : FlocqFloat beta, x = F2R f ∧ |f.Fnum| < Zpower beta.val prec ∧
    emin ≤ f.Fexp

/-- Coq `FLT.FLT_exp`. -/
def FLT_exp (e : Int) : Int := max (e - prec) emin

/-- Coq `FLT.FLT_exp_valid`. -/
instance FLT_exp_valid [Prec_gt_0 prec] : Valid_exp (FLT_exp emin prec) where
  valid_exp k := by
    have hp := Prec_gt_0.prec_gt_0 (prec := prec)
    unfold FLT_exp
    exact ⟨fun h => by omega, fun h => ⟨by omega, fun l hl => by omega⟩⟩

/-- Coq `FLT.FLT_exp_monotone`. -/
instance FLT_exp_monotone : Monotone_exp (FLT_exp emin prec) where
  monotone_exp ex ey h := by unfold FLT_exp; omega

/-- Coq `FLT.generic_format_FLT`. -/
theorem generic_format_FLT (x : ℝ) (h : FLT_format beta emin prec x) :
    generic_format beta (FLT_exp emin prec) x := by
  obtain ⟨⟨mx, ex⟩, hx, hm, he⟩ := h
  rw [hx]
  apply generic_format_F2R
  intro hmx
  unfold cexp FLT_exp
  rw [mag_F2R beta mx ex hmx]
  have h2 := mag_le_Zpower beta mx prec hmx hm
  simp only [max_le_iff]
  constructor
  · linarith
  · exact he

/-- Coq `FLT.FLT_format_generic`. -/
theorem FLT_format_generic [Prec_gt_0 prec] (x : ℝ)
    (h : generic_format beta (FLT_exp emin prec) x) :
    FLT_format beta emin prec x := by
  refine ⟨⟨Ztrunc (scaled_mantissa beta (FLT_exp emin prec) x),
    cexp beta (FLT_exp emin prec) x⟩, h, ?_, ?_⟩
  · have hp := Prec_gt_0.prec_gt_0 (prec := prec)
    have h1 := scaled_mantissa_lt_bpow beta (FLT_exp emin prec) x
    have h2 : bpow beta (mag beta x - cexp beta (FLT_exp emin prec) x) ≤
        bpow beta prec := by
      apply bpow_le
      unfold cexp FLT_exp
      omega
    have h3 : |((Ztrunc (scaled_mantissa beta (FLT_exp emin prec) x) : Int) : ℝ)|
        < bpow beta prec := by
      rw [← scaled_mantissa_generic beta (FLT_exp emin prec) x h]
      exact lt_of_lt_of_le h1 h2
    rw [← IZR_Zpower beta (by omega : (0:Int) ≤ prec)] at h3
    exact_mod_cast h3
  · unfold cexp FLT_exp
    exact le_max_right _ _

/-- Coq `FLT.generic_format_FLT_bpow`. -/
theorem generic_format_FLT_bpow [Prec_gt_0 prec] (e : Int) (he : emin ≤ e) :
    generic_format beta (FLT_exp emin prec) (bpow beta e) := by
  apply generic_format_bpow
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  unfold FLT_exp
  omega

/-- Coq `FLT.FLT_format_bpow`. -/
theorem FLT_format_bpow [Prec_gt_0 prec] (e : Int) (he : emin ≤ e) :
    FLT_format beta emin prec (bpow beta e) :=
  FLT_format_generic beta emin prec _ (generic_format_FLT_bpow beta emin prec e he)

/-- Coq `FLT.FLT_format_satisfies_any`. -/
theorem FLT_format_satisfies_any [Prec_gt_0 prec] :
    satisfies_any (FLT_format beta emin prec) :=
  satisfies_any_eq _ _
    (fun x => ⟨FLT_format_generic beta emin prec x,
      generic_format_FLT beta emin prec x⟩)
    (generic_format_satisfies_any beta (FLT_exp emin prec))

/-- Coq `FLT.generic_format_FLT_1`. -/
theorem generic_format_FLT_1 [Prec_gt_0 prec] (he : emin ≤ 0) :
    generic_format beta (FLT_exp emin prec) 1 := by
  have h := generic_format_FLT_bpow beta emin prec 0 he
  rwa [show bpow beta 0 = 1 from zpow_zero _] at h

/-! ### Links between FLT and FLX -/

/-- Coq `FLT.cexp_FLT_FLX`. -/
theorem cexp_FLT_FLX (x : ℝ) (hx : bpow beta (emin + prec - 1) ≤ |x|) :
    cexp beta (FLT_exp emin prec) x = cexp beta (FLX_exp prec) x := by
  unfold cexp FLT_exp FLX_exp
  apply max_eq_left
  have h1 : emin + prec - 1 < mag beta x := mag_gt_bpow beta x _ hx
  omega

/-- Coq `FLT.generic_format_FLT_FLX`. -/
theorem generic_format_FLT_FLX (x : ℝ)
    (hx : bpow beta (emin + prec - 1) ≤ |x|)
    (h : generic_format beta (FLX_exp prec) x) :
    generic_format beta (FLT_exp emin prec) x := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact generic_format_0 beta (FLT_exp emin prec)
  · unfold generic_format scaled_mantissa
    rw [cexp_FLT_FLX beta emin prec x hx]
    exact h

/-- Coq `FLT.generic_format_FLX_FLT`. -/
theorem generic_format_FLX_FLT (x : ℝ)
    (h : generic_format beta (FLT_exp emin prec) x) :
    generic_format beta (FLX_exp prec) x := by
  rw [h]
  apply generic_format_F2R
  intro _
  rw [← h]
  unfold cexp FLX_exp FLT_exp
  exact le_max_left _ _

/-- Coq `FLT.round_FLT_FLX`. -/
theorem round_FLT_FLX (rnd : ℝ → Int) (x : ℝ)
    (hx : bpow beta (emin + prec - 1) ≤ |x|) :
    round beta (FLT_exp emin prec) rnd x = round beta (FLX_exp prec) rnd x := by
  unfold round scaled_mantissa
  rw [cexp_FLT_FLX beta emin prec x hx]

/-! ### Links between FLT and FIX (underflow) -/

/-- Coq `FLT.cexp_FLT_FIX`. -/
theorem cexp_FLT_FIX (x : ℝ) (hx0 : x ≠ 0)
    (hx : |x| < bpow beta (emin + prec)) :
    cexp beta (FLT_exp emin prec) x = cexp beta (FIX_exp emin) x := by
  unfold cexp FLT_exp FIX_exp
  apply max_eq_right
  have h1 : mag beta x ≤ emin + prec := mag_le_bpow beta x _ hx0 hx
  omega

/-- Coq `FLT.generic_format_FIX_FLT`. -/
theorem generic_format_FIX_FLT (x : ℝ)
    (h : generic_format beta (FLT_exp emin prec) x) :
    generic_format beta (FIX_exp emin) x := by
  rw [h]
  apply generic_format_F2R
  intro _
  rw [← h]
  unfold cexp FIX_exp FLT_exp
  exact le_max_right _ _

/-- Coq `FLT.generic_format_FLT_FIX`. -/
theorem generic_format_FLT_FIX [Prec_gt_0 prec] (x : ℝ)
    (hx : |x| ≤ bpow beta (emin + prec))
    (h : generic_format beta (FIX_exp emin) x) :
    generic_format beta (FLT_exp emin prec) x := by
  apply generic_inclusion_le beta (FIX_exp emin) (FLT_exp emin prec)
    (emin + prec) ?_ x hx h
  intro e he
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  unfold FIX_exp FLT_exp
  omega

end RND_FLT

end

end LCC.Flocq
