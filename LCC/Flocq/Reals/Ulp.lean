/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Ulp.v` (Flocq 4.2.2): unit in the last place (`ulp`),
  the `negligible_exp` machinery giving `ulp 0`, the successor/predecessor
  functions `succ`/`pred`/`pred_pos`, and the rounding-error bounds
  (`error_lt_ulp`, `error_le_half_ulp`, …).

  Source of truth: /home/degen2/lcc/flocq/Core/Ulp.v

  Conventions (see docs/progress/Flocq-Reals-substrate.md):
  - Coq section variables `beta`/`fexp` are explicit leading arguments; the
    Coq context `Valid_exp fexp` (and `Monotone_exp`/`Exp_not_FTZ` where Coq
    takes them) are Lean instance-implicits, present exactly on the lemmas
    whose proofs need them.
  - Coq builds `negligible_exp` with the `LPO_Z` choice gadget; Lean uses
    classical choice (`Exists.choose`) directly.  `Ulp.Z_le_dec_aux` is
    dropped (decidability is classical in Lean).
  - The file imports LCC.Flocq.Reals.FLT (not just Generic_fmt) so that the
    FLX/FLT/FIX `ulp` corollaries deferred from that file can live in the
    appendix section at the end (Coq keeps them in FLX.v/FLT.v/FIX.v).
-/

import LCC.Flocq.Reals.FLT

namespace LCC.Flocq

noncomputable section

section Fcore_ulp

variable (beta : Radix) (fexp : Int → Int)

/-! ## The minimal exponent, when it exists — Coq `Ulp.negligible_exp` -/

open Classical in
/-- Coq `Ulp.negligible_exp`: `some n` with `n ≤ fexp n` when such an `n`
    exists (FIX/FLT-like formats), `none` otherwise (FLX-like formats). -/
def negligible_exp : Option Int :=
  if h : ∃ n : Int, n ≤ fexp n then some h.choose else none

/-- Coq `Ulp.negligible_exp_prop`. -/
inductive negligible_exp_prop : Option Int → Prop where
  | negligible_None : (∀ n, fexp n < n) → negligible_exp_prop none
  | negligible_Some : ∀ n, n ≤ fexp n → negligible_exp_prop (some n)

/-- Coq `Ulp.negligible_exp_spec`. -/
theorem negligible_exp_spec : negligible_exp_prop fexp (negligible_exp fexp) := by
  unfold negligible_exp
  by_cases h : ∃ n : Int, n ≤ fexp n
  · rw [dif_pos h]
    exact negligible_exp_prop.negligible_Some _ h.choose_spec
  · rw [dif_neg h]
    push_neg at h
    exact negligible_exp_prop.negligible_None h

/-- Coq `Ulp.negligible_exp_spec'`. -/
theorem negligible_exp_spec' :
    (negligible_exp fexp = none ∧ ∀ n, fexp n < n) ∨
      ∃ n, negligible_exp fexp = some n ∧ n ≤ fexp n := by
  unfold negligible_exp
  by_cases h : ∃ n : Int, n ≤ fexp n
  · exact Or.inr ⟨h.choose, dif_pos h, h.choose_spec⟩
  · left
    push_neg at h
    exact ⟨dif_neg (by push_neg; exact h), h⟩

/-- Helper (Lean-only; Coq destructs `negligible_exp_spec` inline): the
    witness property of a `some` result. -/
theorem negligible_exp_some {n : Int} (h : negligible_exp fexp = some n) :
    n ≤ fexp n := by
  have hs := negligible_exp_spec fexp
  rw [h] at hs
  cases hs with
  | negligible_Some _ hn => exact hn

/-- Helper (Lean-only; Coq destructs `negligible_exp_spec` inline): a `none`
    result means every exponent is "large". -/
theorem negligible_exp_none (h : negligible_exp fexp = none) :
    ∀ n, fexp n < n := by
  have hs := negligible_exp_spec fexp
  rw [h] at hs
  cases hs with
  | negligible_None hn => exact hn

/-- Coq `Ulp.fexp_negligible_exp_eq`. -/
theorem fexp_negligible_exp_eq [Valid_exp fexp] (n m : Int)
    (hn : n ≤ fexp n) (hm : m ≤ fexp m) : fexp n = fexp m := by
  rcases le_or_gt n m with h | h
  · exact ((Valid_exp.valid_exp (fexp := fexp) m).2 hm).2 n (by omega)
  · exact (((Valid_exp.valid_exp (fexp := fexp) n).2 hn).2 m (by omega)).symm

/-! ## Definition and basic properties of ulp — Coq `Ulp.ulp`

    `ulp 0` is `0` when there is no minimal exponent (FLX) and
    `bpow (fexp n)` when some `n ≤ fexp n` exists (FIX/FLT). -/

open Classical in
/-- Coq `Ulp.ulp`. -/
def ulp (x : ℝ) : ℝ :=
  if x = 0 then
    match negligible_exp fexp with
    | some n => bpow beta (fexp n)
    | none => 0
  else bpow beta (cexp beta fexp x)

/-- Coq `Ulp.ulp_neq_0`. -/
theorem ulp_neq_0 (x : ℝ) (hx : x ≠ 0) :
    ulp beta fexp x = bpow beta (cexp beta fexp x) := if_neg hx

/-- Helper (Lean-only; Coq unfolds `ulp` at `0` inline): `ulp 0` in the
    `some` case. -/
theorem ulp_0_some {n : Int} (h : negligible_exp fexp = some n) :
    ulp beta fexp 0 = bpow beta (fexp n) := by
  unfold ulp
  rw [if_pos rfl, h]

/-- Helper (Lean-only; Coq unfolds `ulp` at `0` inline): `ulp 0` in the
    `none` case. -/
theorem ulp_0_none (h : negligible_exp fexp = none) :
    ulp beta fexp 0 = 0 := by
  unfold ulp
  rw [if_pos rfl, h]

/-- Coq `Ulp.ulp_opp`. -/
theorem ulp_opp (x : ℝ) : ulp beta fexp (-x) = ulp beta fexp x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  · rw [ulp_neq_0 beta fexp _ (neg_ne_zero.mpr hx), ulp_neq_0 beta fexp x hx,
        cexp_opp]

/-- Coq `Ulp.ulp_abs`. -/
theorem ulp_abs (x : ℝ) : ulp beta fexp |x| = ulp beta fexp x := by
  by_cases hx : x = 0
  · rw [hx, abs_zero]
  · rw [ulp_neq_0 beta fexp _ (abs_ne_zero.mpr hx), ulp_neq_0 beta fexp x hx,
        cexp_abs]

/-- Coq `Ulp.ulp_ge_0`. -/
theorem ulp_ge_0 (x : ℝ) : 0 ≤ ulp beta fexp x := by
  by_cases hx : x = 0
  · rw [hx]
    cases hne : negligible_exp fexp with
    | some n => rw [ulp_0_some beta fexp hne]; exact bpow_ge_0 beta _
    | none => rw [ulp_0_none beta fexp hne]
  · rw [ulp_neq_0 beta fexp x hx]
    exact bpow_ge_0 beta _

/-- Coq `Ulp.ulp_le_id`. -/
theorem ulp_le_id (x : ℝ) (hx : 0 < x) (fx : generic_format beta fexp x) :
    ulp beta fexp x ≤ x := by
  rw [ulp_neq_0 beta fexp x hx.ne']
  set m := Ztrunc (scaled_mantissa beta fexp x) with hm
  set c := cexp beta fexp x with hc
  have hxe : x = ((m : Int) : ℝ) * bpow beta c := fx
  have hm0 : 0 < m := gt_0_F2R beta m c (by rw [show F2R (⟨m, c⟩ : FlocqFloat beta) = x from hxe.symm]; exact hx)
  calc bpow beta c = (1 : ℝ) * bpow beta c := (one_mul _).symm
  _ ≤ ((m : Int) : ℝ) * bpow beta c := by
      apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta c)
      exact_mod_cast hm0
  _ = x := hxe.symm

/-- Coq `Ulp.ulp_le_abs`. -/
theorem ulp_le_abs (x : ℝ) (hx : x ≠ 0) (fx : generic_format beta fexp x) :
    ulp beta fexp x ≤ |x| := by
  rw [← ulp_abs beta fexp x]
  exact ulp_le_id beta fexp _ (abs_pos.mpr hx) (generic_format_abs beta fexp x fx)

/-- Coq `Ulp.round_UP_DN_ulp`. -/
theorem round_UP_DN_ulp (x : ℝ) (hx : ¬ generic_format beta fexp x) :
    round beta fexp Zceil x = round beta fexp Zfloor x + ulp beta fexp x := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ generic_format_0 beta fexp)
  rw [ulp_neq_0 beta fexp x hx0]
  have hne : ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) ≠
      scaled_mantissa beta fexp x := by
    intro h
    apply hx
    show x = F2R (⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩ :
      FlocqFloat beta)
    have h1 : Ztrunc (scaled_mantissa beta fexp x) =
        Zfloor (scaled_mantissa beta fexp x) := by
      rw [← h, Ztrunc_IZR, Zfloor_IZR]
    rw [h1]
    show x = ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) *
      bpow beta (cexp beta fexp x)
    rw [h]
    exact (scaled_mantissa_mult_bpow beta fexp x).symm
  unfold round
  rw [Zceil_floor_neq hne]
  unfold F2R
  push_cast
  ring

/-- Coq `Ulp.ulp_canonical`. -/
theorem ulp_canonical (m e : Int) (hm : m ≠ 0)
    (hc : canonical beta fexp (⟨m, e⟩ : FlocqFloat beta)) :
    ulp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) = bpow beta e := by
  rw [ulp_neq_0 beta fexp _ (F2R_neq_0 beta _ hm)]
  unfold canonical at hc
  simp only at hc
  rw [← hc]

/-- Coq `Ulp.ulp_bpow`. -/
theorem ulp_bpow (e : Int) :
    ulp beta fexp (bpow beta e) = bpow beta (fexp (e + 1)) := by
  rw [ulp_neq_0 beta fexp _ (bpow_gt_0 beta e).ne']
  unfold cexp
  rw [mag_bpow]

/-- Coq `Ulp.generic_format_ulp_0`. -/
theorem generic_format_ulp_0 [Valid_exp fexp] :
    generic_format beta fexp (ulp beta fexp 0) := by
  cases hne : negligible_exp fexp with
  | none =>
    rw [ulp_0_none beta fexp hne]
    exact generic_format_0 beta fexp
  | some n =>
    rw [ulp_0_some beta fexp hne]
    exact generic_format_bpow beta fexp _
      ((Valid_exp.valid_exp (fexp := fexp) n).2 (negligible_exp_some fexp hne)).1

/-- Coq `Ulp.generic_format_bpow_ge_ulp_0`. -/
theorem generic_format_bpow_ge_ulp_0 [Valid_exp fexp] (e : Int)
    (h : ulp beta fexp 0 ≤ bpow beta e) :
    generic_format beta fexp (bpow beta e) := by
  apply generic_format_bpow
  cases hne : negligible_exp fexp with
  | none =>
    have := negligible_exp_none fexp hne (e + 1)
    omega
  | some n =>
    have hn := negligible_exp_some fexp hne
    rw [ulp_0_some beta fexp hne] at h
    have hfe : fexp n ≤ e := le_bpow beta h
    by_contra hc
    push_neg at hc
    have heq : fexp (e + 1) = fexp n :=
      fexp_negligible_exp_eq fexp (e + 1) n (by omega) hn
    omega

/-- Coq `Ulp.generic_format_ulp`
    (`Exp_not_FTZ → ∀ x, F (ulp x)`; the hypothesis is an instance here). -/
theorem generic_format_ulp [Valid_exp fexp] [Exp_not_FTZ fexp] (x : ℝ) :
    generic_format beta fexp (ulp beta fexp x) := by
  by_cases hx : x = 0
  · rw [hx]
    exact generic_format_ulp_0 beta fexp
  · rw [ulp_neq_0 beta fexp x hx]
    exact generic_format_bpow beta fexp _ (Exp_not_FTZ.exp_not_FTZ (fexp := fexp) _)

/-- Coq `Ulp.not_FTZ_generic_format_ulp`. -/
theorem not_FTZ_generic_format_ulp
    (h : ∀ x : ℝ, generic_format beta fexp (ulp beta fexp x)) :
    Exp_not_FTZ fexp := by
  constructor
  intro e
  have h1 := h (bpow beta (e - 1))
  rw [ulp_bpow, show e - 1 + 1 = e by ring] at h1
  exact generic_format_bpow_inv' beta fexp _ h1

/-- Coq `Ulp.ulp_ge_ulp_0`
    (`Exp_not_FTZ → ∀ x, ulp 0 ≤ ulp x`; the hypothesis is an instance). -/
theorem ulp_ge_ulp_0 [Valid_exp fexp] [Exp_not_FTZ fexp] (x : ℝ) :
    ulp beta fexp 0 ≤ ulp beta fexp x := by
  by_cases hx : x = 0
  · rw [hx]
  · cases hne : negligible_exp fexp with
    | none =>
      rw [ulp_0_none beta fexp hne]
      exact ulp_ge_0 beta fexp x
    | some n =>
      have hn := negligible_exp_some fexp hne
      rw [ulp_0_some beta fexp hne, ulp_neq_0 beta fexp x hx]
      apply bpow_le
      unfold cexp
      set l := mag beta x with hl
      rcases le_or_gt l (fexp l) with hle | hlt
      · exact le_of_eq (fexp_negligible_exp_eq fexp n l hn hle)
      · by_contra K
        push_neg at K
        have h1 : fexp (fexp l + 1) = fexp n :=
          ((Valid_exp.valid_exp (fexp := fexp) n).2 hn).2 _ (by omega)
        have h2 : fexp (fexp l + 1) ≤ fexp l :=
          Exp_not_FTZ.exp_not_FTZ (fexp := fexp) l
        omega

/-- Coq `Ulp.not_FTZ_ulp_ge_ulp_0`. -/
theorem not_FTZ_ulp_ge_ulp_0 [Valid_exp fexp]
    (h : ∀ x : ℝ, ulp beta fexp 0 ≤ ulp beta fexp x) : Exp_not_FTZ fexp := by
  constructor
  intro e
  apply generic_format_bpow_inv' beta fexp
  apply generic_format_bpow_ge_ulp_0
  have h1 := h (bpow beta (e - 1))
  rwa [ulp_bpow, show e - 1 + 1 = e by ring] at h1

/-- Coq `Ulp.ulp_le_pos`. -/
theorem ulp_le_pos [Valid_exp fexp] [Monotone_exp fexp] (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) : ulp beta fexp x ≤ ulp beta fexp y := by
  rcases hx.lt_or_eq with hx' | hx'
  · rw [ulp_neq_0 beta fexp x hx'.ne',
        ulp_neq_0 beta fexp y (lt_of_lt_of_le hx' hxy).ne']
    apply bpow_le
    exact Monotone_exp.monotone_exp (fexp := fexp) _ _ (mag_le beta x y hx' hxy)
  · rw [← hx']
    exact ulp_ge_ulp_0 beta fexp y

/-- Coq `Ulp.ulp_le`. -/
theorem ulp_le [Valid_exp fexp] [Monotone_exp fexp] (x y : ℝ)
    (hxy : |x| ≤ |y|) : ulp beta fexp x ≤ ulp beta fexp y := by
  rw [← ulp_abs beta fexp x, ← ulp_abs beta fexp y]
  exact ulp_le_pos beta fexp _ _ (abs_nonneg x) hxy

/-- Coq `Ulp.eq_0_round_0_negligible_exp`. -/
theorem eq_0_round_0_negligible_exp [Valid_exp fexp]
    (h : negligible_exp fexp = none) (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : round beta fexp rnd x = 0) : x = 0 := by
  by_contra hx0
  have hall := negligible_exp_none fexp h
  have hgf : generic_format beta fexp (bpow beta (mag beta x - 1)) := by
    apply generic_format_bpow
    have := hall (mag beta x - 1 + 1)
    omega
  have h1 : bpow beta (mag beta x - 1) ≤ |round beta fexp rnd x| :=
    abs_round_ge_generic beta fexp rnd _ x hgf (bpow_mag_le beta x hx0)
  rw [hx, abs_zero] at h1
  exact absurd h1 (not_le.mpr (bpow_gt_0 beta _))

/-! ## Definition and properties of pred and succ — Coq `Ulp.pred_pos`,
    `Ulp.succ`, `Ulp.pred` -/

open Classical in
/-- Coq `Ulp.pred_pos`: predecessor of a positive number (crossing a power
    of the radix uses the smaller ulp below it). -/
def pred_pos (x : ℝ) : ℝ :=
  if x = bpow beta (mag beta x - 1) then
    x - bpow beta (fexp (mag beta x - 1))
  else
    x - ulp beta fexp x

open Classical in
/-- Coq `Ulp.succ`. -/
def succ (x : ℝ) : ℝ :=
  if 0 ≤ x then x + ulp beta fexp x else -(pred_pos beta fexp (-x))

/-- Coq `Ulp.pred`. -/
def pred (x : ℝ) : ℝ := -(succ beta fexp (-x))

/-- Coq `Ulp.pred_eq_pos`. -/
theorem pred_eq_pos (x : ℝ) (hx : 0 ≤ x) :
    pred beta fexp x = pred_pos beta fexp x := by
  unfold pred succ
  rcases hx.lt_or_eq with hx' | hx'
  · rw [if_neg (not_le.mpr (by linarith : -x < 0)), neg_neg x, neg_neg]
  · rw [← hx', neg_zero, if_pos (le_refl (0:ℝ))]
    unfold pred_pos
    rw [if_neg (ne_of_lt (bpow_gt_0 beta _))]
    ring

/-- Coq `Ulp.succ_eq_pos`. -/
theorem succ_eq_pos (x : ℝ) (hx : 0 ≤ x) :
    succ beta fexp x = x + ulp beta fexp x := by
  unfold succ
  rw [if_pos hx]

/-- Coq `Ulp.succ_opp`. -/
theorem succ_opp (x : ℝ) : succ beta fexp (-x) = -(pred beta fexp x) := by
  unfold pred
  rw [neg_neg]

/-- Coq `Ulp.pred_opp`. -/
theorem pred_opp (x : ℝ) : pred beta fexp (-x) = -(succ beta fexp x) := by
  unfold pred
  rw [neg_neg]

/-- Coq `Ulp.pred_bpow`. -/
theorem pred_bpow (e : Int) :
    pred beta fexp (bpow beta e) = bpow beta e - bpow beta (fexp e) := by
  rw [pred_eq_pos beta fexp _ (bpow_ge_0 beta e)]
  unfold pred_pos
  rw [mag_bpow, show e + 1 - 1 = e by ring, if_pos rfl]

/-! ## pred and succ are in the format — Coq `Ulp` -/

/-- Coq `Ulp.id_m_ulp_ge_bpow` (was `pred_ge_bpow`). -/
theorem id_m_ulp_ge_bpow (x : ℝ) (e : Int) (fx : generic_format beta fexp x)
    (hxu : x ≠ ulp beta fexp x) (hx : bpow beta e < x) :
    bpow beta e ≤ x - ulp beta fexp x := by
  have hx0 : 0 < x := lt_trans (bpow_gt_0 beta e) hx
  set c := cexp beta fexp x with hc
  set m := Ztrunc (scaled_mantissa beta fexp x) with hm
  have hxe : x = ((m : Int) : ℝ) * bpow beta c := fx
  have hm0 : 0 < m := gt_0_F2R beta m c (lt_of_lt_of_eq hx0 hxe)
  rcases lt_or_eq_of_le (by omega : 1 ≤ m) with h1 | h1
  · have hsub : x - ulp beta fexp x = F2R (⟨m - 1, c⟩ : FlocqFloat beta) := by
      rw [ulp_neq_0 beta fexp x hx0.ne', ← hc]
      show x - bpow beta c = ((m - 1 : Int) : ℝ) * bpow beta c
      rw [hxe]
      push_cast
      ring
    rw [hsub]
    exact bpow_le_F2R_m1 beta m c e h1 (lt_of_lt_of_eq hx hxe)
  · exfalso
    apply hxu
    rw [ulp_neq_0 beta fexp x hx0.ne', ← hc, hxe, ← h1]
    push_cast
    ring

/-- Coq `Ulp.id_p_ulp_le_bpow` (was `succ_le_bpow`). -/
theorem id_p_ulp_le_bpow (x : ℝ) (e : Int) (hx : 0 < x)
    (fx : generic_format beta fexp x) (hxe : x < bpow beta e) :
    x + ulp beta fexp x ≤ bpow beta e := by
  set c := cexp beta fexp x with hc
  set m := Ztrunc (scaled_mantissa beta fexp x) with hm
  have hxm : x = ((m : Int) : ℝ) * bpow beta c := fx
  have hm0 : 0 < m := gt_0_F2R beta m c (lt_of_lt_of_eq hx hxm)
  have hsum : x + ulp beta fexp x = F2R (⟨m + 1, c⟩ : FlocqFloat beta) := by
    rw [ulp_neq_0 beta fexp x hx.ne', ← hc]
    show x + bpow beta c = ((m + 1 : Int) : ℝ) * bpow beta c
    rw [hxm]
    push_cast
    ring
  rw [hsum]
  exact F2R_p1_le_bpow beta m c e hm0 (lt_of_eq_of_lt hxm.symm hxe)

/-- Helper (Lean-only; Coq inlines these bounds in `generic_format_pred_aux1`
    and `pred_pos_plus_ulp_aux1`): away from the power of the radix below it,
    `x - ulp x` keeps the magnitude of `x`. -/
theorem pred_pos_aux1_bounds [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxb : x ≠ bpow beta (mag beta x - 1)) :
    bpow beta (mag beta x - 1) ≤ x - ulp beta fexp x ∧
      mag beta (x - ulp beta fexp x) = mag beta x := by
  obtain ⟨Ex1, Ex2⟩ := mag_bounds_pos beta x hx
  have Ex1' : bpow beta (mag beta x - 1) < x := lt_of_le_of_ne Ex1 (Ne.symm hxb)
  have hxu : x ≠ ulp beta fexp x := by
    intro h
    rw [ulp_neq_0 beta fexp x hx.ne'] at h
    have h1 : mag beta x - 1 < cexp beta fexp x :=
      lt_bpow beta (by rw [← h]; exact Ex1')
    have h2 : cexp beta fexp x < mag beta x :=
      lt_bpow beta (by rw [← h]; exact Ex2)
    omega
  have hlow : bpow beta (mag beta x - 1) ≤ x - ulp beta fexp x :=
    id_m_ulp_ge_bpow beta fexp x _ fx hxu Ex1'
  refine ⟨hlow, mag_unique_pos beta _ _ ⟨hlow, ?_⟩⟩
  have := ulp_ge_0 beta fexp x
  linarith

/-- Coq `Ulp.generic_format_pred_aux1`. -/
theorem generic_format_pred_aux1 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxb : x ≠ bpow beta (mag beta x - 1)) :
    generic_format beta fexp (x - ulp beta fexp x) := by
  obtain ⟨_, hmag⟩ := pred_pos_aux1_bounds beta fexp x hx fx hxb
  set c := cexp beta fexp x with hc
  set m := Ztrunc (scaled_mantissa beta fexp x) with hm
  have hxe : x = ((m : Int) : ℝ) * bpow beta c := fx
  apply generic_format_F2R' beta fexp _ (⟨m - 1, c⟩ : FlocqFloat beta)
  · show ((m - 1 : Int) : ℝ) * bpow beta c = x - ulp beta fexp x
    rw [ulp_neq_0 beta fexp x hx.ne', ← hc, hxe]
    push_cast
    ring
  · intro _
    show cexp beta fexp (x - ulp beta fexp x) ≤ c
    unfold cexp
    rw [hmag, hc]
    unfold cexp
    exact le_refl _

/-- Helper (Lean-only; Coq inlines these bounds in `generic_format_pred_aux2`
    and `pred_pos_plus_ulp_aux2`): magnitude of `bpow (e-1) - bpow (fexp (e-1))`
    when the exponent gap is nonempty. -/
theorem mag_bpow_minus_bpow (e : Int) (hlt : fexp (e - 1) < e - 1) :
    mag beta (bpow beta (e - 1) - bpow beta (fexp (e - 1))) = e - 1 := by
  have h2 : (2:ℝ) * bpow beta (e - 2) ≤ bpow beta (e - 1) := by
    rw [show e - 1 = 1 + (e - 2) by ring, bpow_plus, bpow_1]
    apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta _)
    exact_mod_cast beta.prop
  have h3 : bpow beta (fexp (e - 1)) ≤ bpow beta (e - 2) := bpow_le beta (by omega)
  apply mag_unique_pos
  constructor
  · rw [show e - 1 - 1 = e - 2 by ring]
    linarith
  · linarith [bpow_gt_0 beta (fexp (e - 1))]

/-- Coq `Ulp.generic_format_pred_aux2`. -/
theorem generic_format_pred_aux2 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxe : x = bpow beta (mag beta x - 1)) :
    generic_format beta fexp (x - bpow beta (fexp (mag beta x - 1))) := by
  set e := mag beta x with he
  have hfe : fexp (e - 1) ≤ e - 1 := by
    apply generic_format_bpow_inv beta fexp
    rw [← hxe]
    exact fx
  rcases lt_or_eq_of_le hfe with hlt | heq
  · have hval : x - bpow beta (fexp (e - 1)) =
        F2R (⟨Zpower beta.val (e - 1 - fexp (e - 1)) - 1, fexp (e - 1)⟩ :
          FlocqFloat beta) := by
      show x - bpow beta (fexp (e - 1)) =
        ((Zpower beta.val (e - 1 - fexp (e - 1)) - 1 : Int) : ℝ) *
          bpow beta (fexp (e - 1))
      rw [hxe]
      push_cast
      rw [IZR_Zpower beta (by omega : (0:Int) ≤ e - 1 - fexp (e - 1)), sub_mul,
          ← bpow_plus, show e - 1 - fexp (e - 1) + fexp (e - 1) = e - 1 by ring]
      ring
    rw [hval]
    apply generic_format_F2R
    intro _
    rw [← hval]
    unfold cexp
    rw [hxe, mag_bpow_minus_bpow beta fexp e hlt]
  · have hz : x - bpow beta (fexp (e - 1)) = 0 := by
      rw [hxe, heq]
      ring
    rw [hz]
    exact generic_format_0 beta fexp

/-- Coq `Ulp.generic_format_succ_aux1`. -/
theorem generic_format_succ_aux1 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) :
    generic_format beta fexp (x + ulp beta fexp x) := by
  obtain ⟨Ex1, Ex2⟩ := mag_bounds_pos beta x hx
  have hfe : fexp (mag beta x) < mag beta x := by
    have := mag_generic_gt beta fexp x hx.ne' fx
    unfold cexp at this
    omega
  have hle : x + ulp beta fexp x ≤ bpow beta (mag beta x) :=
    id_p_ulp_le_bpow beta fexp x _ hx fx Ex2
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hmagS : mag beta (x + ulp beta fexp x) = mag beta x := by
      apply mag_unique_pos
      refine ⟨le_trans Ex1 ?_, hlt⟩
      linarith [ulp_ge_0 beta fexp x]
    set c := cexp beta fexp x with hc
    set m := Ztrunc (scaled_mantissa beta fexp x) with hm
    have hxe : x = ((m : Int) : ℝ) * bpow beta c := fx
    apply generic_format_F2R' beta fexp _ (⟨m + 1, c⟩ : FlocqFloat beta)
    · show ((m + 1 : Int) : ℝ) * bpow beta c = x + ulp beta fexp x
      rw [ulp_neq_0 beta fexp x hx.ne', ← hc, hxe]
      push_cast
      ring
    · intro _
      show cexp beta fexp (x + ulp beta fexp x) ≤ c
      unfold cexp
      rw [hmagS, hc]
      unfold cexp
      exact le_refl _
  · rw [heq]
    exact generic_format_bpow beta fexp _
      ((Valid_exp.valid_exp (fexp := fexp) _).1 hfe)

/-- Coq `Ulp.generic_format_pred_pos`. -/
theorem generic_format_pred_pos [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (hx : 0 < x) :
    generic_format beta fexp (pred_pos beta fexp x) := by
  unfold pred_pos
  by_cases h : x = bpow beta (mag beta x - 1)
  · rw [if_pos h]
    exact generic_format_pred_aux2 beta fexp x hx fx h
  · rw [if_neg h]
    exact generic_format_pred_aux1 beta fexp x hx fx h

/-- Coq `Ulp.generic_format_succ`. -/
theorem generic_format_succ [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) :
    generic_format beta fexp (succ beta fexp x) := by
  unfold succ
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    rcases hx.lt_or_eq with hx' | hx'
    · exact generic_format_succ_aux1 beta fexp x hx' fx
    · rw [← hx', zero_add]
      exact generic_format_ulp_0 beta fexp
  · rw [if_neg hx]
    push_neg at hx
    apply generic_format_opp
    exact generic_format_pred_pos beta fexp (-x)
      (generic_format_opp beta fexp x fx) (by linarith)

/-- Coq `Ulp.generic_format_pred`. -/
theorem generic_format_pred [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) :
    generic_format beta fexp (pred beta fexp x) := by
  unfold pred
  apply generic_format_opp
  exact generic_format_succ beta fexp (-x) (generic_format_opp beta fexp x fx)

/-- Coq `Ulp.pred_pos_lt_id`. -/
theorem pred_pos_lt_id (x : ℝ) (hx : x ≠ 0) : pred_pos beta fexp x < x := by
  unfold pred_pos
  split
  · linarith [bpow_gt_0 beta (fexp (mag beta x - 1))]
  · rw [ulp_neq_0 beta fexp x hx]
    linarith [bpow_gt_0 beta (cexp beta fexp x)]

/-- Coq `Ulp.succ_gt_id`. -/
theorem succ_gt_id (x : ℝ) (hx : x ≠ 0) : x < succ beta fexp x := by
  unfold succ
  by_cases h : 0 ≤ x
  · rw [if_pos h]
    have h1 : 0 < ulp beta fexp x := by
      rw [ulp_neq_0 beta fexp x hx]
      exact bpow_gt_0 beta _
    linarith
  · rw [if_neg h]
    have := pred_pos_lt_id beta fexp (-x) (neg_ne_zero.mpr hx)
    linarith

/-- Coq `Ulp.pred_lt_id`. -/
theorem pred_lt_id (x : ℝ) (hx : x ≠ 0) : pred beta fexp x < x := by
  unfold pred
  have := succ_gt_id beta fexp (-x) (neg_ne_zero.mpr hx)
  linarith

/-- Coq `Ulp.succ_ge_id`. -/
theorem succ_ge_id (x : ℝ) : x ≤ succ beta fexp x := by
  by_cases hx : x = 0
  · rw [hx, succ_eq_pos beta fexp 0 (le_refl 0)]
    linarith [ulp_ge_0 beta fexp 0]
  · exact (succ_gt_id beta fexp x hx).le

/-- Coq `Ulp.pred_le_id`. -/
theorem pred_le_id (x : ℝ) : pred beta fexp x ≤ x := by
  unfold pred
  have := succ_ge_id beta fexp (-x)
  linarith

/-- Coq `Ulp.pred_pos_ge_0`. -/
theorem pred_pos_ge_0 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) : 0 ≤ pred_pos beta fexp x := by
  unfold pred_pos
  set e := mag beta x with he
  by_cases h : x = bpow beta (e - 1)
  · rw [if_pos h]
    have hfe : fexp (e - 1) ≤ e - 1 := by
      apply generic_format_bpow_inv beta fexp
      rw [← h]
      exact fx
    have h1 := bpow_le beta hfe
    have h2 : bpow beta (fexp (e - 1)) ≤ x := by
      rw [h]
      exact h1
    linarith
  · rw [if_neg h]
    linarith [ulp_le_id beta fexp x hx fx]

/-- Coq `Ulp.pred_ge_0`. -/
theorem pred_ge_0 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) : 0 ≤ pred beta fexp x := by
  rw [pred_eq_pos beta fexp x hx.le]
  exact pred_pos_ge_0 beta fexp x hx fx

/-- Coq `Ulp.pred_pos_plus_ulp_aux1`. -/
theorem pred_pos_plus_ulp_aux1 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxb : x ≠ bpow beta (mag beta x - 1)) :
    (x - ulp beta fexp x) + ulp beta fexp (x - ulp beta fexp x) = x := by
  obtain ⟨hlow, hmag⟩ := pred_pos_aux1_bounds beta fexp x hx fx hxb
  have hne : x - ulp beta fexp x ≠ 0 := by
    have := bpow_gt_0 beta (mag beta x - 1)
    intro h
    rw [h] at hlow
    linarith
  have hulp : ulp beta fexp (x - ulp beta fexp x) = ulp beta fexp x := by
    rw [ulp_neq_0 beta fexp x hx.ne'] at hmag hne ⊢
    rw [ulp_neq_0 beta fexp _ hne]
    unfold cexp at hmag ⊢
    rw [hmag]
  rw [hulp]
  ring

/-- Coq `Ulp.pred_pos_plus_ulp_aux2`. -/
theorem pred_pos_plus_ulp_aux2 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxe : x = bpow beta (mag beta x - 1))
    (hnz : x - bpow beta (fexp (mag beta x - 1)) ≠ 0) :
    (x - bpow beta (fexp (mag beta x - 1))) +
      ulp beta fexp (x - bpow beta (fexp (mag beta x - 1))) = x := by
  set e := mag beta x with he
  have hfe : fexp (e - 1) ≤ e - 1 := by
    apply generic_format_bpow_inv beta fexp
    rw [← hxe]
    exact fx
  rcases lt_or_eq_of_le hfe with hlt | heq
  · have hulp : ulp beta fexp (x - bpow beta (fexp (e - 1))) =
        bpow beta (fexp (e - 1)) := by
      rw [ulp_neq_0 beta fexp _ hnz]
      unfold cexp
      rw [hxe, mag_bpow_minus_bpow beta fexp e hlt]
    rw [hulp]
    ring
  · exfalso
    apply hnz
    rw [hxe, heq]
    ring

/-- Coq `Ulp.pred_pos_plus_ulp_aux3`. -/
theorem pred_pos_plus_ulp_aux3 [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x)
    (hxe : x = bpow beta (mag beta x - 1))
    (hz : x - bpow beta (fexp (mag beta x - 1)) = 0) :
    ulp beta fexp 0 = x := by
  set e := mag beta x with he
  have h3 : x = bpow beta (fexp (e - 1)) := by linarith
  have h4 : fexp (e - 1) = e - 1 := bpow_inj beta (h3.symm.trans hxe)
  cases hne : negligible_exp fexp with
  | none =>
    exfalso
    have := negligible_exp_none fexp hne (e - 1)
    omega
  | some n =>
    rw [ulp_0_some beta fexp hne, h3]
    congr 1
    exact fexp_negligible_exp_eq fexp n (e - 1)
      (negligible_exp_some fexp hne) (by omega)

/-- Coq `Ulp.pred_pos_plus_ulp` (false for `x = 0` in FTZ). -/
theorem pred_pos_plus_ulp [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) :
    pred_pos beta fexp x + ulp beta fexp (pred_pos beta fexp x) = x := by
  unfold pred_pos
  by_cases h : x = bpow beta (mag beta x - 1)
  · rw [if_pos h]
    by_cases h1 : x - bpow beta (fexp (mag beta x - 1)) = 0
    · rw [h1, zero_add]
      exact pred_pos_plus_ulp_aux3 beta fexp x hx fx h h1
    · exact pred_pos_plus_ulp_aux2 beta fexp x hx fx h h1
  · rw [if_neg h]
    exact pred_pos_plus_ulp_aux1 beta fexp x hx fx h

/-- Coq `Ulp.pred_plus_ulp`. -/
theorem pred_plus_ulp [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) :
    pred beta fexp x + ulp beta fexp (pred beta fexp x) = x := by
  rw [pred_eq_pos beta fexp x hx.le]
  exact pred_pos_plus_ulp beta fexp x hx fx

/-! ## Rounding x plus a small epsilon — Coq `Ulp` -/

/-- Coq `Ulp.mag_plus_eps`. -/
theorem mag_plus_eps (x : ℝ) (hx : 0 < x) (fx : generic_format beta fexp x)
    (eps : ℝ) (heps : 0 ≤ eps ∧ eps < ulp beta fexp x) :
    mag beta (x + eps) = mag beta x := by
  obtain ⟨Ex1, Ex2⟩ := mag_bounds_pos beta x hx
  apply mag_unique_pos
  constructor
  · linarith
  · calc x + eps < x + ulp beta fexp x := by linarith [heps.2]
    _ ≤ bpow beta (mag beta x) := id_p_ulp_le_bpow beta fexp x _ hx fx Ex2

/-- Coq `Ulp.round_DN_plus_eps_pos`. -/
theorem round_DN_plus_eps_pos [Valid_exp fexp] (x : ℝ) (hx : 0 ≤ x)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 ≤ eps ∧ eps < ulp beta fexp x) :
    round beta fexp Zfloor (x + eps) = x := by
  rcases hx.lt_or_eq with hx' | hx'
  · set c := cexp beta fexp x with hc
    set m := Ztrunc (scaled_mantissa beta fexp x) with hm
    have hxe : x = ((m : Int) : ℝ) * bpow beta c := fx
    have hcS : cexp beta fexp (x + eps) = c := by
      rw [hc]
      unfold cexp
      rw [mag_plus_eps beta fexp x hx' fx eps heps]
    have hux : ulp beta fexp x = bpow beta c := by
      rw [ulp_neq_0 beta fexp x hx'.ne', ← hc]
    have hxm : x * bpow beta (-c) = ((m : Int) : ℝ) := by
      rw [hxe, mul_assoc, ← bpow_plus, show c + -c = 0 by ring,
          show bpow beta 0 = 1 from zpow_zero _, mul_one]
    have hb := bpow_gt_0 beta (-c)
    have hfl : Zfloor ((x + eps) * bpow beta (-c)) = m := by
      apply Zfloor_imp
      constructor
      · calc ((m : Int) : ℝ) = x * bpow beta (-c) := hxm.symm
        _ ≤ (x + eps) * bpow beta (-c) := by nlinarith [heps.1]
      · have h1 : (x + eps) * bpow beta (-c) <
            (x + ulp beta fexp x) * bpow beta (-c) := by
          apply mul_lt_mul_of_pos_right _ hb
          linarith [heps.2]
        have h2 : (x + ulp beta fexp x) * bpow beta (-c) = ((m : Int) : ℝ) + 1 := by
          rw [hux, add_mul, hxm, ← bpow_plus, show c + -c = 0 by ring,
              show bpow beta 0 = 1 from zpow_zero _]
        push_cast
        rw [← h2]
        exact h1
    show F2R (⟨Zfloor (scaled_mantissa beta fexp (x + eps)),
      cexp beta fexp (x + eps)⟩ : FlocqFloat beta) = x
    unfold scaled_mantissa
    rw [hcS, hfl]
    exact hxe.symm
  · rw [← hx'] at heps ⊢
    rw [zero_add]
    rcases heps.1.lt_or_eq with he' | he'
    · cases hne : negligible_exp fexp with
      | none =>
        exfalso
        rw [ulp_0_none beta fexp hne] at heps
        linarith [heps.2]
      | some n =>
        have hn := negligible_exp_some fexp hne
        rw [ulp_0_some beta fexp hne] at heps
        obtain ⟨E1, E2⟩ := mag_bounds_pos beta eps he'
        have h1 : mag beta eps - 1 < fexp n :=
          lt_bpow beta (lt_of_le_of_lt E1 heps.2)
        have heq : fexp (mag beta eps) = fexp n :=
          ((Valid_exp.valid_exp (fexp := fexp) n).2 hn).2 _ (by omega)
        exact round_DN_small_pos beta fexp eps (mag beta eps) ⟨E1, E2⟩ (by omega)
    · rw [← he']
      exact round_0 beta fexp Zfloor

/-- Coq `Ulp.round_UP_plus_eps_pos`. -/
theorem round_UP_plus_eps_pos [Valid_exp fexp] (x : ℝ) (hx : 0 ≤ x)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ ulp beta fexp x) :
    round beta fexp Zceil (x + eps) = x + ulp beta fexp x := by
  rcases hx.lt_or_eq with hx' | hx'
  · rcases lt_or_eq_of_le heps.2 with h2 | h2
    · have hnf : ¬ generic_format beta fexp (x + eps) := by
        intro Fs
        have hd := round_DN_plus_eps_pos beta fexp x hx'.le fx eps ⟨heps.1.le, h2⟩
        rw [round_generic beta fexp Zfloor _ Fs] at hd
        linarith [heps.1]
      rw [round_UP_DN_ulp beta fexp _ hnf,
          round_DN_plus_eps_pos beta fexp x hx'.le fx eps ⟨heps.1.le, h2⟩]
      congr 1
      rw [ulp_neq_0 beta fexp _ (by linarith [heps.1] : x + eps ≠ 0),
          ulp_neq_0 beta fexp x hx'.ne']
      unfold cexp
      rw [mag_plus_eps beta fexp x hx' fx eps ⟨heps.1.le, h2⟩]
    · rw [h2]
      exact round_generic beta fexp Zceil _
        (generic_format_succ_aux1 beta fexp x hx' fx)
  · rw [← hx'] at heps ⊢
    rw [zero_add, zero_add]
    rcases lt_or_eq_of_le heps.2 with h2 | h2
    · cases hne : negligible_exp fexp with
      | none =>
        exfalso
        rw [ulp_0_none beta fexp hne] at h2
        linarith [heps.1]
      | some n =>
        have hn := negligible_exp_some fexp hne
        rw [ulp_0_some beta fexp hne] at h2 ⊢
        obtain ⟨E1, E2⟩ := mag_bounds_pos beta eps heps.1
        have h1 : mag beta eps - 1 < fexp n :=
          lt_bpow beta (lt_of_le_of_lt E1 h2)
        have heq : fexp (mag beta eps) = fexp n :=
          ((Valid_exp.valid_exp (fexp := fexp) n).2 hn).2 _ (by omega)
        rw [round_UP_small_pos beta fexp eps (mag beta eps) ⟨E1, E2⟩ (by omega),
            heq]
    · rw [h2]
      exact round_generic beta fexp Zceil _ (generic_format_ulp_0 beta fexp)

/-- Coq `Ulp.round_UP_pred_plus_eps_pos`. -/
theorem round_UP_pred_plus_eps_pos [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ ulp beta fexp (pred beta fexp x)) :
    round beta fexp Zceil (pred beta fexp x + eps) = x := by
  rw [round_UP_plus_eps_pos beta fexp _ (pred_ge_0 beta fexp x hx fx)
      (generic_format_pred beta fexp x fx) eps heps]
  rw [pred_eq_pos beta fexp x hx.le]
  exact pred_pos_plus_ulp beta fexp x hx fx

/-- Coq `Ulp.round_DN_minus_eps_pos`. -/
theorem round_DN_minus_eps_pos [Valid_exp fexp] (x : ℝ) (hx : 0 < x)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ ulp beta fexp (pred beta fexp x)) :
    round beta fexp Zfloor (x - eps) = pred beta fexp x := by
  rw [pred_eq_pos beta fexp x hx.le] at heps ⊢
  have hplus := pred_pos_plus_ulp beta fexp x hx fx
  have hxe : x - eps = pred_pos beta fexp x +
      (ulp beta fexp (pred_pos beta fexp x) - eps) := by
    linarith
  rw [hxe]
  exact round_DN_plus_eps_pos beta fexp _ (pred_pos_ge_0 beta fexp x hx fx)
    (generic_format_pred_pos beta fexp x fx hx) _
    ⟨by linarith [heps.2], by linarith [heps.1]⟩

/-- Coq `Ulp.round_DN_plus_eps`. -/
theorem round_DN_plus_eps [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 ≤ eps ∧ eps < (if 0 ≤ x then ulp beta fexp x
      else ulp beta fexp (pred beta fexp (-x)))) :
    round beta fexp Zfloor (x + eps) = x := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx] at heps
    exact round_DN_plus_eps_pos beta fexp x hx fx eps heps
  · rw [if_neg hx] at heps
    push_neg at hx
    have hnx : 0 < -x := by linarith
    have fnx : generic_format beta fexp (-x) := generic_format_opp beta fexp x fx
    have key : round beta fexp Zceil (pred beta fexp (-x) +
        (ulp beta fexp (pred beta fexp (-x)) - eps)) = -x :=
      round_UP_pred_plus_eps_pos beta fexp (-x) hnx fnx _
        ⟨by linarith [heps.2], by linarith [heps.1]⟩
    have harg : pred beta fexp (-x) +
        (ulp beta fexp (pred beta fexp (-x)) - eps) = -(x + eps) := by
      rw [pred_eq_pos beta fexp _ hnx.le]
      have := pred_pos_plus_ulp beta fexp (-x) hnx fnx
      linarith
    rw [harg, round_UP_opp beta fexp (x + eps)] at key
    linarith

/-- Coq `Ulp.round_UP_plus_eps`. -/
theorem round_UP_plus_eps [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ (if 0 ≤ x then ulp beta fexp x
      else ulp beta fexp (pred beta fexp (-x)))) :
    round beta fexp Zceil (x + eps) = succ beta fexp x := by
  by_cases hx : 0 ≤ x
  · rw [if_pos hx] at heps
    rw [succ_eq_pos beta fexp x hx]
    exact round_UP_plus_eps_pos beta fexp x hx fx eps heps
  · rw [if_neg hx] at heps
    push_neg at hx
    have hnx : 0 < -x := by linarith
    have fnx := generic_format_opp beta fexp x fx
    have key : round beta fexp Zfloor (-x - eps) = pred beta fexp (-x) :=
      round_DN_minus_eps_pos beta fexp (-x) hnx fnx eps heps
    rw [show -x - eps = -(x + eps) by ring,
        round_DN_opp beta fexp (x + eps), pred_opp beta fexp x] at key
    linarith

/-- Coq `Ulp.le_pred_pos_lt`. -/
theorem le_pred_pos_lt [Valid_exp fexp] (x y : ℝ)
    (fx : generic_format beta fexp x) (fy : generic_format beta fexp y)
    (h : 0 ≤ x ∧ x < y) : x ≤ pred_pos beta fexp y := by
  have hy : 0 < y := lt_of_le_of_lt h.1 h.2
  rcases le_or_gt (ulp beta fexp (pred_pos beta fexp y)) (y - x) with h1 | h1
  · have hplus := pred_pos_plus_ulp beta fexp y hy fy
    linarith
  · have heq : round beta fexp Zfloor (y - (y - x)) = pred beta fexp y :=
      round_DN_minus_eps_pos beta fexp y hy fy (y - x)
        ⟨by linarith [h.2], by
          rw [pred_eq_pos beta fexp y hy.le]
          linarith⟩
    rw [show y - (y - x) = x by ring, round_generic beta fexp Zfloor x fx] at heq
    rw [← pred_eq_pos beta fexp y hy.le]
    exact le_of_eq heq

/-- Coq `Ulp.succ_le_lt_aux`. -/
theorem succ_le_lt_aux [Valid_exp fexp] (x y : ℝ)
    (fx : generic_format beta fexp x) (fy : generic_format beta fexp y)
    (hx : 0 ≤ x) (h : x < y) : succ beta fexp x ≤ y := by
  rw [succ_eq_pos beta fexp x hx]
  rcases le_or_gt (ulp beta fexp x) (y - x) with h1 | h1
  · linarith
  · exfalso
    have heq : round beta fexp Zfloor (x + (y - x)) = x :=
      round_DN_plus_eps_pos beta fexp x hx fx (y - x) ⟨by linarith, h1⟩
    rw [show x + (y - x) = y by ring, round_generic beta fexp Zfloor y fy] at heq
    linarith

/-- Coq `Ulp.succ_le_lt`. -/
theorem succ_le_lt [Valid_exp fexp] (x y : ℝ)
    (fx : generic_format beta fexp x) (fy : generic_format beta fexp y)
    (h : x < y) : succ beta fexp x ≤ y := by
  rcases le_or_gt 0 x with hx | hx
  · exact succ_le_lt_aux beta fexp x y fx fy hx h
  · unfold succ
    rw [if_neg (not_le.mpr hx)]
    rcases le_or_gt y 0 with hy | hy
    · have := le_pred_pos_lt beta fexp (-y) (-x)
        (generic_format_opp beta fexp y fy) (generic_format_opp beta fexp x fx)
        ⟨by linarith, by linarith⟩
      linarith
    · have h0 : 0 ≤ pred_pos beta fexp (-x) :=
        pred_pos_ge_0 beta fexp (-x) (by linarith)
          (generic_format_opp beta fexp x fx)
      linarith

/-- Coq `Ulp.pred_ge_gt`. -/
theorem pred_ge_gt [Valid_exp fexp] (x y : ℝ)
    (fx : generic_format beta fexp x) (fy : generic_format beta fexp y)
    (h : x < y) : x ≤ pred beta fexp y := by
  unfold pred
  have := succ_le_lt beta fexp (-y) (-x)
    (generic_format_opp beta fexp y fy) (generic_format_opp beta fexp x fx)
    (by linarith)
  linarith

/-- Coq `Ulp.succ_gt_ge`. -/
theorem succ_gt_ge (x y : ℝ) (hy : y ≠ 0) (hxy : x ≤ y) :
    x < succ beta fexp y :=
  lt_of_le_of_lt hxy (succ_gt_id beta fexp y hy)

/-- Coq `Ulp.pred_lt_le`. -/
theorem pred_lt_le (x y : ℝ) (hx : x ≠ 0) (hxy : x ≤ y) :
    pred beta fexp x < y :=
  lt_of_lt_of_le (pred_lt_id beta fexp x hx) hxy

/-- Coq `Ulp.succ_pred_pos`. -/
theorem succ_pred_pos [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (hx : 0 < x) :
    succ beta fexp (pred beta fexp x) = x := by
  rw [pred_eq_pos beta fexp x hx.le,
      succ_eq_pos beta fexp _ (pred_pos_ge_0 beta fexp x hx fx)]
  exact pred_pos_plus_ulp beta fexp x hx fx

/-- Coq `Ulp.pred_ulp_0`. -/
theorem pred_ulp_0 [Valid_exp fexp] : pred beta fexp (ulp beta fexp 0) = 0 := by
  rw [pred_eq_pos beta fexp _ (ulp_ge_0 beta fexp 0)]
  cases hne : negligible_exp fexp with
  | none =>
    rw [ulp_0_none beta fexp hne]
    unfold pred_pos
    rw [if_neg (ne_of_lt (bpow_gt_0 beta _)), ulp_0_none beta fexp hne]
    ring
  | some n =>
    have hn := negligible_exp_some fexp hne
    rw [ulp_0_some beta fexp hne]
    unfold pred_pos
    rw [mag_bpow, show fexp n + 1 - 1 = fexp n by ring, if_pos rfl]
    have hfix : fexp (fexp n) = fexp n :=
      ((Valid_exp.valid_exp (fexp := fexp) n).2 hn).2 _ (le_refl _)
    rw [hfix]
    ring

/-- Coq `Ulp.succ_0`. -/
theorem succ_0 : succ beta fexp 0 = ulp beta fexp 0 := by
  rw [succ_eq_pos beta fexp 0 (le_refl 0), zero_add]

/-- Coq `Ulp.pred_0`. -/
theorem pred_0 : pred beta fexp 0 = -(ulp beta fexp 0) := by
  rw [← succ_0 beta fexp]
  unfold pred
  rw [neg_zero]

/-- Coq `Ulp.pred_succ_pos`. -/
theorem pred_succ_pos [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (hx : 0 < x) :
    pred beta fexp (succ beta fexp x) = x := by
  have hs0 : succ beta fexp x ≠ 0 := by
    have := succ_ge_id beta fexp x
    intro h0
    rw [h0] at this
    linarith
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h1 : succ beta fexp x ≤ pred beta fexp (succ beta fexp x) :=
      succ_le_lt beta fexp x _ fx
        (generic_format_pred beta fexp _ (generic_format_succ beta fexp x fx))
        hlt
    have h2 : pred beta fexp (succ beta fexp x) < succ beta fexp x :=
      pred_lt_id beta fexp _ hs0
    linarith
  · exact pred_ge_gt beta fexp x _ fx (generic_format_succ beta fexp x fx)
      (succ_gt_id beta fexp x hx.ne')

/-- Coq `Ulp.succ_pred`. -/
theorem succ_pred [Valid_exp fexp] (x : ℝ) (fx : generic_format beta fexp x) :
    succ beta fexp (pred beta fexp x) = x := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · exact succ_pred_pos beta fexp x fx hx
  · rw [← hx, pred_0, succ_opp, pred_ulp_0, neg_zero]
  · have h1 : succ beta fexp (-(succ beta fexp (-x))) =
        -(pred beta fexp (succ beta fexp (-x))) := succ_opp beta fexp _
    unfold pred
    rw [h1, pred_succ_pos beta fexp (-x) (generic_format_opp beta fexp x fx)
        (by linarith), neg_neg]

/-- Coq `Ulp.pred_succ`. -/
theorem pred_succ [Valid_exp fexp] (x : ℝ) (fx : generic_format beta fexp x) :
    pred beta fexp (succ beta fexp x) = x := by
  have h1 : succ beta fexp x = -(pred beta fexp (-x)) := by
    rw [pred_opp beta fexp x, neg_neg]
  rw [h1, pred_opp beta fexp _, succ_pred beta fexp (-x)
      (generic_format_opp beta fexp x fx), neg_neg]

/-- Coq `Ulp.round_UP_pred_plus_eps`. -/
theorem round_UP_pred_plus_eps [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ (if x ≤ 0 then ulp beta fexp x
      else ulp beta fexp (pred beta fexp x))) :
    round beta fexp Zceil (pred beta fexp x + eps) = x := by
  obtain ⟨heps1, heps2⟩ := heps
  have hpp : pred beta fexp (-(pred beta fexp x)) = -x := by
    have h1 : -(pred beta fexp x) = succ beta fexp (-x) := by
      unfold pred
      rw [neg_neg]
    rw [h1]
    exact pred_succ beta fexp (-x) (generic_format_opp beta fexp x fx)
  have hcond : eps ≤ (if 0 ≤ pred beta fexp x
      then ulp beta fexp (pred beta fexp x)
      else ulp beta fexp (pred beta fexp (-(pred beta fexp x)))) := by
    by_cases hx0 : x ≤ 0
    · rw [if_pos hx0] at heps2
      by_cases hp : 0 ≤ pred beta fexp x
      · rw [if_pos hp]
        have hpx : pred beta fexp x ≤ x := pred_le_id beta fexp x
        have hx0' : x = 0 := le_antisymm hx0 (le_trans hp hpx)
        have hp0 : pred beta fexp x = 0 := by
          rw [hx0'] at hpx hp ⊢
          exact le_antisymm hpx hp
        rw [hp0]
        rw [hx0'] at heps2
        exact heps2
      · rw [if_neg hp, hpp, ulp_opp]
        exact heps2
    · rw [if_neg hx0] at heps2
      push_neg at hx0
      rw [if_pos (pred_ge_0 beta fexp x hx0 fx)]
      exact heps2
  rw [round_UP_plus_eps beta fexp _ (generic_format_pred beta fexp x fx) eps
      ⟨heps1, hcond⟩]
  exact succ_pred beta fexp x fx

/-- Coq `Ulp.round_DN_minus_eps`. -/
theorem round_DN_minus_eps [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (eps : ℝ)
    (heps : 0 < eps ∧ eps ≤ (if x ≤ 0 then ulp beta fexp x
      else ulp beta fexp (pred beta fexp x))) :
    round beta fexp Zfloor (x - eps) = pred beta fexp x := by
  obtain ⟨heps1, heps2⟩ := heps
  have hcond : eps ≤ (if 0 ≤ -x then ulp beta fexp (-x)
      else ulp beta fexp (pred beta fexp (-(-x)))) := by
    by_cases hx0 : x ≤ 0
    · rw [if_pos hx0] at heps2
      rw [if_pos (by linarith), ulp_opp]
      exact heps2
    · rw [if_neg hx0] at heps2
      push_neg at hx0
      rw [if_neg (not_le.mpr (by linarith : -x < 0)), neg_neg]
      exact heps2
  have key := round_UP_plus_eps beta fexp (-x)
    (generic_format_opp beta fexp x fx) eps ⟨heps1, hcond⟩
  rw [show x - eps = -(-x + eps) by ring, round_DN_opp beta fexp (-x + eps),
      key, succ_opp beta fexp x, neg_neg]

/-! ## Error of a rounding, expressed in ulps — Coq `Ulp` -/

/-- Coq `Ulp.error_lt_ulp` (was `ulp_error`; false for `x = 0` in FLX). -/
theorem error_lt_ulp [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : x ≠ 0) :
    |round beta fexp rnd x - x| < ulp beta fexp x := by
  by_cases fx : generic_format beta fexp x
  · rw [round_generic beta fexp rnd x fx, sub_self, abs_zero,
        ulp_neq_0 beta fexp x hx]
    exact bpow_gt_0 beta _
  · obtain ⟨hdn, hup⟩ := round_DN_UP_lt beta fexp x fx
    have hud := round_UP_DN_ulp beta fexp x fx
    rcases round_DN_or_UP beta fexp rnd x with h | h <;> rw [h]
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

/-- Coq `Ulp.error_le_ulp` (was `ulp_error_le`). -/
theorem error_le_ulp [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    |round beta fexp rnd x - x| ≤ ulp beta fexp x := by
  by_cases hx : x = 0
  · rw [hx, round_0 beta fexp rnd, sub_zero, abs_zero]
    exact ulp_ge_0 beta fexp 0
  · exact (error_lt_ulp beta fexp rnd x hx).le

/-- Coq `Ulp.error_le_half_ulp`. -/
theorem error_le_half_ulp [Valid_exp fexp] (choice : Int → Bool) (x : ℝ) :
    |round beta fexp (Znearest choice) x - x| ≤ 1/2 * ulp beta fexp x := by
  by_cases fx : generic_format beta fexp x
  · rw [round_generic beta fexp _ x fx, sub_self, abs_zero]
    have := ulp_ge_0 beta fexp x
    linarith
  · obtain ⟨hr1, hr2⟩ := round_N_pt beta fexp choice x
    have hdn := round_DN_pt beta fexp x
    have hup := round_UP_pt beta fexp x
    have hud := round_UP_DN_ulp beta fexp x fx
    set d := round beta fexp Zfloor x with hd
    rcases le_or_gt (x - d) (d + ulp beta fexp x - x) with h | h
    · calc |round beta fexp (Znearest choice) x - x| ≤ |d - x| := hr2 d hdn.1
      _ = x - d := by
          rw [abs_of_nonpos (by linarith [hdn.2.1])]
          ring
      _ ≤ 1/2 * ulp beta fexp x := by linarith
    · have hu : d + ulp beta fexp x = round beta fexp Zceil x := hud.symm
      calc |round beta fexp (Znearest choice) x - x|
          ≤ |d + ulp beta fexp x - x| := by
            rw [hu]
            exact hr2 _ hup.1
      _ = d + ulp beta fexp x - x := by
          rw [abs_of_nonneg (by rw [hu]; linarith [hup.2.1])]
      _ ≤ 1/2 * ulp beta fexp x := by linarith

/-- Coq `Ulp.ulp_DN`. -/
theorem ulp_DN [Valid_exp fexp] (x : ℝ) (hx : 0 ≤ x) :
    ulp beta fexp (round beta fexp Zfloor x) = ulp beta fexp x := by
  rcases hx.lt_or_eq with hx' | hx'
  · rcases (round_ge_0 beta fexp Zfloor x hx'.le).lt_or_eq with hd | hd
    · rw [ulp_neq_0 beta fexp _ hd.ne', ulp_neq_0 beta fexp x hx'.ne',
          cexp_DN beta fexp x hd]
    · rw [← hd]
      obtain ⟨E1, E2⟩ := mag_bounds_pos beta x hx'
      have hsmall : mag beta x ≤ fexp (mag beta x) :=
        exp_small_round_0_pos beta fexp Zfloor x (mag beta x) ⟨E1, E2⟩ hd.symm
      cases hne : negligible_exp fexp with
      | none =>
        exfalso
        have := negligible_exp_none fexp hne (mag beta x)
        omega
      | some n =>
        rw [ulp_0_some beta fexp hne, ulp_neq_0 beta fexp x hx'.ne']
        unfold cexp
        congr 1
        exact fexp_negligible_exp_eq fexp n (mag beta x)
          (negligible_exp_some fexp hne) hsmall
  · rw [← hx', round_0 beta fexp Zfloor]

/-- Coq `Ulp.round_neq_0_negligible_exp`. -/
theorem round_neq_0_negligible_exp [Valid_exp fexp]
    (h : negligible_exp fexp = none) (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : x ≠ 0) : round beta fexp rnd x ≠ 0 := fun K =>
  hx (eq_0_round_0_negligible_exp beta fexp h rnd x K)

/-- Coq `Ulp.error_lt_ulp_round` (allows `round x` to be `0`). -/
theorem error_lt_ulp_round [Valid_exp fexp] [Monotone_exp fexp]
    (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (hx : x ≠ 0) :
    |round beta fexp rnd x - x| < ulp beta fexp (round beta fexp rnd x) := by
  have M : ∀ (rnd' : ℝ → Int), Valid_rnd rnd' → ∀ y : ℝ, 0 < y →
      |round beta fexp rnd' y - y| <
        ulp beta fexp (round beta fexp rnd' y) := by
    intro rnd' hv' y hy
    haveI := hv'
    calc |round beta fexp rnd' y - y| < ulp beta fexp y :=
          error_lt_ulp beta fexp rnd' y hy.ne'
    _ = ulp beta fexp (round beta fexp Zfloor y) :=
          (ulp_DN beta fexp y hy.le).symm
    _ ≤ ulp beta fexp (round beta fexp rnd' y) := by
        apply ulp_le_pos beta fexp _ _ (round_ge_0 beta fexp Zfloor y hy.le)
        rcases round_DN_or_UP beta fexp rnd' y with hr | hr
        · exact hr.ge
        · rw [hr]
          exact le_trans (round_DN_pt beta fexp y).2.1
            (round_UP_pt beta fexp y).2.1
  rcases lt_trichotomy 0 x with h | h | h
  · exact M rnd inferInstance x h
  · exact absurd h.symm hx
  · have h2 := M (Zrnd_opp rnd) (valid_rnd_opp rnd) (-x) (by linarith)
    rw [round_opp' beta fexp rnd x, ulp_opp,
        show -(round beta fexp (Zrnd_opp rnd) (-x)) - x
          = -(round beta fexp (Zrnd_opp rnd) (-x) - (-x)) by ring, abs_neg]
    exact h2

/-- Coq `Ulp.error_le_ulp_round`. -/
theorem error_le_ulp_round [Valid_exp fexp] [Monotone_exp fexp]
    (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    |round beta fexp rnd x - x| ≤ ulp beta fexp (round beta fexp rnd x) := by
  by_cases hx : x = 0
  · rw [hx, round_0 beta fexp rnd, sub_zero, abs_zero]
    exact ulp_ge_0 beta fexp 0
  · exact (error_lt_ulp_round beta fexp rnd x hx).le

/-- Coq `Ulp.error_le_half_ulp_round` (allows both `x` and `round x` to
    be `0`). -/
theorem error_le_half_ulp_round [Valid_exp fexp] [Monotone_exp fexp]
    (choice : Int → Bool) (x : ℝ) :
    |round beta fexp (Znearest choice) x - x| ≤
      1/2 * ulp beta fexp (round beta fexp (Znearest choice) x) := by
  by_cases hfx : round beta fexp (Znearest choice) x = 0
  · by_cases hx : x = 0
    · rw [hx, round_0 beta fexp _, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (ulp_ge_0 beta fexp 0)
    · have N := error_le_half_ulp beta fexp choice x
      rw [hfx] at N ⊢
      cases hne : negligible_exp fexp with
      | none =>
        exact absurd hfx (round_neq_0_negligible_exp beta fexp hne _ x hx)
      | some n =>
        rw [ulp_0_some beta fexp hne]
        have hulpx : ulp beta fexp x = bpow beta (fexp n) := by
          rw [ulp_neq_0 beta fexp x hx]
          unfold cexp
          congr 1
          apply ((Valid_exp.valid_exp (fexp := fexp) n).2
            (negligible_exp_some fexp hne)).2
          have hlt : bpow beta (mag beta x - 1) < bpow beta (fexp n) := by
            apply lt_of_le_of_lt (bpow_mag_le beta x hx)
            have herr := error_lt_ulp_round beta fexp (Znearest choice) x hx
            rw [hfx, ulp_0_some beta fexp hne] at herr
            calc |x| = |0 - x| := by rw [zero_sub, abs_neg]
            _ < bpow beta (fexp n) := herr
          have := lt_bpow beta hlt
          omega
        rw [← hulpx]
        exact N
  · rcases round_DN_or_UP beta fexp (Znearest choice) x with hr | hr
    · rcases le_or_gt 0 x with hx0 | hx0
      · calc |round beta fexp (Znearest choice) x - x|
            ≤ 1/2 * ulp beta fexp x := error_le_half_ulp beta fexp choice x
        _ = 1/2 * ulp beta fexp (round beta fexp (Znearest choice) x) := by
            rw [hr, ulp_DN beta fexp x hx0]
      · calc |round beta fexp (Znearest choice) x - x|
            ≤ 1/2 * ulp beta fexp x := error_le_half_ulp beta fexp choice x
        _ ≤ 1/2 * ulp beta fexp (round beta fexp (Znearest choice) x) := by
            have hle : ulp beta fexp x ≤
                ulp beta fexp (round beta fexp (Znearest choice) x) := by
              apply ulp_le
              rw [hr, abs_of_nonpos hx0.le,
                  abs_of_nonpos (round_le_0 beta fexp Zfloor x hx0.le)]
              have := (round_DN_pt beta fexp x).2.1
              linarith
            linarith
    · rcases le_or_gt 0 x with hx0 | hx0
      · calc |round beta fexp (Znearest choice) x - x|
            ≤ 1/2 * ulp beta fexp x := error_le_half_ulp beta fexp choice x
        _ ≤ 1/2 * ulp beta fexp (round beta fexp (Znearest choice) x) := by
            have hle : ulp beta fexp x ≤
                ulp beta fexp (round beta fexp (Znearest choice) x) := by
              apply ulp_le_pos beta fexp _ _ hx0
              rw [hr]
              exact (round_UP_pt beta fexp x).2.1
            linarith
      · have hulp : ulp beta fexp (round beta fexp (Znearest choice) x) =
            ulp beta fexp x := by
          rw [hr]
          have h1 : round beta fexp Zceil x =
              -(round beta fexp Zfloor (-x)) := by
            conv_lhs => rw [show x = -(-x) by ring]
            exact round_UP_opp beta fexp (-x)
          rw [h1, ulp_opp, ulp_DN beta fexp (-x) (by linarith), ulp_opp]
        rw [hulp]
        exact error_le_half_ulp beta fexp choice x


/-! ## Order properties of `succ`/`pred` — Coq `Ulp` -/

/-- Coq `Ulp.pred_le`. -/
theorem pred_le [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y) (hxy : x ≤ y) :
    pred beta fexp x ≤ pred beta fexp y := by
  rcases hxy.lt_or_eq with h | h
  · exact pred_ge_gt beta fexp _ y (generic_format_pred beta fexp x fx) fy
      (lt_of_le_of_lt (pred_le_id beta fexp x) h)
  · rw [h]

/-- Coq `Ulp.succ_le`. -/
theorem succ_le [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y) (hxy : x ≤ y) :
    succ beta fexp x ≤ succ beta fexp y := by
  have h := pred_le beta fexp (-y) (-x) (generic_format_opp beta fexp y fy)
    (generic_format_opp beta fexp x fx) (by linarith)
  rw [pred_opp, pred_opp] at h
  linarith

/-- Coq `Ulp.pred_le_inv`. -/
theorem pred_le_inv [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y)
    (hxy : pred beta fexp x ≤ pred beta fexp y) : x ≤ y := by
  rw [← succ_pred beta fexp x fx, ← succ_pred beta fexp y fy]
  exact succ_le beta fexp _ _ (generic_format_pred beta fexp x fx)
    (generic_format_pred beta fexp y fy) hxy

/-- Coq `Ulp.succ_le_inv`. -/
theorem succ_le_inv [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y)
    (hxy : succ beta fexp x ≤ succ beta fexp y) : x ≤ y := by
  rw [← pred_succ beta fexp x fx, ← pred_succ beta fexp y fy]
  exact pred_le beta fexp _ _ (generic_format_succ beta fexp x fx)
    (generic_format_succ beta fexp y fy) hxy

/-- Coq `Ulp.pred_lt`. -/
theorem pred_lt [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y) (hxy : x < y) :
    pred beta fexp x < pred beta fexp y := by
  by_contra hle
  exact absurd hxy
    (not_lt.mpr (pred_le_inv beta fexp y x fy fx (not_lt.mp hle)))

/-- Coq `Ulp.succ_lt`. -/
theorem succ_lt [Valid_exp fexp] (x y : ℝ) (fx : generic_format beta fexp x)
    (fy : generic_format beta fexp y) (hxy : x < y) :
    succ beta fexp x < succ beta fexp y := by
  by_contra hle
  exact absurd hxy
    (not_lt.mpr (succ_le_inv beta fexp y x fy fx (not_lt.mp hle)))

/-- Coq `Ulp.succ_le_plus_ulp`: adding `ulp` overapproximates `succ`. -/
theorem succ_le_plus_ulp [Monotone_exp fexp] (x : ℝ) :
    succ beta fexp x ≤ x + ulp beta fexp x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [succ_eq_pos beta fexp x hx]
  · unfold succ
    rw [if_neg (not_le.mpr hx), ← ulp_opp beta fexp x]
    unfold pred_pos
    by_cases hxb : -x = bpow beta (mag beta (-x) - 1)
    · rw [if_pos hxb]
      have h1 : bpow beta (fexp (mag beta (-x) - 1)) ≤ ulp beta fexp (-x) := by
        rw [ulp_neq_0 beta fexp (-x) (neg_pos.mpr hx).ne']
        unfold cexp
        exact bpow_le beta
          (Monotone_exp.monotone_exp (fexp := fexp) _ _ (by omega))
      linarith
    · rw [if_neg hxb]
      linarith

/-- Coq `Ulp.generic_format_plus_ulp`: `x + ulp x` lies in the format
    (needs `Monotone_exp`). -/
theorem generic_format_plus_ulp [Valid_exp fexp] [Monotone_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) :
    generic_format beta fexp (x + ulp beta fexp x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [← succ_eq_pos beta fexp x hx]
    exact generic_format_succ beta fexp x fx
  · have hx0 : (0:ℝ) < -x := by linarith
    have hrw : x + ulp beta fexp x = -((-x) - ulp beta fexp (-x)) := by
      rw [ulp_opp]; ring
    rw [hrw]
    apply generic_format_opp
    by_cases hxb : -x = bpow beta (mag beta (-x) - 1)
    · -- `-x` is a power of the radix: subtract a full `ulp`, crossing down
      -- into the lower binade (Coq inlines this computation).
      have hfy : generic_format beta fexp (-x) := generic_format_opp beta fexp x fx
      set e := mag beta (-x) with he
      have hfe : fexp e < e := by
        have := mag_generic_gt beta fexp (-x) hx0.ne' hfy
        unfold cexp at this
        omega
      rw [ulp_neq_0 beta fexp (-x) hx0.ne']
      unfold cexp
      rw [← he, hxb]
      rcases lt_or_eq_of_le (by omega : fexp e ≤ e - 1) with hlt | heq
      · have h2 : (2:ℝ) * bpow beta (e - 2) ≤ bpow beta (e - 1) := by
          rw [show e - 1 = 1 + (e - 2) by ring, bpow_plus, bpow_1]
          apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta _)
          exact_mod_cast beta.prop
        have h3 : bpow beta (fexp e) ≤ bpow beta (e - 2) :=
          bpow_le beta (by omega)
        have hmagv : mag beta (bpow beta (e - 1) - bpow beta (fexp e)) =
            e - 1 := by
          apply mag_unique_pos
          constructor
          · rw [show e - 1 - 1 = e - 2 by ring]
            linarith
          · linarith [bpow_gt_0 beta (fexp e)]
        have hval : bpow beta (e - 1) - bpow beta (fexp e) =
            F2R (⟨Zpower beta.val (e - 1 - fexp e) - 1, fexp e⟩ :
              FlocqFloat beta) := by
          show bpow beta (e - 1) - bpow beta (fexp e) =
            ((Zpower beta.val (e - 1 - fexp e) - 1 : Int) : ℝ) *
              bpow beta (fexp e)
          push_cast
          rw [IZR_Zpower beta (by omega : (0:Int) ≤ e - 1 - fexp e), sub_mul,
              ← bpow_plus, show e - 1 - fexp e + fexp e = e - 1 by ring]
          ring
        rw [hval]
        apply generic_format_F2R
        intro _
        rw [← hval]
        unfold cexp
        rw [hmagv]
        exact Monotone_exp.monotone_exp (fexp := fexp) _ _ (by omega)
      · rw [heq, sub_self]
        exact generic_format_0 beta fexp
    · have hpp : (-x) - ulp beta fexp (-x) = pred_pos beta fexp (-x) := by
        unfold pred_pos
        rw [if_neg hxb]
      rw [hpp]
      exact generic_format_pred_pos beta fexp (-x)
        (generic_format_opp beta fexp x fx) hx0

/-! ## Consecutive format values around a rounding — Coq `Ulp` -/

/-- Coq `Ulp.round_DN_ge_UP_gt`. -/
theorem round_DN_ge_UP_gt [Valid_exp fexp] (x y : ℝ)
    (fy : generic_format beta fexp y) (h : y < round beta fexp Zceil x) :
    y ≤ round beta fexp Zfloor x := by
  rcases le_or_gt y x with hyx | hyx
  · exact (round_DN_pt beta fexp x).2.2 y fy hyx
  · exact absurd ((round_UP_pt beta fexp x).2.2 y fy hyx.le) (not_le.mpr h)

/-- Coq `Ulp.round_UP_le_DN_lt`. -/
theorem round_UP_le_DN_lt [Valid_exp fexp] (x y : ℝ)
    (fy : generic_format beta fexp y) (h : round beta fexp Zfloor x < y) :
    round beta fexp Zceil x ≤ y := by
  rcases le_or_gt x y with hxy | hxy
  · exact (round_UP_pt beta fexp x).2.2 y fy hxy
  · exact absurd ((round_DN_pt beta fexp x).2.2 y fy hxy.le) (not_le.mpr h)

/-- Coq `Ulp.pred_UP_le_DN`. -/
theorem pred_UP_le_DN [Valid_exp fexp] (x : ℝ) :
    pred beta fexp (round beta fexp Zceil x) ≤ round beta fexp Zfloor x := by
  by_cases fx : generic_format beta fexp x
  · rw [round_generic beta fexp Zceil x fx, round_generic beta fexp Zfloor x fx]
    exact pred_le_id beta fexp x
  · by_cases hz : round beta fexp Zceil x = 0
    · rw [hz, pred_0]
      rcases negligible_exp_spec' fexp with ⟨h1, _⟩ | ⟨n, hn1, hn2⟩
      · exfalso
        have hx0 : x ≠ 0 := fun h => fx (h ▸ generic_format_0 beta fexp)
        exact round_neq_0_negligible_exp beta fexp h1 Zceil x hx0 hz
      · rw [ulp_0_some beta fexp hn1]
        by_contra hlt
        have hfmt : generic_format beta fexp (-(bpow beta (fexp n))) :=
          generic_format_opp beta fexp _ (generic_format_bpow beta fexp _
            (((Valid_exp.valid_exp (fexp := fexp) n).2 hn2).1))
        have hUP := round_UP_le_DN_lt beta fexp x _ hfmt (not_le.mp hlt)
        rw [hz] at hUP
        linarith [bpow_gt_0 beta (fexp n)]
    · apply round_DN_ge_UP_gt beta fexp x _
        (generic_format_pred beta fexp _ (generic_format_round beta fexp Zceil x))
      exact pred_lt_id beta fexp _ hz

/-- Coq `Ulp.UP_le_succ_DN`. -/
theorem UP_le_succ_DN [Valid_exp fexp] (x : ℝ) :
    round beta fexp Zceil x ≤ succ beta fexp (round beta fexp Zfloor x) := by
  have h := pred_UP_le_DN beta fexp (-x)
  rw [round_UP_opp beta fexp x, round_DN_opp beta fexp x, pred_opp] at h
  linarith

/-- Coq `Ulp.pred_UP_eq_DN`. -/
theorem pred_UP_eq_DN [Valid_exp fexp] (x : ℝ)
    (fx : ¬ generic_format beta fexp x) :
    pred beta fexp (round beta fexp Zceil x) = round beta fexp Zfloor x := by
  apply le_antisymm (pred_UP_le_DN beta fexp x)
  apply pred_ge_gt beta fexp _ _ (generic_format_round beta fexp Zfloor x)
    (generic_format_round beta fexp Zceil x)
  obtain ⟨h1, h2⟩ := round_DN_UP_lt beta fexp x fx
  linarith

/-- Coq `Ulp.succ_DN_eq_UP`. -/
theorem succ_DN_eq_UP [Valid_exp fexp] (x : ℝ)
    (fx : ¬ generic_format beta fexp x) :
    succ beta fexp (round beta fexp Zfloor x) = round beta fexp Zceil x := by
  rw [← pred_UP_eq_DN beta fexp x fx,
      succ_pred beta fexp _ (generic_format_round beta fexp Zceil x)]

/-- Coq `Ulp.round_DN_eq`. -/
theorem round_DN_eq [Valid_exp fexp] (x d : ℝ)
    (fd : generic_format beta fexp d)
    (h : d ≤ x ∧ x < succ beta fexp d) : round beta fexp Zfloor x = d := by
  obtain ⟨h1, h2⟩ := h
  apply le_antisymm _ ((round_DN_pt beta fexp x).2.2 d fd h1)
  by_cases fx : generic_format beta fexp x
  · rw [round_generic beta fexp Zfloor x fx]
    exact succ_le_inv beta fexp x d fx fd
      (succ_le_lt beta fexp x _ fx (generic_format_succ beta fexp d fd) h2)
  · apply succ_le_inv beta fexp _ d
      (generic_format_round beta fexp Zfloor x) fd
    rw [succ_DN_eq_UP beta fexp x fx]
    exact (round_UP_pt beta fexp x).2.2 _
      (generic_format_succ beta fexp d fd) h2.le

/-- Coq `Ulp.round_UP_eq`. -/
theorem round_UP_eq [Valid_exp fexp] (x u : ℝ)
    (fu : generic_format beta fexp u)
    (h : pred beta fexp u < x ∧ x ≤ u) : round beta fexp Zceil x = u := by
  obtain ⟨h1, h2⟩ := h
  have hDN := round_DN_eq beta fexp (-x) (-u) (generic_format_opp beta fexp u fu)
    ⟨by linarith, by rw [succ_opp]; linarith⟩
  rw [round_DN_opp beta fexp x] at hDN
  linarith

/-! ## `ulp` of `succ`/`pred`/`round` — Coq `Ulp` -/

/-- Coq `Ulp.ulp_ulp_0`. -/
theorem ulp_ulp_0 [Valid_exp fexp] [Exp_not_FTZ fexp] :
    ulp beta fexp (ulp beta fexp 0) = ulp beta fexp 0 := by
  rcases negligible_exp_spec' fexp with ⟨h1, _⟩ | ⟨n, hn1, hn2⟩
  · rw [ulp_0_none beta fexp h1]
    exact ulp_0_none beta fexp h1
  · apply le_antisymm
    · rw [ulp_0_some beta fexp hn1, ulp_bpow]
      exact bpow_le beta (((Valid_exp.valid_exp (fexp := fexp) n).2 hn2).1)
    · exact ulp_ge_ulp_0 beta fexp _

/-- Coq `Ulp.ulp_succ_pos`. -/
theorem ulp_succ_pos [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (hx : 0 < x) :
    ulp beta fexp (succ beta fexp x) = ulp beta fexp x ∨
      succ beta fexp x = bpow beta (mag beta x) := by
  rw [succ_eq_pos beta fexp x hx.le]
  obtain ⟨He1, He2⟩ := mag_bounds_pos beta x hx
  have H : x + ulp beta fexp x ≤ bpow beta (mag beta x) :=
    id_p_ulp_le_bpow beta fexp x _ hx fx He2
  rcases H.lt_or_eq with H1 | H1
  · left
    have hup : 0 < x + ulp beta fexp x := by linarith [ulp_ge_0 beta fexp x]
    have hm : mag beta (x + ulp beta fexp x) = mag beta x :=
      mag_unique_pos beta _ _
        ⟨le_trans He1 (by linarith [ulp_ge_0 beta fexp x]), H1⟩
    have hc : cexp beta fexp (x + ulp beta fexp x) = cexp beta fexp x := by
      unfold cexp
      rw [hm]
    rw [ulp_neq_0 beta fexp _ hup.ne', hc, ← ulp_neq_0 beta fexp x hx.ne']
  · right
    exact H1

/-- Coq `Ulp.ulp_pred_pos`. -/
theorem ulp_pred_pos [Valid_exp fexp] (x : ℝ)
    (fx : generic_format beta fexp x) (hx : 0 < pred beta fexp x) :
    ulp beta fexp (pred beta fexp x) = ulp beta fexp x ∨
      x = bpow beta (mag beta x - 1) := by
  have hx' : 0 < x := lt_of_lt_of_le hx (pred_le_id beta fexp x)
  obtain ⟨He1, He2⟩ := mag_bounds_pos beta x hx'
  rcases He1.lt_or_eq with H1 | H1
  · left
    have hfmt : generic_format beta fexp (bpow beta (mag beta x - 1)) := by
      apply generic_format_bpow
      have := mag_generic_gt beta fexp x hx'.ne' fx
      unfold cexp at this
      have harg : mag beta x - 1 + 1 = mag beta x := by ring
      rw [harg]
      omega
    have hple : bpow beta (mag beta x - 1) ≤ pred beta fexp x :=
      pred_ge_gt beta fexp _ x hfmt fx H1
    rw [ulp_neq_0 beta fexp _ hx.ne', ulp_neq_0 beta fexp x hx'.ne']
    unfold cexp
    congr 2
    apply mag_unique_pos
    exact ⟨hple, lt_of_le_of_lt (pred_le_id beta fexp x) He2⟩
  · right
    exact H1.symm

/-- Coq `Ulp.ulp_round_pos`. -/
theorem ulp_round_pos [Valid_exp fexp] [Exp_not_FTZ fexp] (rnd : ℝ → Int)
    [Valid_rnd rnd] (x : ℝ) (hx : 0 < x) :
    ulp beta fexp (round beta fexp rnd x) = ulp beta fexp x ∨
      round beta fexp rnd x = bpow beta (mag beta x) := by
  by_cases fx : generic_format beta fexp x
  · left
    rw [round_generic beta fexp rnd x fx]
  · rcases round_DN_or_UP beta fexp rnd x with hr | hr <;> rw [hr]
    · left
      exact ulp_DN beta fexp x hx.le
    · rcases (round_ge_0 beta fexp Zfloor x hx.le).lt_or_eq with M | M
      · rw [← succ_DN_eq_UP beta fexp x fx]
        rcases ulp_succ_pos beta fexp _
            (generic_format_round beta fexp Zfloor x) M with Y | Y
        · left
          rw [Y, ulp_DN beta fexp x hx.le]
        · right
          rw [Y]
          congr 1
          exact mag_DN beta fexp x M
      · left
        rw [← succ_DN_eq_UP beta fexp x fx, ← M, succ_0, ulp_ulp_0 beta fexp]
        rcases negligible_exp_spec' fexp with ⟨h1, _⟩ | ⟨n, hn1, hn2⟩
        · exact absurd (eq_0_round_0_negligible_exp beta fexp h1 Zfloor x M.symm)
            hx.ne'
        · rw [ulp_0_some beta fexp hn1, ulp_neq_0 beta fexp x hx.ne']
          unfold cexp
          congr 1
          have hsmall : mag beta x ≤ fexp (mag beta x) :=
            exp_small_round_0_pos beta fexp Zfloor x (mag beta x)
              (mag_bounds_pos beta x hx) M.symm
          exact fexp_negligible_exp_eq fexp n (mag beta x) hn2 hsmall

/-- Coq `Ulp.ulp_round`. -/
theorem ulp_round [Valid_exp fexp] [Exp_not_FTZ fexp] (rnd : ℝ → Int)
    [Valid_rnd rnd] (x : ℝ) :
    ulp beta fexp (round beta fexp rnd x) = ulp beta fexp x ∨
      |round beta fexp rnd x| = bpow beta (mag beta x) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hx' : (0:ℝ) < -x := by linarith
    rcases ulp_round_pos beta fexp (Zrnd_opp rnd) (-x) hx' with Y | Y
    · left
      rw [round_opp' beta fexp rnd x, ulp_opp, Y, ulp_opp]
    · right
      rw [round_opp' beta fexp rnd x, abs_neg, Y, mag_opp,
          abs_of_nonneg (bpow_gt_0 beta _).le]
  · left
    rw [hx, round_0 beta fexp rnd]
  · rcases ulp_round_pos beta fexp rnd x hx with Y | Y
    · left
      exact Y
    · right
      rw [Y, abs_of_nonneg (bpow_gt_0 beta _).le]

/-- Coq `Ulp.succ_round_ge_id`. -/
theorem succ_round_ge_id [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) : x ≤ succ beta fexp (round beta fexp rnd x) := by
  apply le_trans (round_UP_pt beta fexp x).2.1
  rcases round_DN_or_UP beta fexp rnd x with hr | hr <;> rw [hr]
  · exact UP_le_succ_DN beta fexp x
  · exact succ_ge_id beta fexp _

/-- Coq `Ulp.pred_round_le_id`. -/
theorem pred_round_le_id [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) : pred beta fexp (round beta fexp rnd x) ≤ x := by
  apply le_trans _ (round_DN_pt beta fexp x).2.1
  rcases round_DN_or_UP beta fexp rnd x with hr | hr <;> rw [hr]
  · exact pred_le_id beta fexp _
  · exact pred_UP_le_DN beta fexp x


/-! ## Round-to-nearest and midpoints — Coq `Ulp` -/

/-- Coq `Ulp.round_N_le_midp`. -/
theorem round_N_le_midp [Valid_exp fexp] (choice : Int → Bool) (u v : ℝ)
    (fu : generic_format beta fexp u)
    (h : v < (u + succ beta fexp u) / 2) :
    round beta fexp (Znearest choice) v ≤ u := by
  have V : (succ beta fexp u = 0 ∧ u = 0) ∨ u < succ beta fexp u := by
    rcases eq_or_ne u 0 with hu0 | hu0
    · rcases (succ_ge_id beta fexp u).lt_or_eq with P | P
      · exact Or.inr P
      · exact Or.inl ⟨by rw [← P, hu0], hu0⟩
    · exact Or.inr (succ_gt_id beta fexp u hu0)
  rcases V with ⟨V1, V2⟩ | V
  · rw [V2]
    apply round_le_generic beta fexp _ v 0 (generic_format_0 beta fexp)
    rw [V1, V2] at h
    norm_num at h
    exact h.le
  · have T1 : u < (u + succ beta fexp u) / 2 := by linarith
    have T2 : (u + succ beta fexp u) / 2 < succ beta fexp u := by linarith
    have hd : round beta fexp Zfloor ((u + succ beta fexp u) / 2) = u :=
      round_DN_eq beta fexp _ u fu ⟨T1.le, T2⟩
    have hu' : round beta fexp Zceil ((u + succ beta fexp u) / 2) =
        succ beta fexp u :=
      round_UP_eq beta fexp _ _ (generic_format_succ beta fexp u fu)
        ⟨by rw [pred_succ beta fexp u fu]; exact T1, T2.le⟩
    have hNmid : Rnd_N_pt (generic_format beta fexp)
        ((u + succ beta fexp u) / 2) u := by
      apply Rnd_N_pt_DN _ _ _ (succ beta fexp u)
      · have hpt := round_DN_pt beta fexp ((u + succ beta fexp u) / 2)
        rwa [hd] at hpt
      · have hpt := round_UP_pt beta fexp ((u + succ beta fexp u) / 2)
        rwa [hu'] at hpt
      · linarith
    exact Rnd_N_pt_monotone (generic_format beta fexp) v _ _ u
      (round_N_pt beta fexp choice v) hNmid h

/-- Coq `Ulp.round_N_ge_midp`. -/
theorem round_N_ge_midp [Valid_exp fexp] (choice : Int → Bool) (u v : ℝ)
    (fu : generic_format beta fexp u)
    (h : (u + pred beta fexp u) / 2 < v) :
    u ≤ round beta fexp (Znearest choice) v := by
  have key : round beta fexp (Znearest (fun t => !(choice (-(t+1))))) (-v)
      ≤ -u := by
    apply round_N_le_midp beta fexp _ (-u) (-v)
      (generic_format_opp beta fexp u fu)
    rw [succ_opp]
    linarith
  have hop := round_N_opp beta fexp choice (-v)
  rw [neg_neg] at hop
  rw [hop]
  linarith

/-- Coq `Ulp.round_N_ge_ge_midp` (converse of `round_N_ge_midp`). -/
theorem round_N_ge_ge_midp [Valid_exp fexp] (choice : Int → Bool) (u v : ℝ)
    (fu : generic_format beta fexp u)
    (h2 : u ≤ round beta fexp (Znearest choice) v) :
    (u + pred beta fexp u) / 2 ≤ v := by
  have K : (u = 0 ∧ negligible_exp fexp = none) ∨ pred beta fexp u < u := by
    by_cases hu0 : u = 0
    · cases hne : negligible_exp fexp with
      | some n =>
        right
        rw [hu0, pred_0, ulp_0_some beta fexp hne]
        linarith [bpow_gt_0 beta (fexp n)]
      | none => exact Or.inl ⟨hu0, rfl⟩
    · exact Or.inr (pred_lt_id beta fexp u hu0)
  rcases K with ⟨K1, K2⟩ | K1
  · rw [K1, pred_0, ulp_0_none beta fexp K2, neg_zero]
    rw [show ((0:ℝ) + 0) / 2 = 0 by norm_num]
    by_contra h3
    have h3' : v < 0 := not_le.mp h3
    have h4 : round beta fexp (Znearest choice) v ≤ 0 :=
      round_le_generic beta fexp _ v 0 (generic_format_0 beta fexp) h3'.le
    rw [K1] at h2
    have h5 : round beta fexp (Znearest choice) v = 0 := le_antisymm h4 h2
    exact absurd (eq_0_round_0_negligible_exp beta fexp K2 _ v h5) h3'.ne
  · by_contra h3
    have h3' : v < (u + pred beta fexp u) / 2 := not_le.mp h3
    have h4 : round beta fexp (Znearest choice) v ≤ pred beta fexp u := by
      apply round_N_le_midp beta fexp choice _ v
        (generic_format_pred beta fexp u fu)
      rw [succ_pred beta fexp u fu]
      linarith
    linarith

/-- Coq `Ulp.round_N_le_le_midp` (converse of `round_N_le_midp`). -/
theorem round_N_le_le_midp [Valid_exp fexp] (choice : Int → Bool) (u v : ℝ)
    (fu : generic_format beta fexp u)
    (h2 : round beta fexp (Znearest choice) v ≤ u) :
    v ≤ (u + succ beta fexp u) / 2 := by
  have hop := round_N_opp beta fexp choice (-v)
  rw [neg_neg] at hop
  have key : (-u + pred beta fexp (-u)) / 2 ≤ -v := by
    apply round_N_ge_ge_midp beta fexp _ (-u) (-v)
      (generic_format_opp beta fexp u fu)
    have hval : round beta fexp (Znearest (fun t => !(choice (-(t+1))))) (-v) =
        -(round beta fexp (Znearest choice) v) := by
      rw [hop, neg_neg]
    rw [hval]
    linarith
  rw [pred_opp] at key
  linarith

/-- Coq `Ulp.round_N_eq_DN`: below the midpoint, round-to-nearest rounds
    down. -/
theorem round_N_eq_DN [Valid_exp fexp] (choice : Int → Bool) (x : ℝ)
    (h : x < (round beta fexp Zfloor x + round beta fexp Zceil x) / 2) :
    round beta fexp (Znearest choice) x = round beta fexp Zfloor x := by
  apply le_antisymm
  · by_cases fx : generic_format beta fexp x
    · rw [round_generic beta fexp _ x fx, round_generic beta fexp Zfloor x fx]
    · apply round_N_le_midp beta fexp choice _ x
        (generic_format_round beta fexp Zfloor x)
      rw [succ_DN_eq_UP beta fexp x fx]
      exact h
  · exact round_ge_generic beta fexp _ _ x
      (generic_format_round beta fexp Zfloor x) (round_DN_pt beta fexp x).2.1

/-- Coq `Ulp.round_N_eq_DN_pt`. -/
theorem round_N_eq_DN_pt [Valid_exp fexp] (choice : Int → Bool) (x d u : ℝ)
    (hd : Rnd_DN_pt (generic_format beta fexp) x d)
    (hu : Rnd_UP_pt (generic_format beta fexp) x u)
    (h : x < (d + u) / 2) :
    round beta fexp (Znearest choice) x = d := by
  have H0 : d = round beta fexp Zfloor x :=
    Rnd_DN_pt_unique (generic_format beta fexp) x d _ hd (round_DN_pt beta fexp x)
  have H1 : u = round beta fexp Zceil x :=
    Rnd_UP_pt_unique (generic_format beta fexp) x u _ hu (round_UP_pt beta fexp x)
  rw [H0]
  apply round_N_eq_DN
  rw [← H0, ← H1]
  exact h

/-- Coq `Ulp.round_N_eq_UP`: above the midpoint, round-to-nearest rounds
    up. -/
theorem round_N_eq_UP [Valid_exp fexp] (choice : Int → Bool) (x : ℝ)
    (h : (round beta fexp Zfloor x + round beta fexp Zceil x) / 2 < x) :
    round beta fexp (Znearest choice) x = round beta fexp Zceil x := by
  apply le_antisymm
  · exact round_le_generic beta fexp _ x _
      (generic_format_round beta fexp Zceil x) (round_UP_pt beta fexp x).2.1
  · by_cases fx : generic_format beta fexp x
    · rw [round_generic beta fexp Zceil x fx,
          round_generic beta fexp (Znearest choice) x fx]
    · apply round_N_ge_midp beta fexp choice _ x
        (generic_format_round beta fexp Zceil x)
      rw [pred_UP_eq_DN beta fexp x fx]
      linarith

/-- Coq `Ulp.round_N_eq_UP_pt`. -/
theorem round_N_eq_UP_pt [Valid_exp fexp] (choice : Int → Bool) (x d u : ℝ)
    (hd : Rnd_DN_pt (generic_format beta fexp) x d)
    (hu : Rnd_UP_pt (generic_format beta fexp) x u)
    (h : (d + u) / 2 < x) :
    round beta fexp (Znearest choice) x = u := by
  have H0 : d = round beta fexp Zfloor x :=
    Rnd_DN_pt_unique (generic_format beta fexp) x d _ hd (round_DN_pt beta fexp x)
  have H1 : u = round beta fexp Zceil x :=
    Rnd_UP_pt_unique (generic_format beta fexp) x u _ hu (round_UP_pt beta fexp x)
  rw [H1]
  apply round_N_eq_UP
  rw [← H0, ← H1]
  exact h

/-- Coq `Ulp.round_N_plus_ulp_ge`. -/
theorem round_N_plus_ulp_ge [Valid_exp fexp] [Monotone_exp fexp]
    (choice1 choice2 : Int → Bool) (x : ℝ) :
    x ≤ round beta fexp (Znearest choice1)
          (round beta fexp (Znearest choice2) x +
            ulp beta fexp (round beta fexp (Znearest choice2) x)) := by
  set rx := round beta fexp (Znearest choice2) x with hrx
  have h2 : generic_format beta fexp (rx + ulp beta fexp rx) :=
    generic_format_plus_ulp beta fexp rx
      (generic_format_round beta fexp _ x)
  rw [round_generic beta fexp _ _ h2]
  exact le_trans (succ_round_ge_id beta fexp _ x) (succ_le_plus_ulp beta fexp rx)

/-- Coq `Ulp.round_N_eq_ties`: away from ties the tie-breaking choice is
    irrelevant. -/
theorem round_N_eq_ties [Valid_exp fexp] (c1 c2 : Int → Bool) (x : ℝ)
    (h : x - round beta fexp Zfloor x ≠ round beta fexp Zceil x - x) :
    round beta fexp (Znearest c1) x = round beta fexp (Znearest c2) x := by
  rcases lt_trichotomy x
      ((round beta fexp Zfloor x + round beta fexp Zceil x) / 2) with L | L | L
  · rw [round_N_eq_DN beta fexp c1 x L, round_N_eq_DN beta fexp c2 x L]
  · exact absurd (by linarith) h
  · rw [round_N_eq_UP beta fexp c1 x L, round_N_eq_UP beta fexp c2 x L]

end Fcore_ulp

/-! ## Appendix: `ulp`/`succ`/`negligible_exp` corollaries for FIX/FLX/FLT
    — Coq `FIX.v`/`FLX.v`/`FLT.v` (deferred from LCC.Flocq.Reals.FLT because
    they need `ulp`; see that file's header). -/

section Ulp_FIX_FLX_FLT

/-- Coq `FIX.ulp_FIX`. -/
theorem ulp_FIX (beta : Radix) (emin : Int) (x : ℝ) :
    ulp beta (FIX_exp emin) x = bpow beta emin := by
  by_cases hx : x = 0
  · rcases negligible_exp_spec' (FIX_exp emin) with ⟨_, h2⟩ | ⟨n, hn1, _⟩
    · exact absurd (h2 emin) (by unfold FIX_exp; omega)
    · rw [hx, ulp_0_some beta _ hn1]
      rfl
  · rw [ulp_neq_0 beta _ x hx]
    rfl

/-- Coq `FLX.negligible_exp_FLX`. -/
theorem negligible_exp_FLX (prec : Int) [Prec_gt_0 prec] :
    negligible_exp (FLX_exp prec) = none := by
  rcases negligible_exp_spec' (FLX_exp prec) with ⟨h1, _⟩ | ⟨n, _, hn2⟩
  · exact h1
  · exfalso
    have hp := Prec_gt_0.prec_gt_0 (prec := prec)
    unfold FLX_exp at hn2
    omega

/-- Coq `FLX.ulp_FLX_0`. -/
theorem ulp_FLX_0 (beta : Radix) (prec : Int) [Prec_gt_0 prec] :
    ulp beta (FLX_exp prec) 0 = 0 :=
  ulp_0_none beta _ (negligible_exp_FLX prec)

/-- Coq `FLX.ulp_FLX_1`. -/
theorem ulp_FLX_1 (beta : Radix) (prec : Int) :
    ulp beta (FLX_exp prec) 1 = bpow beta (-prec + 1) := by
  rw [ulp_neq_0 beta _ 1 one_ne_zero]
  unfold cexp FLX_exp
  rw [mag_1]
  congr 1
  omega

/-- Coq `FLX.succ_FLX_1`. -/
theorem succ_FLX_1 (beta : Radix) (prec : Int) :
    succ beta (FLX_exp prec) 1 = 1 + bpow beta (-prec + 1) := by
  rw [succ_eq_pos beta _ 1 zero_le_one, ulp_FLX_1]

/-- Coq `FLT.negligible_exp_FLT`. -/
theorem negligible_exp_FLT (emin prec : Int) [Prec_gt_0 prec] :
    ∃ n, negligible_exp (FLT_exp emin prec) = some n ∧ n ≤ emin := by
  rcases negligible_exp_spec' (FLT_exp emin prec) with ⟨_, h2⟩ | ⟨n, hn1, hn2⟩
  · exact absurd (h2 emin) (by unfold FLT_exp; omega)
  · refine ⟨n, hn1, ?_⟩
    have hp := Prec_gt_0.prec_gt_0 (prec := prec)
    unfold FLT_exp at hn2
    omega

/-- Coq `FLT.ulp_FLT_0`. -/
theorem ulp_FLT_0 (beta : Radix) (emin prec : Int) [Prec_gt_0 prec] :
    ulp beta (FLT_exp emin prec) 0 = bpow beta emin := by
  obtain ⟨n, hn1, _⟩ := negligible_exp_FLT emin prec
  rw [ulp_0_some beta _ hn1]
  congr 1
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  have h1 : FLT_exp emin prec emin = emin := by unfold FLT_exp; omega
  have h2 := fexp_negligible_exp_eq (FLT_exp emin prec) n emin
    (negligible_exp_some _ hn1) (by unfold FLT_exp; omega)
  omega

/-- Coq `FLT.ulp_FLT_small`: below `bpow (emin + prec)` every `ulp` is the
    subnormal one. -/
theorem ulp_FLT_small (beta : Radix) (emin prec : Int) [Prec_gt_0 prec] (x : ℝ)
    (hx : |x| < bpow beta (emin + prec)) :
    ulp beta (FLT_exp emin prec) x = bpow beta emin := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact ulp_FLT_0 beta emin prec
  · rw [ulp_neq_0 beta _ x hx0]
    congr 1
    unfold cexp FLT_exp
    have h1 : bpow beta (mag beta x - 1) ≤ |x| := bpow_mag_le beta x hx0
    have h2 : mag beta x - 1 < emin + prec := lt_bpow beta (lt_of_le_of_lt h1 hx)
    omega

/-- Coq `FLT.ulp_FLT_pred_pos`. -/
theorem ulp_FLT_pred_pos (beta : Radix) (emin prec : Int) [Prec_gt_0 prec]
    (x : ℝ) (fx : generic_format beta (FLT_exp emin prec) x) (hx : 0 ≤ x) :
    ulp beta (FLT_exp emin prec) (pred beta (FLT_exp emin prec) x) =
      ulp beta (FLT_exp emin prec) x ∨
    (x = bpow beta (mag beta x - 1) ∧
      ulp beta (FLT_exp emin prec) (pred beta (FLT_exp emin prec) x) =
        ulp beta (FLT_exp emin prec) x / (beta.val : ℝ)) := by
  have hp := Prec_gt_0.prec_gt_0 (prec := prec)
  rcases hx.lt_or_eq with hx | hx0
  · have Hp : 0 ≤ pred beta (FLT_exp emin prec) x :=
      pred_ge_0 beta (FLT_exp emin prec) x hx fx
    rcases le_or_gt (bpow beta (emin + prec)) x with Hs | Hs
    · have hpredne : pred beta (FLT_exp emin prec) x ≠ 0 := by
        intro Zp
        have h1 := congrArg (succ beta (FLT_exp emin prec)) Zp
        rw [succ_pred beta _ x fx, succ_0, ulp_FLT_0 beta emin prec] at h1
        rw [h1] at Hs
        exact absurd Hs (not_le.mpr (bpow_lt beta (by omega)))
      obtain ⟨He1, He2⟩ := mag_bounds_pos beta x hx
      have hee : emin + prec < mag beta x :=
        lt_bpow beta (lt_of_le_of_lt Hs He2)
      rcases He1.lt_or_eq with Hb | Hb
      · -- x is not a power of the radix: `pred` stays in the same binade.
        left
        have hfmt : generic_format beta (FLT_exp emin prec)
            (bpow beta (mag beta x - 1)) :=
          generic_format_FLT_bpow beta emin prec _ (by omega)
        have hmagp : mag beta (pred beta (FLT_exp emin prec) x) = mag beta x :=
          mag_unique_pos beta _ _
            ⟨pred_ge_gt beta _ _ x hfmt fx Hb,
             lt_of_le_of_lt (pred_le_id beta _ x) He2⟩
        rw [ulp_neq_0 beta _ _ hpredne, ulp_neq_0 beta _ x hx.ne']
        unfold cexp
        rw [hmagp]
      · -- x = bpow (mag x - 1): `pred` drops into the binade below.
        right
        refine ⟨Hb.symm, ?_⟩
        have hfmt2 : generic_format beta (FLT_exp emin prec)
            (bpow beta (mag beta x - 2)) :=
          generic_format_FLT_bpow beta emin prec _ (by omega)
        have hmagp : mag beta (pred beta (FLT_exp emin prec) x) =
            mag beta x - 1 := by
          apply mag_unique_pos
          constructor
          · rw [show mag beta x - 1 - 1 = mag beta x - 2 by ring]
            apply pred_ge_gt beta _ _ x hfmt2 fx
            exact lt_of_lt_of_le (bpow_lt beta (by omega)) Hb.le
          · rw [Hb]
            exact pred_lt_id beta _ x hx.ne'
        rw [ulp_neq_0 beta _ _ hpredne, ulp_neq_0 beta _ x hx.ne']
        unfold cexp
        rw [hmagp]
        have h1 : FLT_exp emin prec (mag beta x - 1) = mag beta x - 1 - prec := by
          unfold FLT_exp; omega
        have h2 : FLT_exp emin prec (mag beta x) = mag beta x - prec := by
          unfold FLT_exp; omega
        rw [h1, h2, eq_div_iff (radix_pos beta).ne', ← bpow_1 beta, ← bpow_plus]
        congr 1
        omega
    · -- x entirely below `bpow (emin + prec)`: both `ulp`s are subnormal.
      left
      rw [ulp_FLT_small beta emin prec _
            (by rw [abs_of_nonneg Hp]
                exact lt_of_le_of_lt (pred_le_id beta _ x) Hs),
          ulp_FLT_small beta emin prec x (by rwa [abs_of_nonneg hx.le])]
  · left
    rw [← hx0, pred_0, ulp_opp]
    exact ulp_ulp_0 beta (FLT_exp emin prec)

end Ulp_FIX_FLX_FLT

end

end LCC.Flocq
