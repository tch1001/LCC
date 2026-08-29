/-
  LCC — Lean C Compiler
  Port of Flocq `Calc/Round.v` (Flocq 4.2.2): locations vs. rounding — the
  `inbetween_int_*`/`inbetween_float_*` mode lemmas, the `truncate`
  machinery producing canonical-exponent triples, and the
  `round_(trunc_)(sign_)any_correct` theorems that BinarySingleNaN.v's
  `binary_round_aux`/`Bdiv`/`Bsqrt` correctness proofs consume.

  Source of truth: /home/degen2/lcc/flocq/Calc/Round.v

  Conventions (on top of docs/progress/Flocq-Reals-substrate.md and
  Bracket.lean's header):
  - Names live flat in `LCC.Flocq` like the Core ports (Coq refers to them
    unqualified).  `cond_incr`, `round_N`, `round_sign_DN`, `round_sign_UP`
    are NOT redefined: the computable kernel (LCC/Flocq/Round.lean) already
    hosts them, doc-tagged with Calc/Round.v — the theorems below are about
    those very functions, which is exactly what the B2R wave needs.
    `round_UP`/`round_ZR` (absent from the kernel) are defined here.
  - Coq `Zeq_bool`/`Zle_bool`/`Zlt_bool`/`Z.even` become `decide`/`% 2`
    per the substrate conventions; `ZnearestE` is Round_NE.lean's.
  - Coq's triple-`let` statements (`let '(m', e', l') := truncate t in P`)
    are stated equation-passing style:
    `truncate t = (m', e', l') → P` with `m' e' l'` universally
    quantified — `rcases htr : truncate t` on the consumer side.
  - `truncate_FIX`/`truncate_FIX_correct` close the file (FIX_exp comes from
    FLT.lean via the Round_NE import).
-/

import LCC.Flocq.Reals.Bracket
import LCC.Flocq.Reals.Round_NE

namespace LCC.Flocq

noncomputable section

open Bracket

variable (beta : Radix) (fexp : Int → Int)

/-! ## Canonical exponents of bracketed reals — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.cexp_inbetween_float`. -/
theorem cexp_inbetween_float [Valid_exp fexp] (x : ℝ) (m e : Int) (l : Location)
    (Px : 0 < x) (Bx : inbetween_float beta m e x l)
    (He : e ≤ cexp beta fexp x ∨ e ≤ fexp (Zdigits beta m + e)) :
    cexp beta fexp x = fexp (Zdigits beta m + e) := by
  have Bx' := inbetween_float_bounds beta x m e l Bx
  have hm : 0 ≤ m := by
    have h1 : 0 < F2R (⟨m + 1, e⟩ : FlocqFloat beta) := lt_of_lt_of_le Px Bx'.2.le
    have := gt_0_F2R beta (m + 1) e h1
    omega
  rcases lt_or_eq_of_le hm with hm' | hm'
  · unfold cexp
    rw [mag_F2R_bounds_Zdigits beta x m e hm' Bx']
  · -- `m = 0`
    rw [← hm'] at Bx' He ⊢
    have hx0 : mag beta x ≤ e := by
      apply mag_le_bpow beta x e (ne_of_gt Px)
      rw [abs_of_pos Px]
      calc x < F2R (⟨0 + 1, e⟩ : FlocqFloat beta) := Bx'.2
        _ = bpow beta e := by rw [zero_add, F2R_bpow]
    rw [Zdigits_0, zero_add] at He ⊢
    unfold cexp at He ⊢
    rcases He with He | He
    · exact (((Valid_exp.valid_exp (fexp := fexp) (mag beta x)).2
        (le_trans hx0 He)).2 e He).symm
    · exact ((Valid_exp.valid_exp (fexp := fexp) e).2 He).2 (mag beta x)
        (le_trans hx0 He)

/-- Coq `Round.cexp_inbetween_float_loc_Exact`. -/
theorem cexp_inbetween_float_loc_Exact [Valid_exp fexp] (x : ℝ) (m e : Int)
    (l : Location) (Px : 0 ≤ x) (Bx : inbetween_float beta m e x l) :
    (e ≤ cexp beta fexp x ∨ l = .loc_Exact) ↔
    (e ≤ fexp (Zdigits beta m + e) ∨ l = .loc_Exact) := by
  rcases Px.lt_or_eq with Px | Px
  · constructor
    · rintro (H | H)
      · left
        rw [← cexp_inbetween_float beta fexp x m e l Px Bx (Or.inl H)]
        exact H
      · exact Or.inr H
    · rintro (H | H)
      · left
        rw [cexp_inbetween_float beta fexp x m e l Px Bx (Or.inr H)]
        exact H
      · exact Or.inr H
  · rw [← Px] at Bx
    cases Bx with
    | inbetween_Exact h =>
      constructor <;> intro _ <;> exact Or.inr rfl
    | inbetween_Inexact c hb hc =>
      exfalso
      have h1 := lt_0_F2R beta m e hb.1
      have h2 := gt_0_F2R beta (m + 1) e hb.2
      omega

/-! ## Relating location and rounding — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.inbetween_float_round`: a valid choice function on integer
    brackets computes `round`. -/
theorem inbetween_float_round (rnd : ℝ → Int) (choice : Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l)
    (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp rnd x =
      F2R (⟨choice m l, cexp beta fexp x⟩ : FlocqFloat beta) := by
  have key : rnd (scaled_mantissa beta fexp x) = choice m l := by
    apply Hc
    unfold inbetween_int
    apply inbetween_mult_reg _ _ _ _ (bpow beta (cexp beta fexp x))
      (bpow_gt_0 beta _)
    rw [scaled_mantissa_mult_bpow]
    exact Hl
  unfold round
  rw [key]

/-- Coq `Round.le_cond_incr_le` (about the kernel's `cond_incr`,
    LCC/Flocq/Round.lean). -/
theorem le_cond_incr_le (b : Bool) (m : Int) :
    m ≤ cond_incr b m ∧ cond_incr b m ≤ m + 1 := by
  cases b <;> simp [cond_incr]

/-- Coq `Round.inbetween_float_round_sign`: sign-magnitude version of
    `inbetween_float_round`. -/
theorem inbetween_float_round_sign (rnd : ℝ → Int)
    (choice : Bool → Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m |x| l →
      rnd x = cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l))
    (x : ℝ) (m : Int) (l : Location)
    (Hx : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp rnd x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l),
            cexp beta fexp x⟩ : FlocqFloat beta) := by
  have hsign : Rlt_bool (scaled_mantissa beta fexp x) 0 = Rlt_bool x 0 := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [Rlt_bool_true hx, Rlt_bool_true]
      unfold scaled_mantissa
      exact mul_neg_of_neg_of_pos hx (bpow_gt_0 beta _)
    · rw [Rlt_bool_false hx, Rlt_bool_false]
      unfold scaled_mantissa
      exact mul_nonneg hx (bpow_ge_0 beta _)
  have habs : |scaled_mantissa beta fexp x| * bpow beta (cexp beta fexp x) = |x| := by
    rw [← scaled_mantissa_abs, ← cexp_abs (beta := beta) (fexp := fexp)]
    exact scaled_mantissa_mult_bpow beta fexp |x|
  have key : rnd (scaled_mantissa beta fexp x) =
      cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l) := by
    rw [← hsign]
    apply Hc
    unfold inbetween_int
    apply inbetween_mult_reg _ _ _ _ (bpow beta (cexp beta fexp x))
      (bpow_gt_0 beta _)
    rw [habs]
    exact Hx
  unfold round
  rw [key]

/-! ## Rounding down — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.inbetween_int_DN`. -/
theorem inbetween_int_DN (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) : Zfloor x = m :=
  Zfloor_imp (inbetween_bounds _ _ (by exact_mod_cast (by omega : m < m + 1)) x l Hl)

/-- Coq `Round.inbetween_float_DN`. -/
theorem inbetween_float_DN (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp Zfloor x = F2R (⟨m, cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round beta fexp Zfloor (fun m _ => m) inbetween_int_DN x m l Hl

/-- Coq `Round.inbetween_int_DN_sign` (about the kernel's `round_sign_DN`). -/
theorem inbetween_int_DN_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m |x| l) :
    Zfloor x = cond_Zopp (Rlt_bool x 0)
      (cond_incr (round_sign_DN (Rlt_bool x 0) l) m) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Rlt_bool_true hx, abs_of_neg hx] at *
    cases Hl with
    | inbetween_Exact h =>
      rw [show x = ((-m : Int) : ℝ) by push_cast; linarith, Zfloor_IZR]
      simp [cond_Zopp, round_sign_DN, cond_incr]
    | inbetween_Inexact c hb hc =>
      have h1 : ((-(m + 1) : Int) : ℝ) ≤ x ∧ x < ((-(m + 1) + 1 : Int) : ℝ) := by
        constructor <;> push_cast at hb ⊢ <;> linarith [hb.1, hb.2]
      rw [Zfloor_imp h1]
      simp [cond_Zopp, round_sign_DN, cond_incr]
  · rw [Rlt_bool_false hx, abs_of_nonneg hx] at *
    cases Hl with
    | inbetween_Exact h =>
      rw [h, Zfloor_IZR]
      simp [cond_Zopp, round_sign_DN, cond_incr]
    | inbetween_Inexact c hb hc =>
      rw [Zfloor_imp ⟨hb.1.le, hb.2⟩]
      simp [cond_Zopp, round_sign_DN, cond_incr]

/-- Coq `Round.inbetween_float_DN_sign`. -/
theorem inbetween_float_DN_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp Zfloor x =
      F2R (⟨cond_Zopp (Rlt_bool x 0)
              (cond_incr (round_sign_DN (Rlt_bool x 0) l) m),
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round_sign beta fexp Zfloor
    (fun s m l => cond_incr (round_sign_DN s l) m) inbetween_int_DN_sign x m l Hl

/-! ## Rounding up — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.round_UP` (not in the kernel: `choice_mode` only needs the
    signed `round_sign_UP`). -/
def round_UP : Location → Bool
  | .loc_Exact => false
  | _ => true

/-- Coq `Round.inbetween_int_UP`. -/
theorem inbetween_int_UP (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) :
    Zceil x = cond_incr (round_UP l) m := by
  cases Hl with
  | inbetween_Exact h =>
    rw [h, Zceil_IZR]
    simp [round_UP, cond_incr]
  | inbetween_Inexact c hb hc =>
    have h1 : Zceil x = m + 1 :=
      Zceil_imp ⟨by push_cast at hb ⊢; linarith [hb.1], by push_cast at hb ⊢; linarith [hb.2]⟩
    rw [h1]
    simp [round_UP, cond_incr]

/-- Coq `Round.inbetween_float_UP`. -/
theorem inbetween_float_UP (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp Zceil x =
      F2R (⟨cond_incr (round_UP l) m, cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round beta fexp Zceil (fun m l => cond_incr (round_UP l) m)
    inbetween_int_UP x m l Hl

/-- Coq `Round.inbetween_int_UP_sign` (about the kernel's `round_sign_UP`). -/
theorem inbetween_int_UP_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m |x| l) :
    Zceil x = cond_Zopp (Rlt_bool x 0)
      (cond_incr (round_sign_UP (Rlt_bool x 0) l) m) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Rlt_bool_true hx, abs_of_neg hx] at *
    have hceil : Zceil x = -(Zfloor (-x)) := by
      unfold Zceil Zfloor
      rw [Int.floor_neg]
      simp
    cases Hl with
    | inbetween_Exact h =>
      rw [hceil, show -x = ((m : Int) : ℝ) from h, Zfloor_IZR]
      simp [cond_Zopp, round_sign_UP, cond_incr]
    | inbetween_Inexact c hb hc =>
      rw [hceil, Zfloor_imp ⟨hb.1.le, hb.2⟩]
      simp [cond_Zopp, round_sign_UP, cond_incr]
  · rw [Rlt_bool_false hx, abs_of_nonneg hx] at *
    cases Hl with
    | inbetween_Exact h =>
      rw [h, Zceil_IZR]
      simp [cond_Zopp, round_sign_UP, cond_incr]
    | inbetween_Inexact c hb hc =>
      have h1 : Zceil x = m + 1 :=
        Zceil_imp ⟨by push_cast at hb ⊢; linarith [hb.1], by push_cast at hb ⊢; linarith [hb.2]⟩
      rw [h1]
      simp [cond_Zopp, round_sign_UP, cond_incr]

/-- Coq `Round.inbetween_float_UP_sign`. -/
theorem inbetween_float_UP_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp Zceil x =
      F2R (⟨cond_Zopp (Rlt_bool x 0)
              (cond_incr (round_sign_UP (Rlt_bool x 0) l) m),
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round_sign beta fexp Zceil
    (fun s m l => cond_incr (round_sign_UP s l) m) inbetween_int_UP_sign x m l Hl

/-! ## Rounding toward zero — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.round_ZR` (`Zlt_bool m 0` at the call sites is
    `decide (m < 0)`). -/
def round_ZR (s : Bool) : Location → Bool
  | .loc_Exact => false
  | _ => s

/-- Coq `Round.inbetween_int_ZR`. -/
theorem inbetween_int_ZR (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) :
    Ztrunc x = cond_incr (round_ZR (decide (m < 0)) l) m := by
  cases Hl with
  | inbetween_Exact h =>
    rw [h, Ztrunc_IZR]
    simp [round_ZR, cond_incr]
  | inbetween_Inexact c hb hc =>
    have hfl : Zfloor x = m := Zfloor_imp ⟨hb.1.le, hb.2⟩
    have hcl : Zceil x = m + 1 :=
      Zceil_imp ⟨by push_cast at hb ⊢; linarith [hb.1], by push_cast at hb ⊢; linarith [hb.2]⟩
    rcases le_or_gt 0 m with hm | hm
    · -- `0 ≤ m`: `x > 0`, truncation is the floor
      have hx : 0 ≤ x := by
        have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith [hb.1]
      rw [Ztrunc_floor hx, hfl]
      simp [round_ZR, cond_incr, not_lt.mpr hm]
    · -- `m < 0`: `x < 0`, truncation is the ceiling
      have hx : x ≤ 0 := by
        have : ((m + 1 : Int) : ℝ) ≤ ((0 : Int) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 0)
        push_cast at this hb ⊢
        linarith [hb.2]
      rw [Ztrunc_ceil hx, hcl]
      simp [round_ZR, cond_incr, hm]

/-- Coq `Round.inbetween_float_ZR`. -/
theorem inbetween_float_ZR (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp Ztrunc x =
      F2R (⟨cond_incr (round_ZR (decide (m < 0)) l) m,
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round beta fexp Ztrunc
    (fun m l => cond_incr (round_ZR (decide (m < 0)) l) m)
    inbetween_int_ZR x m l Hl

/-- Coq `Round.inbetween_int_ZR_sign`. -/
theorem inbetween_int_ZR_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m |x| l) :
    Ztrunc x = cond_Zopp (Rlt_bool x 0) m := by
  have hb := inbetween_bounds _ _
    (by exact_mod_cast (by omega : m < m + 1)) _ l Hl
  rcases lt_or_ge x 0 with hx | hx
  · rw [Rlt_bool_true hx, Ztrunc_ceil hx.le]
    rw [abs_of_neg hx] at hb
    have hceil : Zceil x = -(Zfloor (-x)) := by
      unfold Zceil Zfloor
      rw [Int.floor_neg]
      simp
    rw [hceil, Zfloor_imp ⟨hb.1, hb.2⟩]
    simp [cond_Zopp]
  · rw [Rlt_bool_false hx, Ztrunc_floor hx]
    rw [abs_of_nonneg hx] at hb
    rw [Zfloor_imp ⟨hb.1, hb.2⟩]
    simp [cond_Zopp]

/-- Coq `Round.inbetween_float_ZR_sign`. -/
theorem inbetween_float_ZR_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp Ztrunc x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) m, cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round_sign beta fexp Ztrunc (fun _ m _ => m)
    inbetween_int_ZR_sign x m l Hl

/-! ## Rounding to nearest — Coq `Fcalc_round_fexp` (about the kernel's
    `round_N`) -/

/-- Coq `Round.inbetween_int_N`. -/
theorem inbetween_int_N (choice : Int → Bool) (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) :
    Znearest choice x = cond_incr (round_N (choice m) l) m := by
  cases Hl with
  | inbetween_Exact h =>
    rw [h, Zrnd_IZR (rnd := Znearest choice)]
    simp [round_N, cond_incr]
  | inbetween_Inexact c hb hc =>
    have hfl : Zfloor x = m := Zfloor_imp ⟨hb.1.le, hb.2⟩
    have hcl : Zceil x = m + 1 :=
      Zceil_imp ⟨by push_cast at hb ⊢; linarith [hb.1], by push_cast at hb ⊢; linarith [hb.2]⟩
    have hmid : Rcompare (x - (m : ℝ)) (1/2) = c := by
      have h := Rcompare_plus_r ((m : ℝ)) (x - (m : ℝ)) (1/2)
      rw [show x - (m : ℝ) + (m : ℝ) = x by ring,
          show (1 : ℝ)/2 + (m : ℝ) = ((m : ℝ) + ((m + 1 : Int) : ℝ))/2 by push_cast; ring] at h
      exact h.symm.trans hc
    cases c with
    | lt =>
      have h1 : x - ((Zfloor x : Int) : ℝ) < 1/2 := by
        rw [hfl]; exact Rcompare_Lt_inv hmid
      rw [Znearest_eq_DN choice h1, hfl]
      simp [round_N, cond_incr]
    | eq =>
      have h1 : x - ((Zfloor x : Int) : ℝ) = 1/2 := by
        rw [hfl]; exact Rcompare_Eq_inv hmid
      rw [Znearest_eq_mid choice h1, hfl, hcl]
      cases hch : choice m <;> simp [round_N, cond_incr, hch]
    | gt =>
      have h1 : 1/2 < x - ((Zfloor x : Int) : ℝ) := by
        rw [hfl]; exact Rcompare_Gt_inv hmid
      rw [Znearest_eq_UP choice h1, hcl]
      simp [round_N, cond_incr]

/-- Coq `Round.inbetween_int_N_sign`. -/
theorem inbetween_int_N_sign (choice : Int → Bool) (x : ℝ) (m : Int)
    (l : Location) (Hl : inbetween_int m |x| l) :
    Znearest choice x = cond_Zopp (Rlt_bool x 0)
      (cond_incr (round_N (if Rlt_bool x 0 then !(choice (-(m + 1)))
                           else choice m) l) m) := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [Rlt_bool_true hx, abs_of_neg hx] at *
    have hopp : Znearest choice x = -(Znearest (fun t => !(choice (-(t + 1)))) (-x)) := by
      have h := Znearest_opp choice (-x)
      rwa [neg_neg] at h
    rw [hopp, inbetween_int_N (fun t => !(choice (-(t + 1)))) (-x) m l Hl]
    simp [cond_Zopp]
  · rw [Rlt_bool_false hx, abs_of_nonneg hx] at *
    rw [inbetween_int_N choice x m l Hl]
    simp [cond_Zopp]

/-! ### Nearest-even — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.inbetween_int_NE` (`negb (Z.even m)` is `!(m % 2 == 0)`,
    matching `ZnearestE`'s tie-break, Round_NE.lean). -/
theorem inbetween_int_NE (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) :
    ZnearestE x = cond_incr (round_N (!(m % 2 == 0)) l) m :=
  inbetween_int_N (fun t => !(t % 2 == 0)) x m l Hl

/-- Coq `Round.inbetween_float_NE`. -/
theorem inbetween_float_NE (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp ZnearestE x =
      F2R (⟨cond_incr (round_N (!(m % 2 == 0)) l) m,
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round beta fexp ZnearestE
    (fun m l => cond_incr (round_N (!(m % 2 == 0)) l) m)
    inbetween_int_NE x m l Hl

/-- Coq `Round.inbetween_int_NE_sign`. -/
theorem inbetween_int_NE_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m |x| l) :
    ZnearestE x = cond_Zopp (Rlt_bool x 0)
      (cond_incr (round_N (!(m % 2 == 0)) l) m) := by
  refine (inbetween_int_N_sign (fun t => !(t % 2 == 0)) x m l Hl).trans ?_
  cases hb : Rlt_bool x 0
  · rw [if_neg Bool.false_ne_true]
  · rw [if_pos rfl]
    simp only [Bool.not_not]
    by_cases hm : m % 2 = 0
    · have h2 : (-(m + 1)) % 2 = 1 := by omega
      rw [h2, hm]
      rfl
    · have hm1 : m % 2 = 1 := by omega
      have h2 : (-(m + 1)) % 2 = 0 := by omega
      rw [h2, hm1]
      rfl

/-- Coq `Round.inbetween_float_NE_sign`. -/
theorem inbetween_float_NE_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp ZnearestE x =
      F2R (⟨cond_Zopp (Rlt_bool x 0)
              (cond_incr (round_N (!(m % 2 == 0)) l) m),
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round_sign beta fexp ZnearestE
    (fun _ m l => cond_incr (round_N (!(m % 2 == 0)) l) m)
    inbetween_int_NE_sign x m l Hl

/-! ### Nearest-away — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.inbetween_int_NA` (`Zle_bool 0 m` is `decide (0 ≤ m)`). -/
theorem inbetween_int_NA (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m x l) :
    ZnearestA x = cond_incr (round_N (decide (0 ≤ m)) l) m := by
  unfold ZnearestA
  exact inbetween_int_N (fun t => decide (0 ≤ t)) x m l Hl

/-- Coq `Round.inbetween_float_NA`. -/
theorem inbetween_float_NA (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) x l) :
    round beta fexp ZnearestA x =
      F2R (⟨cond_incr (round_N (decide (0 ≤ m)) l) m,
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round beta fexp ZnearestA
    (fun m l => cond_incr (round_N (decide (0 ≤ m)) l) m)
    inbetween_int_NA x m l Hl

/-- Coq `Round.inbetween_int_NA_sign`. -/
theorem inbetween_int_NA_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_int m |x| l) :
    ZnearestA x = cond_Zopp (Rlt_bool x 0) (cond_incr (round_N true l) m) := by
  have hm : 0 ≤ m := by
    have hb := inbetween_bounds _ _
      (by exact_mod_cast (by omega : m < m + 1)) _ l Hl
    have h1 : (0 : ℝ) < ((m + 1 : Int) : ℝ) := lt_of_le_of_lt (abs_nonneg x) hb.2
    have : (0 : Int) < m + 1 := by exact_mod_cast h1
    omega
  unfold ZnearestA
  refine (inbetween_int_N_sign (fun t => decide (0 ≤ t)) x m l Hl).trans ?_
  cases hb : Rlt_bool x 0
  · rw [if_neg Bool.false_ne_true, decide_eq_true hm]
  · have h1 : ¬(0 ≤ -(m + 1)) := by omega
    rw [if_pos rfl, decide_eq_false h1]
    rfl

/-- Coq `Round.inbetween_float_NA_sign`. -/
theorem inbetween_float_NA_sign (x : ℝ) (m : Int) (l : Location)
    (Hl : inbetween_float beta m (cexp beta fexp x) |x| l) :
    round beta fexp ZnearestA x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) (cond_incr (round_N true l) m),
            cexp beta fexp x⟩ : FlocqFloat beta) :=
  inbetween_float_round_sign beta fexp ZnearestA
    (fun _ m l => cond_incr (round_N true l) m)
    inbetween_int_NA_sign x m l Hl

/-! ## Truncating triples to canonical exponents — Coq `Fcalc_round_fexp` -/

/-- Coq `Round.truncate_aux`: shift a `(mantissa, exponent, location)` triple
    `k` digits to the right (`Z.div`/`Z.modulo` are `ediv`/`emod`; the
    divisor `beta^k` is positive, so they agree with Coq). -/
def truncate_aux (t : Int × Int × Location) (k : Int) : Int × Int × Location :=
  match t with
  | (m, e, l) =>
    let p := Zpower beta.val k
    (m / p, e + k, Bracket.new_location p (m % p) l)

/-- Coq `Round.truncate_aux_comp`: shifting composes. -/
theorem truncate_aux_comp (t : Int × Int × Location) (k1 k2 : Int)
    (Hk1 : 0 < k1) (Hk2 : 0 < k2) :
    truncate_aux beta t (k1 + k2) = truncate_aux beta (truncate_aux beta t k1) k2 := by
  obtain ⟨m, e, l⟩ := t
  obtain ⟨x, Hx⟩ := inbetween_float_ex beta m e l
  have B1 := inbetween_float_new_location beta x m e l k1 Hk1 Hx
  have B3 := inbetween_float_new_location beta x m e l (k1 + k2) (by omega) Hx
  have B2 := inbetween_float_new_location beta x _ _ _ k2 Hk2 B1
  rw [show e + (k1 + k2) = e + k1 + k2 by ring] at B3
  have H := inbetween_float_unique beta x (e + k1 + k2) _ _ _ _ B2 B3
  simp only [truncate_aux, Prod.mk.injEq]
  exact ⟨H.1.symm, by ring, H.2.symm⟩

/-- Coq `Round.truncate`: truncate a triple to the format's canonical
    exponent (assuming the triple has enough precision). -/
def truncate (t : Int × Int × Location) : Int × Int × Location :=
  match t with
  | (m, e, l) =>
    let k := fexp (Zdigits beta m + e) - e
    if 0 < k then truncate_aux beta (m, e, l) k else (m, e, l)

/-- Coq `Round.truncate_0` (equation-passing style for Coq's triple-`let`). -/
theorem truncate_0 (e : Int) (l : Location) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (0, e, l) = (m', e', l')) : m' = 0 := by
  simp only [truncate] at ht
  by_cases hk : 0 < fexp (Zdigits beta 0 + e) - e
  · rw [if_pos hk] at ht
    simp only [truncate_aux, Prod.mk.injEq] at ht
    rw [← ht.1, Int.zero_ediv]
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    exact ht.1.symm

/-- Coq `Round.generic_format_truncate`. -/
theorem generic_format_truncate [Valid_exp fexp] (m e : Int) (l : Location)
    (Hm : 0 ≤ m) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    generic_format beta fexp (F2R (⟨m', e'⟩ : FlocqFloat beta)) := by
  simp only [truncate] at ht
  by_cases hk : 0 < fexp (Zdigits beta m + e) - e
  · rw [if_pos hk] at ht
    simp only [truncate_aux, Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    apply generic_format_F2R
    intro Hd
    have hkd : fexp (Zdigits beta m + e) - e ≤ Zdigits beta m := by
      by_contra hcon
      apply Hd
      have h5 : |m| < Zpower beta.val (fexp (Zdigits beta m + e) - e) :=
        Zpower_gt_Zdigits beta _ m (by omega)
      rw [abs_of_nonneg Hm] at h5
      exact Int.ediv_eq_zero_of_lt Hm h5
    unfold cexp
    rw [mag_F2R_Zdigits beta _ _ Hd,
        Zdigits_div_Zpower beta m _ Hm ⟨hk.le, hkd⟩,
        show Zdigits beta m - (fexp (Zdigits beta m + e) - e) +
              (e + (fexp (Zdigits beta m + e) - e)) = Zdigits beta m + e by ring]
    omega
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    rcases Hm.lt_or_eq with hm' | hm'
    · apply generic_format_F2R
      intro _
      unfold cexp
      rw [mag_F2R_Zdigits beta m e (by omega)]
      omega
    · rw [← hm', F2R_0]
      exact generic_format_0 beta fexp

/-- Coq `Round.truncate_correct_format`: truncating an exact representable
    float yields it at its canonical exponent. -/
theorem truncate_correct_format [Valid_exp fexp] (m e : Int) (Hm : m ≠ 0)
    (Fx : generic_format beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)))
    (He : e ≤ fexp (Zdigits beta m + e)) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, .loc_Exact) = (m', e', l')) :
    F2R (⟨m, e⟩ : FlocqFloat beta) = F2R (⟨m', e'⟩ : FlocqFloat beta) ∧
    e' = cexp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) := by
  have Hc : cexp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) =
      fexp (Zdigits beta m + e) := by
    unfold cexp
    rw [mag_F2R_Zdigits beta m e Hm]
  simp only [truncate] at ht
  by_cases hk : 0 < fexp (Zdigits beta m + e) - e
  · rw [if_pos hk] at ht
    simp only [truncate_aux, Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    have hp0 : (0 : Int) < Zpower beta.val (fexp (Zdigits beta m + e) - e) :=
      Zpower_gt_0 beta _ (by omega)
    refine ⟨?_, by omega⟩
    -- the scaled mantissa is the integer `m / beta^k`
    have hce : cexp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) =
        e + (fexp (Zdigits beta m + e) - e) := by omega
    have hsm : scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) =
        (m : ℝ) / ((Zpower beta.val (fexp (Zdigits beta m + e) - e) : Int) : ℝ) := by
      unfold scaled_mantissa
      rw [hce]
      unfold F2R
      simp only
      rw [mul_assoc, ← bpow_plus,
          show e + -(e + (fexp (Zdigits beta m + e) - e)) =
            -(fexp (Zdigits beta m + e) - e) by ring,
          bpow_opp, IZR_Zpower beta (by omega : (0:Int) ≤ fexp (Zdigits beta m + e) - e),
          div_eq_mul_inv]
    have hzt : Ztrunc (scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta))) =
        m / Zpower beta.val (fexp (Zdigits beta m + e) - e) := by
      have h1 : Zfloor (scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta))) =
          Ztrunc (scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta))) := by
        conv_lhs => rw [scaled_mantissa_generic beta fexp _ Fx]
        exact Zfloor_IZR _
      rw [← h1, hsm, Zfloor_div m _ (by omega),
          Int.fdiv_eq_ediv_of_nonneg m hp0.le]
    conv_lhs => rw [Fx]
    rw [hzt, hce]
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    exact ⟨rfl, by omega⟩

/-- Coq `Round.truncate_correct_partial'`. -/
theorem truncate_correct_partial' [Valid_exp fexp] (x : ℝ) (m e : Int)
    (l : Location) (Hx : 0 < x) (H1 : inbetween_float beta m e x l)
    (H2 : e ≤ cexp beta fexp x) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    inbetween_float beta m' e' x l' ∧ e' = cexp beta fexp x := by
  have hce := cexp_inbetween_float beta fexp x m e l Hx H1 (Or.inl H2)
  simp only [truncate] at ht
  by_cases hk : 0 < fexp (Zdigits beta m + e) - e
  · rw [if_pos hk] at ht
    simp only [truncate_aux, Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    subst h3
    exact ⟨inbetween_float_new_location beta x m e l _ hk H1, by omega⟩
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    subst h3
    exact ⟨H1, by omega⟩

/-- Coq `Round.truncate_correct_partial`. -/
theorem truncate_correct_partial [Valid_exp fexp] (x : ℝ) (m e : Int)
    (l : Location) (Hx : 0 < x) (H1 : inbetween_float beta m e x l)
    (H2 : e ≤ fexp (Zdigits beta m + e)) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    inbetween_float beta m' e' x l' ∧ e' = cexp beta fexp x := by
  have H2' : e ≤ cexp beta fexp x := by
    rw [cexp_inbetween_float beta fexp x m e l Hx H1 (Or.inr H2)]
    exact H2
  exact truncate_correct_partial' beta fexp x m e l Hx H1 H2' m' e' l' ht

/-- Coq `Round.truncate_correct'`. -/
theorem truncate_correct' [Valid_exp fexp] (x : ℝ) (m e : Int) (l : Location)
    (Hx : 0 ≤ x) (H1 : inbetween_float beta m e x l)
    (H2 : e ≤ cexp beta fexp x ∨ l = .loc_Exact) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    inbetween_float beta m' e' x l' ∧
    (e' = cexp beta fexp x ∨ (l' = .loc_Exact ∧ generic_format beta fexp x)) := by
  rcases Hx.lt_or_eq with Hx' | Hx'
  · rcases le_or_gt e (fexp (Zdigits beta m + e)) with H3 | H3
    · have h := truncate_correct_partial beta fexp x m e l Hx' H1 H3 m' e' l' ht
      exact ⟨h.1, Or.inl h.2⟩
    · rcases H2 with H2 | H2
      · have h := truncate_correct_partial' beta fexp x m e l Hx' H1 H2 m' e' l' ht
        exact ⟨h.1, Or.inl h.2⟩
      · subst H2
        simp only [truncate] at ht
        rw [if_neg (by omega)] at ht
        simp only [Prod.mk.injEq] at ht
        obtain ⟨h1, h2, h3⟩ := ht
        subst h1
        subst h2
        subst h3
        refine ⟨H1, Or.inr ⟨rfl, ?_⟩⟩
        cases H1 with
        | inbetween_Exact hx =>
          rw [hx]
          apply generic_format_F2R
          intro hm0
          unfold cexp
          rw [mag_F2R_Zdigits beta m e hm0]
          omega
  · rw [← Hx'] at H1 ⊢
    have hm0 : m = 0 := by
      have hb := inbetween_float_bounds beta 0 m e l H1
      have h1 := le_0_F2R beta m e hb.1
      have h2 := gt_0_F2R beta (m + 1) e hb.2
      omega
    subst hm0
    have hl : l = .loc_Exact := by
      cases H1 with
      | inbetween_Exact _ => rfl
      | inbetween_Inexact c hb _ =>
        exfalso
        have := lt_0_F2R beta 0 e hb.1
        omega
    subst hl
    simp only [truncate] at ht
    by_cases hk : 0 < fexp (Zdigits beta 0 + e) - e
    · rw [if_pos hk] at ht
      simp only [truncate_aux, Prod.mk.injEq] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      rw [Int.zero_ediv] at h1
      rw [Int.zero_emod] at h3
      have hnl : Bracket.new_location
          (Zpower beta.val (fexp (Zdigits beta 0 + e) - e)) 0 .loc_Exact =
          .loc_Exact := by
        unfold Bracket.new_location Bracket.new_location_even
            Bracket.new_location_odd
        split_ifs <;> first | rfl | omega
      rw [hnl] at h3
      subst h1
      subst h2
      subst h3
      refine ⟨?_, Or.inr ⟨rfl, generic_format_0 beta fexp⟩⟩
      exact .inbetween_Exact (F2R_0 beta _).symm
    · rw [if_neg hk] at ht
      simp only [Prod.mk.injEq] at ht
      obtain ⟨h1, h2, h3⟩ := ht
      subst h1
      subst h2
      subst h3
      exact ⟨H1, Or.inr ⟨rfl, generic_format_0 beta fexp⟩⟩

/-- Coq `Round.truncate_correct`. -/
theorem truncate_correct [Valid_exp fexp] (x : ℝ) (m e : Int) (l : Location)
    (Hx : 0 ≤ x) (H1 : inbetween_float beta m e x l)
    (H2 : e ≤ fexp (Zdigits beta m + e) ∨ l = .loc_Exact) (m' e' : Int)
    (l' : Location) (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    inbetween_float beta m' e' x l' ∧
    (e' = cexp beta fexp x ∨ (l' = .loc_Exact ∧ generic_format beta fexp x)) := by
  have H2' := (cexp_inbetween_float_loc_Exact beta fexp x m e l Hx H1).mpr H2
  exact truncate_correct' beta fexp x m e l Hx H1 H2' m' e' l' ht

/-! ## Generic rounding correctness — Coq sections `round_dir` and
    `round_dir_sign` (`rnd`, `choice` and the validity hypothesis
    `inbetween_int_valid` are the sections' variables). -/

/-- Coq `Round.round_any_correct`. -/
theorem round_any_correct (rnd : ℝ → Int) [Valid_rnd rnd]
    (choice : Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l)
    (x : ℝ) (m e : Int) (l : Location) (Hin : inbetween_float beta m e x l)
    (He : e = cexp beta fexp x ∨ (l = .loc_Exact ∧ generic_format beta fexp x)) :
    round beta fexp rnd x = F2R (⟨choice m l, e⟩ : FlocqFloat beta) := by
  rcases He with He | ⟨Hl, Hf⟩
  · subst He
    exact inbetween_float_round beta fexp rnd choice Hc x m l Hin
  · subst Hl
    cases Hin with
    | inbetween_Exact hx =>
      have hch : choice m .loc_Exact = m := by
        rw [← Hc ((m : Int) : ℝ) m .loc_Exact
              (Bracket.inbetween.inbetween_Exact rfl)]
        exact Zrnd_IZR (rnd := rnd) m
      rw [hch, ← hx]
      exact round_generic beta fexp rnd x Hf

/-- Coq `Round.round_trunc_any_correct`: truncating a triple is sufficient
    for rounding. -/
theorem round_trunc_any_correct [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (choice : Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l)
    (x : ℝ) (m e : Int) (l : Location) (Hx : 0 ≤ x)
    (Hl : inbetween_float beta m e x l)
    (He : e ≤ fexp (Zdigits beta m + e) ∨ l = .loc_Exact) (m' e' : Int)
    (l' : Location) (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    round beta fexp rnd x = F2R (⟨choice m' l', e'⟩ : FlocqFloat beta) := by
  have h := truncate_correct beta fexp x m e l Hx Hl He m' e' l' ht
  exact round_any_correct beta fexp rnd choice Hc x m' e' l' h.1 h.2

/-- Coq `Round.round_trunc_any_correct'`. -/
theorem round_trunc_any_correct' [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (choice : Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m x l → rnd x = choice m l)
    (x : ℝ) (m e : Int) (l : Location) (Hx : 0 ≤ x)
    (Hl : inbetween_float beta m e x l)
    (He : e ≤ cexp beta fexp x ∨ l = .loc_Exact) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    round beta fexp rnd x = F2R (⟨choice m' l', e'⟩ : FlocqFloat beta) := by
  have h := truncate_correct' beta fexp x m e l Hx Hl He m' e' l' ht
  exact round_any_correct beta fexp rnd choice Hc x m' e' l' h.1 h.2

/-- Coq `Round.round_sign_any_correct`. -/
theorem round_sign_any_correct (rnd : ℝ → Int) [Valid_rnd rnd]
    (choice : Bool → Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m |x| l →
      rnd x = cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l))
    (x : ℝ) (m e : Int) (l : Location) (Hin : inbetween_float beta m e |x| l)
    (He : e = cexp beta fexp x ∨ (l = .loc_Exact ∧ generic_format beta fexp x)) :
    round beta fexp rnd x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l), e⟩ :
        FlocqFloat beta) := by
  rcases He with He | ⟨Hl, Hf⟩
  · subst He
    exact inbetween_float_round_sign beta fexp rnd choice Hc x m l Hin
  · subst Hl
    cases Hin with
    | inbetween_Exact hx =>
      rcases lt_or_ge x 0 with hx0 | hx0
      · rw [Rlt_bool_true hx0]
        have hm : 0 < m := by
          have h0 : 0 < |x| := abs_pos.mpr (ne_of_lt hx0)
          rw [hx] at h0
          exact gt_0_F2R beta m e h0
        have hneg : ((-m : Int) : ℝ) < 0 := by
          exact_mod_cast (by omega : -m < (0 : Int))
        have hch : choice true m .loc_Exact = m := by
          have hib : inbetween_int m |((-m : Int) : ℝ)| .loc_Exact := by
            apply Bracket.inbetween.inbetween_Exact
            push_cast
            rw [abs_neg, abs_of_pos (by exact_mod_cast hm : (0:ℝ) < (m:ℝ))]
          have h1 := Hc ((-m : Int) : ℝ) m .loc_Exact hib
          rw [Zrnd_IZR (rnd := rnd), Rlt_bool_true hneg] at h1
          simp [cond_Zopp] at h1
          omega
        rw [hch, show cond_Zopp true m = -m from rfl]
        have hxeq : x = F2R (⟨-m, e⟩ : FlocqFloat beta) := by
          rw [F2R_Zopp, ← hx, abs_of_neg hx0]
          ring
        rw [← hxeq]
        exact round_generic beta fexp rnd x Hf
      · rw [Rlt_bool_false hx0]
        have hm : 0 ≤ m := by
          have h0 : 0 ≤ |x| := abs_nonneg x
          rw [hx] at h0
          exact ge_0_F2R beta m e h0
        have hch : choice false m .loc_Exact = m := by
          have hib : inbetween_int m |((m : Int) : ℝ)| .loc_Exact := by
            apply Bracket.inbetween.inbetween_Exact
            rw [abs_of_nonneg (by exact_mod_cast hm : (0:ℝ) ≤ (m:ℝ))]
          have h1 := Hc ((m : Int) : ℝ) m .loc_Exact hib
          rw [Zrnd_IZR (rnd := rnd),
              Rlt_bool_false (by exact_mod_cast hm : (0:ℝ) ≤ ((m : Int) : ℝ))] at h1
          simp [cond_Zopp] at h1
          omega
        rw [hch, show cond_Zopp false m = m from rfl]
        have hxeq : x = F2R (⟨m, e⟩ : FlocqFloat beta) := by
          rw [← hx, abs_of_nonneg hx0]
        rw [← hxeq]
        exact round_generic beta fexp rnd x Hf

/-- Coq `Round.round_trunc_sign_any_correct'`. -/
theorem round_trunc_sign_any_correct' [Valid_exp fexp] (rnd : ℝ → Int)
    [Valid_rnd rnd] (choice : Bool → Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m |x| l →
      rnd x = cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l))
    (x : ℝ) (m e : Int) (l : Location) (Hl : inbetween_float beta m e |x| l)
    (He : e ≤ cexp beta fexp x ∨ l = .loc_Exact) (m' e' : Int) (l' : Location)
    (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    round beta fexp rnd x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m' l'), e'⟩ :
        FlocqFloat beta) := by
  have He' : e ≤ cexp beta fexp |x| ∨ l = .loc_Exact := by
    rwa [cexp_abs]
  have h := truncate_correct' beta fexp |x| m e l (abs_nonneg x) Hl He' m' e' l' ht
  apply round_sign_any_correct beta fexp rnd choice Hc x m' e' l' h.1
  rcases h.2 with h2 | ⟨h2, h3⟩
  · rw [cexp_abs] at h2
    exact Or.inl h2
  · exact Or.inr ⟨h2, generic_format_abs_inv beta fexp x h3⟩

/-- Coq `Round.round_trunc_sign_any_correct`. -/
theorem round_trunc_sign_any_correct [Valid_exp fexp] (rnd : ℝ → Int)
    [Valid_rnd rnd] (choice : Bool → Int → Location → Int)
    (Hc : ∀ x m l, inbetween_int m |x| l →
      rnd x = cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m l))
    (x : ℝ) (m e : Int) (l : Location) (Hl : inbetween_float beta m e |x| l)
    (He : e ≤ fexp (Zdigits beta m + e) ∨ l = .loc_Exact) (m' e' : Int)
    (l' : Location) (ht : truncate beta fexp (m, e, l) = (m', e', l')) :
    round beta fexp rnd x =
      F2R (⟨cond_Zopp (Rlt_bool x 0) (choice (Rlt_bool x 0) m' l'), e'⟩ :
        FlocqFloat beta) := by
  have He' := (cexp_inbetween_float_loc_Exact beta fexp |x| m e l
    (abs_nonneg x) Hl).mpr He
  rw [cexp_abs] at He'
  exact round_trunc_sign_any_correct' beta fexp rnd choice Hc x m e l Hl He'
    m' e' l' ht

/-! ## Instances for the usual rounding modes — Coq `Calc/Round.v`,
    "Instances of the theorems above".  Coq states them as `Definition`s
    applying the generic theorems; so do we (their types are the fully
    quantified correctness statements). -/

/-- Coq `Round.round_DN_correct`. -/
def round_DN_correct :=
  round_any_correct beta fexp Zfloor (fun m _ => m) inbetween_int_DN

/-- Coq `Round.round_trunc_DN_correct`. -/
def round_trunc_DN_correct [Valid_exp fexp] :=
  round_trunc_any_correct beta fexp Zfloor (fun m _ => m) inbetween_int_DN

/-- Coq `Round.round_trunc_DN_correct'`. -/
def round_trunc_DN_correct' [Valid_exp fexp] :=
  round_trunc_any_correct' beta fexp Zfloor (fun m _ => m) inbetween_int_DN

/-- Coq `Round.round_sign_DN_correct`. -/
def round_sign_DN_correct :=
  round_sign_any_correct beta fexp Zfloor
    (fun s m l => cond_incr (round_sign_DN s l) m) inbetween_int_DN_sign

/-- Coq `Round.round_trunc_sign_DN_correct`. -/
def round_trunc_sign_DN_correct [Valid_exp fexp] :=
  round_trunc_sign_any_correct beta fexp Zfloor
    (fun s m l => cond_incr (round_sign_DN s l) m) inbetween_int_DN_sign

/-- Coq `Round.round_trunc_sign_DN_correct'`. -/
def round_trunc_sign_DN_correct' [Valid_exp fexp] :=
  round_trunc_sign_any_correct' beta fexp Zfloor
    (fun s m l => cond_incr (round_sign_DN s l) m) inbetween_int_DN_sign

/-- Coq `Round.round_UP_correct`. -/
def round_UP_correct :=
  round_any_correct beta fexp Zceil
    (fun m l => cond_incr (round_UP l) m) inbetween_int_UP

/-- Coq `Round.round_trunc_UP_correct`. -/
def round_trunc_UP_correct [Valid_exp fexp] :=
  round_trunc_any_correct beta fexp Zceil
    (fun m l => cond_incr (round_UP l) m) inbetween_int_UP

/-- Coq `Round.round_trunc_UP_correct'`. -/
def round_trunc_UP_correct' [Valid_exp fexp] :=
  round_trunc_any_correct' beta fexp Zceil
    (fun m l => cond_incr (round_UP l) m) inbetween_int_UP

/-- Coq `Round.round_sign_UP_correct`. -/
def round_sign_UP_correct :=
  round_sign_any_correct beta fexp Zceil
    (fun s m l => cond_incr (round_sign_UP s l) m) inbetween_int_UP_sign

/-- Coq `Round.round_trunc_sign_UP_correct`. -/
def round_trunc_sign_UP_correct [Valid_exp fexp] :=
  round_trunc_sign_any_correct beta fexp Zceil
    (fun s m l => cond_incr (round_sign_UP s l) m) inbetween_int_UP_sign

/-- Coq `Round.round_trunc_sign_UP_correct'`. -/
def round_trunc_sign_UP_correct' [Valid_exp fexp] :=
  round_trunc_sign_any_correct' beta fexp Zceil
    (fun s m l => cond_incr (round_sign_UP s l) m) inbetween_int_UP_sign

/-- Coq `Round.round_ZR_correct`. -/
def round_ZR_correct :=
  round_any_correct beta fexp Ztrunc
    (fun m l => cond_incr (round_ZR (decide (m < 0)) l) m) inbetween_int_ZR

/-- Coq `Round.round_trunc_ZR_correct`. -/
def round_trunc_ZR_correct [Valid_exp fexp] :=
  round_trunc_any_correct beta fexp Ztrunc
    (fun m l => cond_incr (round_ZR (decide (m < 0)) l) m) inbetween_int_ZR

/-- Coq `Round.round_trunc_ZR_correct'`. -/
def round_trunc_ZR_correct' [Valid_exp fexp] :=
  round_trunc_any_correct' beta fexp Ztrunc
    (fun m l => cond_incr (round_ZR (decide (m < 0)) l) m) inbetween_int_ZR

/-- Coq `Round.round_sign_ZR_correct`. -/
def round_sign_ZR_correct :=
  round_sign_any_correct beta fexp Ztrunc (fun _ m _ => m) inbetween_int_ZR_sign

/-- Coq `Round.round_trunc_sign_ZR_correct`. -/
def round_trunc_sign_ZR_correct [Valid_exp fexp] :=
  round_trunc_sign_any_correct beta fexp Ztrunc (fun _ m _ => m)
    inbetween_int_ZR_sign

/-- Coq `Round.round_trunc_sign_ZR_correct'`. -/
def round_trunc_sign_ZR_correct' [Valid_exp fexp] :=
  round_trunc_sign_any_correct' beta fexp Ztrunc (fun _ m _ => m)
    inbetween_int_ZR_sign

/-- Coq `Round.round_NE_correct`. -/
def round_NE_correct :=
  round_any_correct beta fexp ZnearestE
    (fun m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE

/-- Coq `Round.round_trunc_NE_correct`. -/
def round_trunc_NE_correct [Valid_exp fexp] :=
  round_trunc_any_correct beta fexp ZnearestE
    (fun m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE

/-- Coq `Round.round_trunc_NE_correct'`. -/
def round_trunc_NE_correct' [Valid_exp fexp] :=
  round_trunc_any_correct' beta fexp ZnearestE
    (fun m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE

/-- Coq `Round.round_sign_NE_correct`. -/
def round_sign_NE_correct :=
  round_sign_any_correct beta fexp ZnearestE
    (fun _ m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE_sign

/-- Coq `Round.round_trunc_sign_NE_correct`. -/
def round_trunc_sign_NE_correct [Valid_exp fexp] :=
  round_trunc_sign_any_correct beta fexp ZnearestE
    (fun _ m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE_sign

/-- Coq `Round.round_trunc_sign_NE_correct'`. -/
def round_trunc_sign_NE_correct' [Valid_exp fexp] :=
  round_trunc_sign_any_correct' beta fexp ZnearestE
    (fun _ m l => cond_incr (round_N (!(m % 2 == 0)) l) m) inbetween_int_NE_sign

/-- Coq `Round.round_NA_correct`. -/
def round_NA_correct :=
  round_any_correct beta fexp ZnearestA
    (fun m l => cond_incr (round_N (decide (0 ≤ m)) l) m) inbetween_int_NA

/-- Coq `Round.round_trunc_NA_correct`. -/
def round_trunc_NA_correct [Valid_exp fexp] :=
  round_trunc_any_correct beta fexp ZnearestA
    (fun m l => cond_incr (round_N (decide (0 ≤ m)) l) m) inbetween_int_NA

/-- Coq `Round.round_trunc_NA_correct'`. -/
def round_trunc_NA_correct' [Valid_exp fexp] :=
  round_trunc_any_correct' beta fexp ZnearestA
    (fun m l => cond_incr (round_N (decide (0 ≤ m)) l) m) inbetween_int_NA

/-- Coq `Round.round_sign_NA_correct`. -/
def round_sign_NA_correct :=
  round_sign_any_correct beta fexp ZnearestA
    (fun _ m l => cond_incr (round_N true l) m) inbetween_int_NA_sign

/-- Coq `Round.round_trunc_sign_NA_correct`. -/
def round_trunc_sign_NA_correct [Valid_exp fexp] :=
  round_trunc_sign_any_correct beta fexp ZnearestA
    (fun _ m l => cond_incr (round_N true l) m) inbetween_int_NA_sign

/-- Coq `Round.round_trunc_sign_NA_correct'`. -/
def round_trunc_sign_NA_correct' [Valid_exp fexp] :=
  round_trunc_sign_any_correct' beta fexp ZnearestA
    (fun _ m l => cond_incr (round_N true l) m) inbetween_int_NA_sign

/-! ## Truncation for FIX formats — Coq `Fcalc_round`, tail section
    (`emin` is the section's variable; `FIX_exp` comes from FLT.lean). -/

/-- Coq `Round.truncate_FIX`. -/
def truncate_FIX (emin : Int) (t : Int × Int × Location) :
    Int × Int × Location :=
  match t with
  | (m, e, l) =>
    let k := emin - e
    if 0 < k then
      let p := Zpower beta.val k
      (m / p, e + k, Bracket.new_location p (m % p) l)
    else (m, e, l)

/-- Coq `Round.truncate_FIX_correct`. -/
theorem truncate_FIX_correct (emin : Int) (x : ℝ) (m e : Int) (l : Location)
    (H1 : inbetween_float beta m e x l) (H2 : e ≤ emin ∨ l = .loc_Exact)
    (m' e' : Int) (l' : Location)
    (ht : truncate_FIX beta emin (m, e, l) = (m', e', l')) :
    inbetween_float beta m' e' x l' ∧
    (e' = cexp beta (FIX_exp emin) x ∨
      (l' = .loc_Exact ∧ generic_format beta (FIX_exp emin) x)) := by
  simp only [truncate_FIX] at ht
  by_cases hk : 0 < emin - e
  · rw [if_pos hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    subst h3
    refine ⟨inbetween_float_new_location beta x m e l _ hk H1, Or.inl ?_⟩
    unfold cexp FIX_exp
    omega
  · rw [if_neg hk] at ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    subst h1
    subst h2
    subst h3
    refine ⟨H1, ?_⟩
    rcases H2 with H2 | H2
    · left
      unfold cexp FIX_exp
      omega
    · subst H2
      refine Or.inr ⟨rfl, ?_⟩
      cases H1 with
      | inbetween_Exact hx =>
        rw [hx]
        apply generic_format_F2R
        intro _
        unfold cexp FIX_exp
        omega

end

end LCC.Flocq
