/-
  LCC — Lean C Compiler
  Port of Flocq `Calc/Div.v` (Flocq 4.2.2): the exact-division core
  `Fdiv_core` producing a mantissa/location pair for the real quotient of
  two floats, and `Fdiv` choosing the target exponent — what
  BinarySingleNaN.v's `Bdiv_correct_aux` consumes (via `Fdiv_core_binary`).

  Source of truth: /home/degen2/lcc/flocq/Calc/Div.v

  Conventions (on top of CalcRound.lean's header):
  - Prelude (Coq home cited): `mag_div` from Core/Raux.v — dropped in wave 1
    ("error-analysis only") but needed by `mag_div_F2R`; Raux.lean is frozen,
    so it lives here.
  - Deviation in `Fdiv_core`: Coq builds the pair `(m1', m2')` with a single
    `if` on `Zle_bool e (e1 - e2)`; we use two `if`s with the same condition
    (definitionally equal branchwise, and `split_ifs` reduces both at once).
  - Coq `Z.div_eucl` (floored) is `ediv`/`emod` — they agree since the
    divisor is positive.
  - `Fdiv_core_correct` keeps Coq's `Hm1` hypothesis although (as in Coq,
    which clears it) the proof does not use it; the unused-binder warning
    is accepted for signature fidelity.
  - Triple-`let` statements are equation-passing style, as in CalcRound.lean.
-/

import LCC.Flocq.Reals.CalcRound

namespace LCC.Flocq

noncomputable section

open Bracket

variable (beta : Radix)

/-! ## Prelude: magnitude of a quotient — Coq `Core/Raux.v` -/

/-- Coq `Raux.mag_div`:
    `mag x - mag y ≤ mag (x / y) ≤ mag x - mag y + 1` for nonzero `x`, `y`. -/
theorem mag_div (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    mag beta x - mag beta y ≤ mag beta (x / y) ∧
    mag beta (x / y) ≤ mag beta x - mag beta y + 1 := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hay : 0 < |y| := abs_pos.mpr hy
  have Hx1 := bpow_mag_le beta x hx
  have Hx2 := bpow_mag_gt beta x
  have Hy1 := bpow_mag_le beta y hy
  have Hy2 := bpow_mag_gt beta y
  constructor
  · apply mag_ge_bpow
    rw [abs_div, le_div_iff₀ hay]
    calc bpow beta (mag beta x - mag beta y - 1) * |y|
        ≤ bpow beta (mag beta x - mag beta y - 1) * bpow beta (mag beta y) :=
          mul_le_mul_of_nonneg_left Hy2.le (bpow_ge_0 beta _)
      _ = bpow beta (mag beta x - 1) := by
          rw [← bpow_plus]
          congr 1
          ring
      _ ≤ |x| := Hx1
  · apply mag_le_bpow _ _ _ (div_ne_zero hx hy)
    rw [abs_div, div_lt_iff₀ hay]
    calc |x| < bpow beta (mag beta x) := Hx2
      _ = bpow beta (mag beta x - mag beta y + 1) * bpow beta (mag beta y - 1) := by
          rw [← bpow_plus]
          congr 1
          ring
      _ ≤ bpow beta (mag beta x - mag beta y + 1) * |y| :=
          mul_le_mul_of_nonneg_left Hy1 (bpow_ge_0 beta _)

/-! ## The division core — Coq `Fcalc_div` -/

/-- Coq `Div.mag_div_F2R` (Coq's statement-`let e := …` is inlined). -/
theorem mag_div_F2R (m1 e1 m2 e2 : Int) (Hm1 : 0 < m1) (Hm2 : 0 < m2) :
    Zdigits beta m1 + e1 - (Zdigits beta m2 + e2) ≤
      mag beta (F2R (⟨m1, e1⟩ : FlocqFloat beta) /
                F2R (⟨m2, e2⟩ : FlocqFloat beta)) ∧
    mag beta (F2R (⟨m1, e1⟩ : FlocqFloat beta) /
              F2R (⟨m2, e2⟩ : FlocqFloat beta)) ≤
      Zdigits beta m1 + e1 - (Zdigits beta m2 + e2) + 1 := by
  have h := mag_div beta (F2R (⟨m1, e1⟩ : FlocqFloat beta))
    (F2R (⟨m2, e2⟩ : FlocqFloat beta))
    (F2R_neq_0 beta ⟨m1, e1⟩ (by simpa using Hm1.ne'))
    (F2R_neq_0 beta ⟨m2, e2⟩ (by simpa using Hm2.ne'))
  rw [mag_F2R_Zdigits beta m1 e1 Hm1.ne', mag_F2R_Zdigits beta m2 e2 Hm2.ne'] at h
  exact h

/-- Coq `Div.Fdiv_core`: scale the operands so the quotient has the target
    exponent `e`, divide with remainder, and locate the real quotient. -/
def Fdiv_core (m1 e1 m2 e2 e : Int) : Int × Location :=
  let m1' := if e ≤ e1 - e2 then m1 * Zpower beta.val (e1 - e2 - e) else m1
  let m2' := if e ≤ e1 - e2 then m2 else m2 * Zpower beta.val (e - (e1 - e2))
  (m1' / m2', Bracket.new_location m2' (m1' % m2') .loc_Exact)

/-- Lean-only helper (the inline division step of Coq's
    `Fdiv_core_correct`): an Euclidean quotient brackets the real quotient,
    with the location computed by `new_location` from the remainder. -/
theorem inbetween_int_div (m1' m2' : Int) (Hm2' : 0 < m2') :
    inbetween_int (m1' / m2') ((m1' : ℝ) / (m2' : ℝ))
      (Bracket.new_location m2' (m1' % m2') .loc_Exact) := by
  have hm2R : (0 : ℝ) < (m2' : ℝ) := by exact_mod_cast Hm2'
  have hm2ne : ((m2' : Int) : ℝ) ≠ 0 := hm2R.ne'
  have hdm : m2' * (m1' / m2') + m1' % m2' = m1' := Int.mul_ediv_add_emod m1' m2'
  have hr0 : 0 ≤ m1' % m2' := Int.emod_nonneg m1' Hm2'.ne'
  have hr1 : m1' % m2' < m2' := Int.emod_lt_of_pos m1' Hm2'
  have hcast : (m1' : ℝ) = (m2' : ℝ) * ((m1' / m2' : Int) : ℝ) +
      ((m1' % m2' : Int) : ℝ) := by exact_mod_cast hdm.symm
  rcases lt_or_ge 1 m2' with hm2'' | hm2''
  · have key := Bracket.new_location_correct (((m1' / m2' : Int)) : ℝ)
      ((m2' : ℝ))⁻¹ m2' (inv_pos.mpr hm2R) hm2'' ((m1' : ℝ) / (m2' : ℝ))
      (m1' % m2') .loc_Exact ⟨hr0, hr1⟩ ?_
    · rwa [show ((m1' / m2' : Int) : ℝ) + (m2' : ℝ) * ((m2' : ℝ))⁻¹ =
          ((m1' / m2' + 1 : Int) : ℝ) by
        rw [mul_inv_cancel₀ hm2ne]; push_cast; ring] at key
    · apply Bracket.inbetween.inbetween_Exact
      rw [hcast]
      field_simp
  · have hm2eq : m2' = 1 := by omega
    subst hm2eq
    have hreq : m1' % 1 = 0 := Int.emod_one m1'
    rw [hreq]
    have hnl : Bracket.new_location 1 0 .loc_Exact = .loc_Exact := by
      unfold Bracket.new_location Bracket.new_location_even
          Bracket.new_location_odd
      split_ifs <;> first | rfl | omega
    rw [hnl]
    apply Bracket.inbetween.inbetween_Exact
    rw [Int.ediv_one]
    push_cast
    rw [div_one]

/-- Coq `Div.Fdiv_core_correct` (equation-passing style). -/
theorem Fdiv_core_correct (m1 e1 m2 e2 e : Int) (Hm1 : 0 < m1) (Hm2 : 0 < m2)
    (m : Int) (l : Location) (heq : Fdiv_core beta m1 e1 m2 e2 e = (m, l)) :
    inbetween_float beta m e
      (F2R (⟨m1, e1⟩ : FlocqFloat beta) / F2R (⟨m2, e2⟩ : FlocqFloat beta)) l := by
  simp only [Fdiv_core] at heq
  have hbne : ∀ a : Int, bpow beta a ≠ 0 := fun a => (bpow_gt_0 beta a).ne'
  have hm2R : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast Hm2
  split_ifs at heq with hcase
  · -- `e ≤ e1 - e2`: scale the dividend
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h1
    subst h2
    have Hv : F2R (⟨m1, e1⟩ : FlocqFloat beta) / F2R (⟨m2, e2⟩ : FlocqFloat beta) =
        (((m1 * Zpower beta.val (e1 - e2 - e) : Int)) : ℝ) / (m2 : ℝ) *
          bpow beta e := by
      unfold F2R
      simp only
      push_cast [IZR_Zpower beta (show (0:Int) ≤ e1 - e2 - e by omega)]
      rw [show e1 = e1 - e2 - e + e2 + e by ring, bpow_plus, bpow_plus]
      have hb2 : bpow beta e2 ≠ 0 := hbne e2
      have hm2ne : (m2 : ℝ) ≠ 0 := hm2R.ne'
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hm2ne hb2) hm2ne]
      ring_nf
    unfold inbetween_float
    rw [Hv]
    exact Bracket.inbetween_mult_compat _ _ _ _ _ (bpow_gt_0 beta e)
      (inbetween_int_div _ _ Hm2)
  · -- `e1 - e2 < e`: scale the divisor
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    subst h1
    subst h2
    have Hm2' : 0 < m2 * Zpower beta.val (e - (e1 - e2)) :=
      mul_pos Hm2 (Zpower_gt_0 beta _ (by omega))
    have Hv : F2R (⟨m1, e1⟩ : FlocqFloat beta) / F2R (⟨m2, e2⟩ : FlocqFloat beta) =
        (m1 : ℝ) / (((m2 * Zpower beta.val (e - (e1 - e2)) : Int)) : ℝ) *
          bpow beta e := by
      unfold F2R
      simp only
      push_cast [IZR_Zpower beta (show (0:Int) ≤ e - (e1 - e2) by omega)]
      have h1 : (m2 : ℝ) * bpow beta e2 ≠ 0 :=
        mul_ne_zero hm2R.ne' (hbne e2)
      have h2 : (m2 : ℝ) * bpow beta (e - (e1 - e2)) ≠ 0 :=
        mul_ne_zero hm2R.ne' (hbne _)
      rw [div_mul_eq_mul_div, div_eq_div_iff h1 h2]
      have key : bpow beta e1 * bpow beta (e - (e1 - e2)) =
          bpow beta e * bpow beta e2 := by
        rw [← bpow_plus, ← bpow_plus]
        congr 1
        ring
      rw [mul_mul_mul_comm, key, mul_mul_mul_comm]
    unfold inbetween_float
    rw [Hv]
    exact Bracket.inbetween_mult_compat _ _ _ _ _ (bpow_gt_0 beta e)
      (inbetween_int_div _ _ Hm2')

/-- Coq `Div.Fdiv`: choose the exponent from the magnitudes and run the
    core. -/
def Fdiv (fexp : Int → Int) (x y : FlocqFloat beta) : Int × Int × Location :=
  match x, y with
  | ⟨m1, e1⟩, ⟨m2, e2⟩ =>
    let e' := Zdigits beta m1 + e1 - (Zdigits beta m2 + e2)
    let e := min (min (fexp e') (fexp (e' + 1))) (e1 - e2)
    match Fdiv_core beta m1 e1 m2 e2 e with
    | (m, l) => (m, e, l)

/-- Coq `Div.Fdiv_correct` (equation-passing style). -/
theorem Fdiv_correct (fexp : Int → Int) (x y : FlocqFloat beta)
    (hx : 0 < F2R x) (hy : 0 < F2R y) (m e : Int) (l : Location)
    (heq : Fdiv beta fexp x y = (m, e, l)) :
    e ≤ cexp beta fexp (F2R x / F2R y) ∧
    inbetween_float beta m e (F2R x / F2R y) l := by
  obtain ⟨m1, e1⟩ := x
  obtain ⟨m2, e2⟩ := y
  have Hm1 : 0 < m1 := gt_0_F2R beta m1 e1 hx
  have Hm2 : 0 < m2 := gt_0_F2R beta m2 e2 hy
  have Hmag := mag_div_F2R beta m1 e1 m2 e2 Hm1 Hm2
  simp only [Fdiv] at heq
  rcases hcore : Fdiv_core beta m1 e1 m2 e2
      (min (min (fexp (Zdigits beta m1 + e1 - (Zdigits beta m2 + e2)))
              (fexp (Zdigits beta m1 + e1 - (Zdigits beta m2 + e2) + 1)))
        (e1 - e2)) with ⟨mq, lq⟩
  rw [hcore] at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  subst h1
  subst h2
  subst h3
  refine ⟨?_, Fdiv_core_correct beta m1 e1 m2 e2 _ Hm1 Hm2 mq lq hcore⟩
  refine le_trans (min_le_left _ _) ?_
  unfold cexp
  rcases (by omega :
      mag beta (F2R (⟨m1, e1⟩ : FlocqFloat beta) /
        F2R (⟨m2, e2⟩ : FlocqFloat beta)) =
        Zdigits beta m1 + e1 - (Zdigits beta m2 + e2) ∨
      mag beta (F2R (⟨m1, e1⟩ : FlocqFloat beta) /
        F2R (⟨m2, e2⟩ : FlocqFloat beta)) =
        Zdigits beta m1 + e1 - (Zdigits beta m2 + e2) + 1) with hm | hm
  · rw [hm]
    exact min_le_left _ _
  · rw [hm]
    exact min_le_right _ _

end

end LCC.Flocq
