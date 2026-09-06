/-
  LCC — Lean C Compiler
  Port of Flocq `Calc/Sqrt.v` (Flocq 4.2.2): the exact-square-root core
  `Fsqrt_core` producing a mantissa/location pair for the real square root
  of a float, and `Fsqrt` choosing the target exponent — what
  BinarySingleNaN.v's `Bsqrt_correct_aux` consumes (via
  `Fsqrt_core_binary`, which uses `Fsqrt_core_correct` and
  `mag_sqrt_F2R`).

  Source of truth: /home/degen2/lcc/flocq/Calc/Sqrt.v

  Conventions (on top of CalcDiv.lean's header):
  - Prelude (Coq home cited): `Rcompare_sqr` and `mag_sqrt` from
    Core/Raux.v — dropped in wave 1 ("port with `Real.sqrt` at that
    point") and needed here; Raux.lean is frozen, so they live here.
  - Coq `Z.div2` is Lean `/ 2` (both floored: `Z.div2_div`, and Lean's
    `Int` `/` is `Int.ediv`, which agrees with floored division for a
    positive divisor).  `omega` reasons about it natively.
  - Coq `Z.sqrtrem m1'` is rendered as `(Int.sqrt m1', m1' - q * q)`:
    `Z.sqrtrem_spec` says exactly that the first component is the floor
    square root and the second the remainder, and only the bounds
    (`Zsqrt_spec` below) are ever used.
  - Coq's `Fsqrt_core` binds `d1 := Zdigits beta m1` and never uses it
    (dead since Flocq 3.0); the `let` is dropped.
  - Triple-`let` statements are equation-passing style, as in
    CalcRound.lean and CalcDiv.lean.
-/

import LCC.Flocq.Reals.CalcRound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Sqrt

namespace LCC.Flocq

noncomputable section

open Bracket

variable (beta : Radix)

/-! ## Prelude: squares and square roots — Coq `Core/Raux.v` -/

/-- Coq `Raux.sqrt_ge_0`: the real square root is nonnegative. -/
theorem sqrt_ge_0 (x : ℝ) : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x

/-- Coq `Raux.sqrt_neg`: the square root of a nonpositive real is zero. -/
theorem sqrt_neg {x : ℝ} (hx : x ≤ 0) : Real.sqrt x = 0 :=
  Real.sqrt_eq_zero'.mpr hx

/-- Coq `Raux.sqrt_bpow`: the square root of an even radix power. -/
theorem sqrt_bpow (e : Int) :
    Real.sqrt (bpow beta (2 * e)) = bpow beta e := by
  rw [show (2 : Int) * e = e + e by ring, bpow_plus]
  exact Real.sqrt_mul_self (bpow_ge_0 beta e)

/-- Coq `Raux.sqrt_bpow_ge`: halving an exponent gives a lower bound for
    the square root of the corresponding radix power. -/
theorem sqrt_bpow_ge (e : Int) :
    bpow beta (e / 2) ≤ Real.sqrt (bpow beta e) := by
  rw [← Real.sqrt_mul_self (bpow_ge_0 beta (e / 2))]
  apply Real.sqrt_le_sqrt
  rw [← bpow_plus]
  exact bpow_le beta (by omega)

/-- Coq `Raux.Rcompare_sqr`: comparing squares is comparing absolute
    values. -/
theorem Rcompare_sqr (x y : ℝ) :
    Rcompare (x * x) (y * y) = Rcompare |x| |y| := by
  rw [← abs_mul_abs_self x, ← abs_mul_abs_self y]
  rcases lt_trichotomy |x| |y| with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (mul_self_lt_mul_self (abs_nonneg x) h)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by rw [h])]
  · rw [Rcompare_Gt h, Rcompare_Gt (mul_self_lt_mul_self (abs_nonneg y) h)]

/-- Coq `Raux.mag_sqrt`: `mag (sqrt x) = Z.div2 (mag x + 1)` for `0 < x`
    (Coq `Z.div2` is Lean's floored `/ 2`). -/
theorem mag_sqrt (x : ℝ) (Px : 0 < x) :
    mag beta (Real.sqrt x) = (mag beta x + 1) / 2 := by
  have He1 := bpow_mag_le beta x Px.ne'
  have He2 := bpow_mag_gt beta x
  rw [abs_of_pos Px] at He1 He2
  apply mag_unique
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  constructor
  · -- `bpow ((mag x + 1) / 2 - 1) ≤ sqrt x`
    have h2 : bpow beta (2 * ((mag beta x + 1) / 2 - 1)) ≤ x :=
      le_trans (bpow_le beta
        (show 2 * ((mag beta x + 1) / 2 - 1) ≤ mag beta x - 1 by omega)) He1
    calc bpow beta ((mag beta x + 1) / 2 - 1)
        = Real.sqrt (bpow beta ((mag beta x + 1) / 2 - 1) *
                     bpow beta ((mag beta x + 1) / 2 - 1)) :=
          (Real.sqrt_mul_self (bpow_ge_0 beta _)).symm
      _ = Real.sqrt (bpow beta (2 * ((mag beta x + 1) / 2 - 1))) := by
          rw [← bpow_plus,
              show (mag beta x + 1) / 2 - 1 + ((mag beta x + 1) / 2 - 1) =
                2 * ((mag beta x + 1) / 2 - 1) by ring]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h2
  · -- `sqrt x < bpow ((mag x + 1) / 2)`
    have h2 : x < bpow beta (2 * ((mag beta x + 1) / 2)) :=
      lt_of_lt_of_le He2 (bpow_le beta
        (show mag beta x ≤ 2 * ((mag beta x + 1) / 2) by omega))
    calc Real.sqrt x
        < Real.sqrt (bpow beta (2 * ((mag beta x + 1) / 2))) :=
          Real.sqrt_lt_sqrt Px.le h2
      _ = Real.sqrt (bpow beta ((mag beta x + 1) / 2) *
                     bpow beta ((mag beta x + 1) / 2)) := by
          rw [← bpow_plus,
              show (mag beta x + 1) / 2 + (mag beta x + 1) / 2 =
                2 * ((mag beta x + 1) / 2) by ring]
      _ = bpow beta ((mag beta x + 1) / 2) :=
          Real.sqrt_mul_self (bpow_ge_0 beta _)

/-- Lean-only helper (Coq `Z.sqrtrem_spec`, bounds form): `Int.sqrt` of a
    nonnegative integer is its floor square root. -/
theorem Zsqrt_spec (n : Int) (hn : 0 ≤ n) :
    Int.sqrt n * Int.sqrt n ≤ n ∧ n < (Int.sqrt n + 1) * (Int.sqrt n + 1) := by
  have h1 := Nat.sqrt_le n.toNat
  have h2 := Nat.lt_succ_sqrt n.toNat
  constructor
  · have h1' : ((Nat.sqrt n.toNat * Nat.sqrt n.toNat : ℕ) : Int) ≤
        ((n.toNat : ℕ) : Int) := by exact_mod_cast h1
    rw [Int.toNat_of_nonneg hn] at h1'
    push_cast at h1'
    exact h1'
  · have h2' : ((n.toNat : ℕ) : Int) <
        ((Nat.succ (Nat.sqrt n.toNat) * Nat.succ (Nat.sqrt n.toNat) : ℕ) : Int) := by
      exact_mod_cast h2
    rw [Int.toNat_of_nonneg hn] at h2'
    push_cast [Nat.succ_eq_add_one] at h2'
    exact h2'

/-! ## The square-root core — Coq `Fcalc_sqrt` -/

/-- Coq `Sqrt.mag_sqrt_F2R` (Coq `Z.div2` is Lean's floored `/ 2`). -/
theorem mag_sqrt_F2R (m1 e1 : Int) (Hm1 : 0 < m1) :
    mag beta (Real.sqrt (F2R (⟨m1, e1⟩ : FlocqFloat beta))) =
      (Zdigits beta m1 + e1 + 1) / 2 := by
  rw [mag_sqrt beta _ (F2R_gt_0 beta ⟨m1, e1⟩ (by simpa using Hm1)),
      mag_F2R_Zdigits beta m1 e1 Hm1.ne']

/-- Coq `Sqrt.Fsqrt_core`: scale the mantissa so the square root has the
    target exponent `e`, take the integer square root, and locate the real
    square root from the remainder. -/
def Fsqrt_core (m1 e1 e : Int) : Int × Location :=
  let m1' := m1 * Zpower beta.val (e1 - 2 * e)
  let q := Int.sqrt m1'
  let r := m1' - q * q
  let l : Location :=
    if r = 0 then .loc_Exact
    else .loc_Inexact (if r ≤ q then .lt else .gt)
  (q, l)

/-- Lean-only helper (the inline `Z.sqrtrem` step of Coq's
    `Fsqrt_core_correct`): an integer square root with remainder brackets
    the real square root, with the location read off the remainder. -/
theorem inbetween_int_sqrt (q m' r : Int) (Hq : m' = q * q + r)
    (Hr : 0 ≤ r ∧ r ≤ 2 * q) :
    inbetween_int q (Real.sqrt (m' : ℝ))
      (if r = 0 then Location.loc_Exact
       else Location.loc_Inexact (if r ≤ q then Ordering.lt else Ordering.gt)) := by
  have hq0 : (0 : Int) ≤ q := by omega
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hm0 : (0 : Int) ≤ m' := Hq ▸ add_nonneg (mul_self_nonneg q) Hr.1
  have hmR : (0 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm0
  have hexp : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
  -- the midpoint comparison, reduced to an integer comparison
  have hmid : Rcompare (Real.sqrt (m' : ℝ)) (((q : ℝ) + ((q + 1 : Int) : ℝ)) / 2) =
      Zcompare (4 * m') ((2 * q + 1) * (2 * q + 1)) := by
    rw [Rcompare_half_r,
        show (q : ℝ) + ((q + 1 : Int) : ℝ) = ((2 * q + 1 : Int) : ℝ) by
          push_cast; ring]
    have ha : (0 : ℝ) ≤ 2 * Real.sqrt (m' : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ ((2 * q + 1 : Int) : ℝ) := by
      exact_mod_cast (by omega : (0 : Int) ≤ 2 * q + 1)
    rw [← abs_of_nonneg ha, ← abs_of_nonneg hb, ← Rcompare_sqr,
        show 2 * Real.sqrt (m' : ℝ) * (2 * Real.sqrt (m' : ℝ)) =
            ((4 * m' : Int) : ℝ) by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hmR]; push_cast; ring,
        show ((2 * q + 1 : Int) : ℝ) * ((2 * q + 1 : Int) : ℝ) =
            (((2 * q + 1) * (2 * q + 1) : Int) : ℝ) by push_cast; ring,
        Rcompare_IZR]
  split_ifs with hr0 hrq
  · -- exact: `r = 0`, so `m' = q * q`
    apply Bracket.inbetween.inbetween_Exact
    have hm'eq : m' = q * q := by rw [Hq, hr0, add_zero]
    rw [show ((m' : Int) : ℝ) = (q : ℝ) * (q : ℝ) by rw [hm'eq]; push_cast; ring]
    exact Real.sqrt_mul_self hqR
  · -- inexact, low half: `0 < r ≤ q`
    have hb1 : (q : ℝ) < Real.sqrt (m' : ℝ) := by
      rw [← Real.sqrt_mul_self hqR]
      exact Real.sqrt_lt_sqrt (mul_self_nonneg _)
        (by exact_mod_cast (by rw [Hq]; exact lt_add_of_pos_right _ (by omega) :
          q * q < m'))
    have hb2 : Real.sqrt (m' : ℝ) < ((q + 1 : Int) : ℝ) := by
      rw [← Real.sqrt_mul_self (by exact_mod_cast (by omega : (0 : Int) ≤ q + 1) :
        (0 : ℝ) ≤ ((q + 1 : Int) : ℝ))]
      exact Real.sqrt_lt_sqrt hmR
        (by exact_mod_cast (by rw [Hq, hexp]; omega : m' < (q + 1) * (q + 1)))
    exact Bracket.inbetween.inbetween_Inexact _ ⟨hb1, hb2⟩
      (by rw [hmid]; exact Zcompare_eq_lt.mpr (by rw [Hq]; nlinarith))
  · -- inexact, high half: `q < r ≤ 2 * q`
    have hb1 : (q : ℝ) < Real.sqrt (m' : ℝ) := by
      rw [← Real.sqrt_mul_self hqR]
      exact Real.sqrt_lt_sqrt (mul_self_nonneg _)
        (by exact_mod_cast (by rw [Hq]; exact lt_add_of_pos_right _ (by omega) :
          q * q < m'))
    have hb2 : Real.sqrt (m' : ℝ) < ((q + 1 : Int) : ℝ) := by
      rw [← Real.sqrt_mul_self (by exact_mod_cast (by omega : (0 : Int) ≤ q + 1) :
        (0 : ℝ) ≤ ((q + 1 : Int) : ℝ))]
      exact Real.sqrt_lt_sqrt hmR
        (by exact_mod_cast (by rw [Hq, hexp]; omega : m' < (q + 1) * (q + 1)))
    exact Bracket.inbetween.inbetween_Inexact _ ⟨hb1, hb2⟩
      (by rw [hmid]; exact Zcompare_eq_gt.mpr (by rw [Hq]; nlinarith))

/-- Coq `Sqrt.Fsqrt_core_correct` (equation-passing style). -/
theorem Fsqrt_core_correct (m1 e1 e : Int) (Hm1 : 0 < m1) (He : 2 * e ≤ e1)
    (m : Int) (l : Location) (heq : Fsqrt_core beta m1 e1 e = (m, l)) :
    inbetween_float beta m e
      (Real.sqrt (F2R (⟨m1, e1⟩ : FlocqFloat beta))) l := by
  simp only [Fsqrt_core, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  subst h1
  subst h2
  have Hm' : (0 : Int) ≤ m1 * Zpower beta.val (e1 - 2 * e) :=
    mul_nonneg Hm1.le (Zpower_ge_0 beta _)
  have HmR : (0 : ℝ) ≤ ((m1 * Zpower beta.val (e1 - 2 * e) : Int) : ℝ) := by
    exact_mod_cast Hm'
  have hMR : ((m1 * Zpower beta.val (e1 - 2 * e) : Int) : ℝ) *
      (bpow beta e * bpow beta e) = (m1 : ℝ) * bpow beta e1 := by
    push_cast [IZR_Zpower beta (show (0 : Int) ≤ e1 - 2 * e by omega)]
    rw [mul_assoc, ← bpow_plus, ← bpow_plus,
        show e1 - 2 * e + (e + e) = e1 by ring]
  have Hf : Real.sqrt (F2R (⟨m1, e1⟩ : FlocqFloat beta)) =
      Real.sqrt ((m1 * Zpower beta.val (e1 - 2 * e) : Int) : ℝ) *
        bpow beta e := by
    unfold F2R
    simp only
    rw [← hMR, Real.sqrt_mul HmR, Real.sqrt_mul_self (bpow_ge_0 beta e)]
  unfold inbetween_float
  rw [Hf]
  obtain ⟨hle, hlt⟩ := Zsqrt_spec (m1 * Zpower beta.val (e1 - 2 * e)) Hm'
  have hexp : (Int.sqrt (m1 * Zpower beta.val (e1 - 2 * e)) + 1) *
      (Int.sqrt (m1 * Zpower beta.val (e1 - 2 * e)) + 1) =
      Int.sqrt (m1 * Zpower beta.val (e1 - 2 * e)) *
        Int.sqrt (m1 * Zpower beta.val (e1 - 2 * e)) +
        2 * Int.sqrt (m1 * Zpower beta.val (e1 - 2 * e)) + 1 := by ring
  exact Bracket.inbetween_mult_compat _ _ _ _ _ (bpow_gt_0 beta e)
    (inbetween_int_sqrt _ _ _ (by ring) ⟨by linarith, by linarith⟩)

/-- Coq `Sqrt.Fsqrt`: choose the exponent from the magnitude and run the
    core (Coq `Z.div2` is Lean's floored `/ 2`). -/
def Fsqrt (fexp : Int → Int) (x : FlocqFloat beta) : Int × Int × Location :=
  match x with
  | ⟨m1, e1⟩ =>
    let e' := Zdigits beta m1 + e1 + 1
    let e := min (fexp (e' / 2)) (e1 / 2)
    match Fsqrt_core beta m1 e1 e with
    | (m, l) => (m, e, l)

/-- Coq `Sqrt.Fsqrt_correct` (equation-passing style). -/
theorem Fsqrt_correct (fexp : Int → Int) (x : FlocqFloat beta)
    (hx : 0 < F2R x) (m e : Int) (l : Location)
    (heq : Fsqrt beta fexp x = (m, e, l)) :
    e ≤ cexp beta fexp (Real.sqrt (F2R x)) ∧
    inbetween_float beta m e (Real.sqrt (F2R x)) l := by
  obtain ⟨m1, e1⟩ := x
  have Hm1 : 0 < m1 := gt_0_F2R beta m1 e1 hx
  simp only [Fsqrt] at heq
  have He : 2 * min (fexp ((Zdigits beta m1 + e1 + 1) / 2)) (e1 / 2) ≤ e1 := by
    have h := min_le_right (fexp ((Zdigits beta m1 + e1 + 1) / 2)) (e1 / 2)
    omega
  rcases hcore : Fsqrt_core beta m1 e1
      (min (fexp ((Zdigits beta m1 + e1 + 1) / 2)) (e1 / 2)) with ⟨mq, lq⟩
  rw [hcore] at heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  subst h1
  subst h2
  subst h3
  refine ⟨?_, Fsqrt_core_correct beta m1 e1 _ Hm1 He mq lq hcore⟩
  unfold cexp
  rw [mag_sqrt_F2R beta m1 e1 Hm1]
  exact min_le_left _ _

end

end LCC.Flocq
