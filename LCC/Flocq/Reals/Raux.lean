/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Raux.v` (Flocq 4.2.2): the real-number toolbox of the
  Flocq reals substrate (docs/flocq-strategy.md; first `flocq-reals` wave).

  Source of truth: /home/degen2/lcc/flocq/Core/Raux.v

  Mapping choices (Mathlib):
  - Coq `R` is Mathlib `ℝ`; `IZR` is the coercion `Int → ℝ`.
  - `Zfloor` is `Int.floor` (`⌊·⌋`), `Zceil` is `Int.ceil` (`⌈·⌉`);
    `Ztrunc`/`Zaway` are the Coq if-combinations of the two.
  - `bpow` is `zpow` on `ℝ` (`(r.val : ℝ) ^ (e : ℤ)`); Coq's definition via
    `Zpower_pos`/`Rinv` is definitionally different but extensionally equal
    (`bpow_opp`, `IZR_Zpower` recover the Coq interface).
  - `mag` is built on `Int.log` (`mag r x = Int.log r.val.toNat |x| + 1`),
    replacing Coq's `ln`-based construction; `Int.zpow_log_le_self` and
    `Int.lt_zpow_succ_log_self` provide the two defining bounds.
    Note: Coq's `mag 0` is an unspecified integer; ours is `1` (`Int.log` of
    `0` is `0`).  All Flocq lemmas about `mag` remain valid.
  - `Rcompare` returns Lean `Ordering` (kernel convention, LCC/Flocq/Binary.lean);
    `Rle_bool`/`Rlt_bool`/`Req_bool` are `decide` on the classical order.

  Dropped (with reasons; see docs/progress/Flocq-Reals-substrate.md):
  - `exp_le`, `bpow_exp` (Coq-`exp`-specific; `mag` no longer needs them);
  - `sqrt_*`, `Rcompare_sqr`, `mag_sqrt`, `sqrt_bpow`, `sqrt_bpow_ge`
    -- TODO(flocq-reals): needed by the Calc/Sqrt correctness wave; port with
    `Real.sqrt` (`Mathlib.Analysis.SpecialFunctions.Sqrt`) at that point.
  - `mag_mult`, `mag_plus`, `mag_minus`, `mag_minus_lb`, `mag_plus_ge`,
    `mag_div` -- TODO(flocq-reals): only used by the error-analysis Prop files
    (not needed by CompCert) and `Ulp`; port on demand.
  - `LPO`, `LPO_min`, `LPO_Z` (classical choice gadgets used only to *define*
    Coq's `mag`; Lean uses `Int.log`).
  - `Rmult_min_distr_*`, `Rmin_opp`, `Rmax_opp`, `Rmin_compare`
    (Mathlib: `min_mul_mul_right`-style lemmas cover these on demand).
-/

import LCC.Flocq.Reals.Zaux
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace LCC.Flocq

noncomputable section

open Ordering

/-! ## Rmissing — Coq `Raux` section `Rmissing` (Mathlib-backed subset) -/

/-- Coq `Raux.Rle_0_minus`. Mathlib: `sub_nonneg.mpr`. -/
theorem Rle_0_minus {x y : ℝ} (h : x ≤ y) : 0 ≤ y - x := sub_nonneg.mpr h

/-- Coq `Raux.Rabs_eq_Rabs`. Mathlib: `abs_eq_abs`. -/
theorem Rabs_eq_Rabs {x y : ℝ} (h : |x| = |y|) : x = y ∨ x = -y := abs_eq_abs.mp h

/-- Coq `Raux.Rabs_eq_R0`. Mathlib: `abs_eq_zero`. -/
theorem Rabs_eq_R0 {x : ℝ} (h : |x| = 0) : x = 0 := abs_eq_zero.mp h

/-- Coq `Raux.Rmult_lt_compat`. Mathlib: `mul_lt_mul''`. -/
theorem Rmult_lt_compat {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a < b) (hcd : c < d) : a * c < b * d := mul_lt_mul'' hab hcd ha hc

/-- Coq `Raux.Rabs_le_inv`. Mathlib: `abs_le.mp`. -/
theorem Rabs_le_inv {x y : ℝ} (h : |x| ≤ y) : -y ≤ x ∧ x ≤ y := abs_le.mp h

/-- Coq `Raux.Rabs_ge`: `y ≤ -x ∨ x ≤ y → x ≤ |y|`. -/
theorem Rabs_ge {x y : ℝ} (h : y ≤ -x ∨ x ≤ y) : x ≤ |y| := by
  rcases h with h | h
  · calc x ≤ -y := by linarith
    _ ≤ |y| := neg_le_abs y
  · exact h.trans (le_abs_self y)

/-- Coq `Raux.Rabs_ge_inv`: `x ≤ |y| → y ≤ -x ∨ x ≤ y`. -/
theorem Rabs_ge_inv {x y : ℝ} (h : x ≤ |y|) : y ≤ -x ∨ x ≤ y := by
  rcases le_abs.mp h with h | h
  · right; exact h
  · left; linarith

/-- Coq `Raux.Rabs_lt`. Mathlib: `abs_lt.mpr`. -/
theorem Rabs_lt {x y : ℝ} (h : -y < x ∧ x < y) : |x| < y := abs_lt.mpr h

/-- Coq `Raux.Rabs_lt_inv`. Mathlib: `abs_lt.mp`. -/
theorem Rabs_lt_inv {x y : ℝ} (h : |x| < y) : -y < x ∧ x < y := abs_lt.mp h

/-- Coq `Raux.Rabs_gt`: `y < -x ∨ x < y → y < |x|`.  (Note the Coq statement
    is `(x < -y ∨ y < x) → y < |x|` up to variable naming.) -/
theorem Rabs_gt {x y : ℝ} (h : x < -y ∨ y < x) : y < |x| := by
  rcases h with h | h
  · calc y < -x := by linarith
    _ ≤ |x| := neg_le_abs x
  · exact h.trans_le (le_abs_self x)

/-- Coq `Raux.Rabs_gt_inv`: `y < |x| → x < -y ∨ y < x`. -/
theorem Rabs_gt_inv {x y : ℝ} (h : y < |x|) : x < -y ∨ y < x := by
  rcases lt_abs.mp h with h | h
  · right; exact h
  · left; linarith

/-! ## IZR — Coq `Raux` section `IZR` -/

/-- Coq `Raux.IZR_le_lt`. -/
theorem IZR_le_lt {m n p : Int} (h : m ≤ n ∧ n < p) :
    (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < (p : ℝ) := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Coq `Raux.le_lt_IZR`. -/
theorem le_lt_IZR {m n p : Int} (h : (m : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) < (p : ℝ)) :
    m ≤ n ∧ n < p := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Coq `Raux.neq_IZR`. -/
theorem neq_IZR {m n : Int} (h : (m : ℝ) ≠ (n : ℝ)) : m ≠ n := by
  exact_mod_cast h

/-! ## Rcompare — Coq `Raux` section `Rcompare` -/

/-- Coq `Raux.Rcompare` (returns Lean `Ordering`, kernel convention). -/
def Rcompare (x y : ℝ) : Ordering :=
  if x < y then .lt else if x = y then .eq else .gt

/-- Coq `Raux.Rcompare_Lt`. -/
theorem Rcompare_Lt {x y : ℝ} (h : x < y) : Rcompare x y = .lt := if_pos h

/-- Coq `Raux.Rcompare_Lt_inv`. -/
theorem Rcompare_Lt_inv {x y : ℝ} (h : Rcompare x y = .lt) : x < y := by
  unfold Rcompare at h
  split at h
  · assumption
  · split at h <;> simp_all

/-- Coq `Raux.Rcompare_not_Lt`. -/
theorem Rcompare_not_Lt {x y : ℝ} (h : y ≤ x) : Rcompare x y ≠ .lt := by
  intro hc; exact absurd (Rcompare_Lt_inv hc) (not_lt.mpr h)

/-- Coq `Raux.Rcompare_not_Lt_inv`. -/
theorem Rcompare_not_Lt_inv {x y : ℝ} (h : Rcompare x y ≠ .lt) : y ≤ x := by
  by_contra hc
  exact h (Rcompare_Lt (not_le.mp hc))

/-- Coq `Raux.Rcompare_Eq`. -/
theorem Rcompare_Eq {x y : ℝ} (h : x = y) : Rcompare x y = .eq := by
  unfold Rcompare
  rw [if_neg (by simp [h]), if_pos h]

/-- Coq `Raux.Rcompare_Eq_inv`. -/
theorem Rcompare_Eq_inv {x y : ℝ} (h : Rcompare x y = .eq) : x = y := by
  unfold Rcompare at h
  split at h
  · simp_all
  · split at h <;> simp_all

/-- Coq `Raux.Rcompare_Gt`. -/
theorem Rcompare_Gt {x y : ℝ} (h : y < x) : Rcompare x y = .gt := by
  unfold Rcompare
  rw [if_neg (by exact not_lt.mpr h.le), if_neg (by exact fun he => absurd he.le (not_le.mpr h))]

/-- Coq `Raux.Rcompare_Gt_inv`. -/
theorem Rcompare_Gt_inv {x y : ℝ} (h : Rcompare x y = .gt) : y < x := by
  unfold Rcompare at h
  split at h
  · simp_all
  · split at h
    · simp_all
    · rename_i h1 h2
      rcases lt_trichotomy x y with hc | hc | hc <;> [exact absurd hc h1; exact absurd hc h2; exact hc]

/-- Coq `Raux.Rcompare_not_Gt`. -/
theorem Rcompare_not_Gt {x y : ℝ} (h : x ≤ y) : Rcompare x y ≠ .gt := by
  intro hc; exact absurd (Rcompare_Gt_inv hc) (not_lt.mpr h)

/-- Coq `Raux.Rcompare_not_Gt_inv`. -/
theorem Rcompare_not_Gt_inv {x y : ℝ} (h : Rcompare x y ≠ .gt) : x ≤ y := by
  by_contra hc
  exact h (Rcompare_Gt (not_le.mp hc))

/-- Coq `Raux.Rcompare_IZR`: on integer casts, `Rcompare` agrees with the
    kernel's `Zcompare` (LCC/Flocq/Binary.lean). -/
theorem Rcompare_IZR (x y : Int) : Rcompare (x : ℝ) (y : ℝ) = Zcompare x y := by
  unfold Rcompare Zcompare
  by_cases h1 : x < y
  · rw [if_pos (by exact_mod_cast h1), if_pos h1]
  · rw [if_neg (by exact_mod_cast h1), if_neg h1]
    by_cases h2 : x = y
    · rw [if_pos (by exact_mod_cast h2), if_pos h2]
    · rw [if_neg (by exact_mod_cast h2), if_neg h2]

/-- Coq `Raux.Rcompare_sym`: `Rcompare x y = (Rcompare y x).swap`
    (Coq: `CompOpp`). -/
theorem Rcompare_sym (x y : ℝ) : Rcompare x y = (Rcompare y x).swap := by
  rcases lt_trichotomy x y with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Gt h]; rfl
  · rw [Rcompare_Eq h, Rcompare_Eq h.symm]; rfl
  · rw [Rcompare_Gt h, Rcompare_Lt h]; rfl

/-- Coq `Raux.Rcompare_opp`: `Rcompare (-x) (-y) = Rcompare y x`. -/
theorem Rcompare_opp (x y : ℝ) : Rcompare (-x) (-y) = Rcompare y x := by
  rcases lt_trichotomy y x with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by rw [h])]
  · rw [Rcompare_Gt h, Rcompare_Gt (by linarith)]

/-- Coq `Raux.Rcompare_plus_r`: `Rcompare (x + z) (y + z) = Rcompare x y`. -/
theorem Rcompare_plus_r (z x y : ℝ) : Rcompare (x + z) (y + z) = Rcompare x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by rw [h])]
  · rw [Rcompare_Gt h, Rcompare_Gt (by linarith)]

/-- Coq `Raux.Rcompare_plus_l`. -/
theorem Rcompare_plus_l (z x y : ℝ) : Rcompare (z + x) (z + y) = Rcompare x y := by
  rw [add_comm z x, add_comm z y]; exact Rcompare_plus_r z x y

/-- Coq `Raux.Rcompare_mult_r`: `0 < z → Rcompare (x * z) (y * z) = Rcompare x y`. -/
theorem Rcompare_mult_r {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    Rcompare (x * z) (y * z) = Rcompare x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (by exact mul_lt_mul_of_pos_right h hz)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by rw [h])]
  · rw [Rcompare_Gt h, Rcompare_Gt (by exact mul_lt_mul_of_pos_right h hz)]

/-- Coq `Raux.Rcompare_mult_l`. -/
theorem Rcompare_mult_l {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    Rcompare (z * x) (z * y) = Rcompare x y := by
  rw [mul_comm z x, mul_comm z y]; exact Rcompare_mult_r hz x y

/-- Coq `Raux.Rcompare_middle`: `Rcompare (x - d) (u - x) = Rcompare x ((d + u) / 2)`. -/
theorem Rcompare_middle (x d u : ℝ) :
    Rcompare (x - d) (u - x) = Rcompare x ((d + u) / 2) := by
  rcases lt_trichotomy x ((d + u) / 2) with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by linarith)]
  · rw [Rcompare_Gt h, Rcompare_Gt (by linarith)]

/-- Coq `Raux.Rcompare_half_l`: `Rcompare (x / 2) y = Rcompare x (2 * y)`. -/
theorem Rcompare_half_l (x y : ℝ) : Rcompare (x / 2) y = Rcompare x (2 * y) := by
  rcases lt_trichotomy x (2 * y) with h | h | h
  · rw [Rcompare_Lt h, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq h, Rcompare_Eq (by linarith)]
  · rw [Rcompare_Gt h, Rcompare_Gt (by linarith)]

/-- Coq `Raux.Rcompare_half_r`: `Rcompare x (y / 2) = Rcompare (2 * x) y`. -/
theorem Rcompare_half_r (x y : ℝ) : Rcompare x (y / 2) = Rcompare (2 * x) y := by
  rcases lt_trichotomy (2 * x) y with h | h | h
  · rw [Rcompare_Lt (by linarith), Rcompare_Lt h]
  · rw [Rcompare_Eq (by linarith), Rcompare_Eq h]
  · rw [Rcompare_Gt (by linarith), Rcompare_Gt h]

/-! ## Boolean comparisons — Coq `Raux` sections `Rle_bool`, `Rlt_bool`, `Req_bool` -/

open Classical in
/-- Coq `Raux.Rle_bool`. -/
def Rle_bool (x y : ℝ) : Bool := decide (x ≤ y)

open Classical in
/-- Coq `Raux.Rlt_bool`. -/
def Rlt_bool (x y : ℝ) : Bool := decide (x < y)

open Classical in
/-- Coq `Raux.Req_bool`. -/
def Req_bool (x y : ℝ) : Bool := decide (x = y)

/-- Coq `Raux.Rle_bool_true`. -/
theorem Rle_bool_true {x y : ℝ} (h : x ≤ y) : Rle_bool x y = true := by
  simp [Rle_bool, h]

/-- Coq `Raux.Rle_bool_false`. -/
theorem Rle_bool_false {x y : ℝ} (h : y < x) : Rle_bool x y = false := by
  simp [Rle_bool, not_le.mpr h]

@[simp] theorem Rle_bool_iff {x y : ℝ} : Rle_bool x y = true ↔ x ≤ y := by
  simp [Rle_bool]

/-- Coq `Raux.Rlt_bool_true`. -/
theorem Rlt_bool_true {x y : ℝ} (h : x < y) : Rlt_bool x y = true := by
  simp [Rlt_bool, h]

/-- Coq `Raux.Rlt_bool_false`. -/
theorem Rlt_bool_false {x y : ℝ} (h : y ≤ x) : Rlt_bool x y = false := by
  simp [Rlt_bool, not_lt.mpr h]

@[simp] theorem Rlt_bool_iff {x y : ℝ} : Rlt_bool x y = true ↔ x < y := by
  simp [Rlt_bool]

/-- Coq `Raux.negb_Rlt_bool`: `!(Rle_bool x y) = Rlt_bool y x`.
    (Flocq's name/statement pairing is historical.) -/
theorem negb_Rlt_bool (x y : ℝ) : !(Rle_bool x y) = Rlt_bool y x := by
  by_cases h : x ≤ y
  · rw [Rle_bool_true h, Rlt_bool_false h]; rfl
  · rw [Rle_bool_false (not_le.mp h), Rlt_bool_true (not_le.mp h)]; rfl

/-- Coq `Raux.negb_Rle_bool`: `!(Rlt_bool x y) = Rle_bool y x`. -/
theorem negb_Rle_bool (x y : ℝ) : !(Rlt_bool x y) = Rle_bool y x := by
  by_cases h : x < y
  · rw [Rlt_bool_true h, Rle_bool_false h]; rfl
  · rw [Rlt_bool_false (not_lt.mp h), Rle_bool_true (not_lt.mp h)]; rfl

/-- Coq `Raux.Rlt_bool_opp`: `Rlt_bool (-x) (-y) = Rlt_bool y x`. -/
theorem Rlt_bool_opp (x y : ℝ) : Rlt_bool (-x) (-y) = Rlt_bool y x := by
  by_cases h : y < x
  · rw [Rlt_bool_true h, Rlt_bool_true (by linarith)]
  · rw [Rlt_bool_false (not_lt.mp h), Rlt_bool_false (by linarith [not_lt.mp h])]

/-- Coq `Raux.Req_bool_true`. -/
theorem Req_bool_true {x y : ℝ} (h : x = y) : Req_bool x y = true := by
  simp [Req_bool, h]

/-- Coq `Raux.Req_bool_false`. -/
theorem Req_bool_false {x y : ℝ} (h : x ≠ y) : Req_bool x y = false := by
  simp [Req_bool, h]

@[simp] theorem Req_bool_iff {x y : ℝ} : Req_bool x y = true ↔ x = y := by
  simp [Req_bool]

/-! ## Floor, ceil, truncation — Coq `Raux` section `Floor_Ceil` -/

/-- Coq `Raux.Zfloor`. Mathlib: `Int.floor`. -/
def Zfloor (x : ℝ) : Int := ⌊x⌋

/-- Coq `Raux.Zceil`. Mathlib: `Int.ceil`. -/
def Zceil (x : ℝ) : Int := ⌈x⌉

/-- Coq `Raux.Ztrunc` (round toward zero). -/
def Ztrunc (x : ℝ) : Int := if x < 0 then Zceil x else Zfloor x

/-- Coq `Raux.Zaway` (round away from zero). -/
def Zaway (x : ℝ) : Int := if x < 0 then Zfloor x else Zceil x

/-- Coq `Raux.Zfloor_lb`. Mathlib: `Int.floor_le`. -/
theorem Zfloor_lb (x : ℝ) : (Zfloor x : ℝ) ≤ x := Int.floor_le x

/-- Coq `Raux.Zfloor_ub`. Mathlib: `Int.lt_floor_add_one`. -/
theorem Zfloor_ub (x : ℝ) : x < (Zfloor x : ℝ) + 1 := Int.lt_floor_add_one x

/-- Coq `Raux.Zfloor_lub`. Mathlib: `Int.le_floor`. -/
theorem Zfloor_lub {n : Int} {x : ℝ} (h : (n : ℝ) ≤ x) : n ≤ Zfloor x :=
  Int.le_floor.mpr h

/-- Coq `Raux.Zfloor_imp`. Mathlib: `Int.floor_eq_iff`. -/
theorem Zfloor_imp {n : Int} {x : ℝ} (h : (n : ℝ) ≤ x ∧ x < ((n + 1 : Int) : ℝ)) :
    Zfloor x = n := by
  apply Int.floor_eq_iff.mpr
  refine ⟨h.1, ?_⟩
  have := h.2
  push_cast at this ⊢
  linarith

/-- Coq `Raux.Zfloor_IZR`. Mathlib: `Int.floor_intCast`. -/
theorem Zfloor_IZR (n : Int) : Zfloor (n : ℝ) = n := Int.floor_intCast n

/-- Coq `Raux.Zfloor_le`. Mathlib: `Int.floor_le_floor`. -/
theorem Zfloor_le {x y : ℝ} (h : x ≤ y) : Zfloor x ≤ Zfloor y :=
  Int.floor_le_floor h

/-- Coq `Raux.Zceil_ub`. Mathlib: `Int.le_ceil`. -/
theorem Zceil_ub (x : ℝ) : x ≤ (Zceil x : ℝ) := Int.le_ceil x

/-- Coq `Raux.Zceil_lb`. Mathlib: `Int.ceil_lt_add_one`. -/
theorem Zceil_lb (x : ℝ) : (Zceil x : ℝ) < x + 1 := Int.ceil_lt_add_one x

/-- Coq `Raux.Zceil_glb`. Mathlib: `Int.ceil_le`. -/
theorem Zceil_glb {n : Int} {x : ℝ} (h : x ≤ (n : ℝ)) : Zceil x ≤ n :=
  Int.ceil_le.mpr h

/-- Coq `Raux.Zceil_imp`. -/
theorem Zceil_imp {n : Int} {x : ℝ} (h : ((n - 1 : Int) : ℝ) < x ∧ x ≤ (n : ℝ)) :
    Zceil x = n := by
  have h1 : Zceil x ≤ n := Zceil_glb h.2
  have h2 : n - 1 < Zceil x := by
    have := (Zceil_ub x).trans_lt' h.1
    exact_mod_cast this
  omega

/-- Coq `Raux.Zceil_IZR`. Mathlib: `Int.ceil_intCast`. -/
theorem Zceil_IZR (n : Int) : Zceil (n : ℝ) = n := Int.ceil_intCast n

/-- Coq `Raux.Zceil_le`. Mathlib: `Int.ceil_le_ceil`. -/
theorem Zceil_le {x y : ℝ} (h : x ≤ y) : Zceil x ≤ Zceil y :=
  Int.ceil_le_ceil h

/-- Coq `Raux.Zceil_floor_neq`: if `x` is not an integer,
    `Zceil x = Zfloor x + 1`. -/
theorem Zceil_floor_neq {x : ℝ} (h : ((Zfloor x : Int) : ℝ) ≠ x) :
    Zceil x = Zfloor x + 1 := by
  apply Zceil_imp
  constructor
  · push_cast
    have := Zfloor_lb x
    rcases this.lt_or_eq with h' | h'
    · simpa using h'
    · exact absurd h' h
  · push_cast
    exact (Zfloor_ub x).le

/-- Coq `Raux.Ztrunc_IZR`. -/
theorem Ztrunc_IZR (n : Int) : Ztrunc (n : ℝ) = n := by
  unfold Ztrunc
  split <;> [exact Zceil_IZR n; exact Zfloor_IZR n]

/-- Coq `Raux.Ztrunc_floor`. -/
theorem Ztrunc_floor {x : ℝ} (h : 0 ≤ x) : Ztrunc x = Zfloor x := by
  unfold Ztrunc
  rw [if_neg (not_lt.mpr h)]

/-- Coq `Raux.Ztrunc_ceil`. -/
theorem Ztrunc_ceil {x : ℝ} (h : x ≤ 0) : Ztrunc x = Zceil x := by
  unfold Ztrunc
  rcases lt_or_eq_of_le h with h' | h'
  · rw [if_pos h']
  · subst h'
    rw [if_neg (lt_irrefl 0), show (0:ℝ) = ((0:Int):ℝ) by norm_num, Zfloor_IZR, Zceil_IZR]

/-- Coq `Raux.Ztrunc_le`. -/
theorem Ztrunc_le {x y : ℝ} (h : x ≤ y) : Ztrunc x ≤ Ztrunc y := by
  unfold Ztrunc
  by_cases hx : x < 0
  · rw [if_pos hx]
    by_cases hy : y < 0
    · rw [if_pos hy]; exact Zceil_le h
    · rw [if_neg hy]
      calc Zceil x ≤ 0 := Zceil_glb (by push_cast; linarith)
      _ ≤ Zfloor y := Zfloor_lub (by push_cast; linarith [not_lt.mp hy])
  · rw [if_neg hx, if_neg (by exact not_lt.mpr ((not_lt.mp hx).trans h))]
    exact Zfloor_le h

/-- Coq `Raux.Ztrunc_opp`. -/
theorem Ztrunc_opp (x : ℝ) : Ztrunc (-x) = -Ztrunc x := by
  unfold Ztrunc Zceil Zfloor
  by_cases hx : x < 0
  · rw [if_neg (by simp; linarith), if_pos hx]
    simp [Int.floor_neg]
  · rcases (not_lt.mp hx).eq_or_lt with h0 | h0
    · subst h0; norm_num
    · rw [if_pos (by linarith), if_neg hx]
      simp [Int.ceil_neg]

/-- Coq `Raux.Ztrunc_abs`: `Ztrunc |x| = |Ztrunc x|`. -/
theorem Ztrunc_abs (x : ℝ) : Ztrunc |x| = |Ztrunc x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, Ztrunc_floor h, abs_of_nonneg]
    exact Int.le_floor.mpr (by exact_mod_cast h)
  · rw [abs_of_neg h, Ztrunc_opp, Ztrunc_ceil h.le, abs_of_nonpos]
    exact Int.ceil_le.mpr (by exact_mod_cast h.le)

/-- Coq `Raux.Ztrunc_lub`: `(n:ℝ) ≤ |x| → n ≤ |Ztrunc x|`. -/
theorem Ztrunc_lub {n : Int} {x : ℝ} (h : (n : ℝ) ≤ |x|) : n ≤ |Ztrunc x| := by
  rw [← Ztrunc_abs]
  rw [Ztrunc_floor (abs_nonneg x)]
  exact Zfloor_lub h

/-- Coq `Raux.Zaway_IZR`. -/
theorem Zaway_IZR (n : Int) : Zaway (n : ℝ) = n := by
  unfold Zaway
  split <;> [exact Zfloor_IZR n; exact Zceil_IZR n]

/-- Coq `Raux.Zaway_ceil`. -/
theorem Zaway_ceil {x : ℝ} (h : 0 ≤ x) : Zaway x = Zceil x := by
  unfold Zaway
  rw [if_neg (not_lt.mpr h)]

/-- Coq `Raux.Zaway_floor`. -/
theorem Zaway_floor {x : ℝ} (h : x ≤ 0) : Zaway x = Zfloor x := by
  unfold Zaway
  rcases lt_or_eq_of_le h with h' | h'
  · rw [if_pos h']
  · subst h'
    rw [if_neg (lt_irrefl 0), show (0:ℝ) = ((0:Int):ℝ) by norm_num, Zfloor_IZR, Zceil_IZR]

/-- Coq `Raux.Zaway_le`. -/
theorem Zaway_le {x y : ℝ} (h : x ≤ y) : Zaway x ≤ Zaway y := by
  unfold Zaway
  by_cases hx : x < 0
  · rw [if_pos hx]
    by_cases hy : y < 0
    · rw [if_pos hy]; exact Zfloor_le h
    · rw [if_neg hy]
      calc Zfloor x ≤ Zfloor y := Zfloor_le h
      _ ≤ Zceil y := Int.floor_le_ceil y
  · rw [if_neg hx, if_neg (by exact not_lt.mpr ((not_lt.mp hx).trans h))]
    exact Zceil_le h

/-- Coq `Raux.Zaway_opp`. -/
theorem Zaway_opp (x : ℝ) : Zaway (-x) = -Zaway x := by
  unfold Zaway Zceil Zfloor
  by_cases hx : x < 0
  · rw [if_neg (by simp; linarith), if_pos hx]
    simp [Int.ceil_neg]
  · rcases (not_lt.mp hx).eq_or_lt with h0 | h0
    · subst h0; norm_num
    · rw [if_pos (by linarith), if_neg hx]
      simp [Int.floor_neg]

/-- Coq `Raux.Zaway_abs`: `Zaway |x| = |Zaway x|`. -/
theorem Zaway_abs (x : ℝ) : Zaway |x| = |Zaway x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, Zaway_ceil h, abs_of_nonneg]
    exact le_trans (by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h)) (Int.floor_le_ceil x)
  · rw [abs_of_neg h, Zaway_opp, Zaway_floor h.le, abs_of_nonpos]
    exact le_trans (Int.floor_le_ceil x) (Int.ceil_le.mpr (by exact_mod_cast h.le))

/-- Coq `Raux.Rcompare_floor_ceil_middle`: for non-integer `x`, comparing the
    lower fractional part with `1/2` is the same as comparing it with the
    upper fractional part. -/
theorem Rcompare_floor_ceil_middle {x : ℝ} (h : ((Zfloor x : Int) : ℝ) ≠ x) :
    Rcompare (x - (Zfloor x : ℝ)) (1 / 2) =
      Rcompare (x - (Zfloor x : ℝ)) ((Zceil x : ℝ) - x) := by
  rw [Zceil_floor_neq h]
  push_cast
  rcases lt_trichotomy (x - (Zfloor x : ℝ)) (1 / 2) with hc | hc | hc
  · rw [Rcompare_Lt hc, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq hc, Rcompare_Eq (by linarith)]
  · rw [Rcompare_Gt hc, Rcompare_Gt (by linarith)]

/-- Coq `Raux.Rcompare_ceil_floor_middle`. -/
theorem Rcompare_ceil_floor_middle {x : ℝ} (h : ((Zfloor x : Int) : ℝ) ≠ x) :
    Rcompare ((Zceil x : ℝ) - x) (1 / 2) =
      Rcompare ((Zceil x : ℝ) - x) (x - (Zfloor x : ℝ)) := by
  rw [Zceil_floor_neq h]
  push_cast
  rcases lt_trichotomy ((Zfloor x : ℝ) + 1 - x) (1 / 2) with hc | hc | hc
  · rw [Rcompare_Lt hc, Rcompare_Lt (by linarith)]
  · rw [Rcompare_Eq hc, Rcompare_Eq (by linarith)]
  · rw [Rcompare_Gt hc, Rcompare_Gt (by linarith)]

/-- Positive-divisor case of `Zfloor_div` (helper, not in Coq). -/
private theorem Zfloor_div_pos (x : Int) {y : Int} (hy : 0 < y) :
    Zfloor ((x : ℝ) / (y : ℝ)) = Int.fdiv x y := by
  have key : y * Int.fdiv x y + Int.fmod x y = x := Int.mul_fdiv_add_fmod x y
  have hr0 : 0 ≤ Int.fmod x y := Int.fmod_nonneg_of_pos x hy
  have hry : Int.fmod x y < y := Int.fmod_lt_of_pos x hy
  have hyR : (0:ℝ) < (y : ℝ) := by exact_mod_cast hy
  have keyR : (y:ℝ) * (Int.fdiv x y : ℝ) + (Int.fmod x y : ℝ) = (x : ℝ) := by
    exact_mod_cast key
  have hr0R : (0:ℝ) ≤ (Int.fmod x y : ℝ) := by exact_mod_cast hr0
  have hryR : (Int.fmod x y : ℝ) < (y : ℝ) := by exact_mod_cast hry
  apply Zfloor_imp
  constructor
  · rw [le_div_iff₀ hyR]
    nlinarith
  · rw [div_lt_iff₀ hyR]
    push_cast
    nlinarith

/-- Coq `Raux.Zfloor_div`: `Zfloor (x / y) = x / y` for `y ≠ 0`, where the
    right-hand division is Coq's `Z.div`, i.e. *floor* division — Lean's
    `Int.fdiv` (equal to Lean's Euclidean `/` for positive divisors; see the
    convention note in LCC/Lib/Coqlib.lean). -/
theorem Zfloor_div (x y : Int) (hy : y ≠ 0) :
    Zfloor ((x : ℝ) / (y : ℝ)) = Int.fdiv x y := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have h1 : Int.fdiv x y = Int.fdiv (-x) (-y) := (Int.neg_fdiv_neg x y).symm
    have h2 : (x:ℝ) / (y:ℝ) = ((-x : Int):ℝ) / ((-y : Int):ℝ) := by
      push_cast; rw [neg_div_neg_eq]
    rw [h1, h2]
    exact Zfloor_div_pos (-x) (by omega)
  · exact Zfloor_div_pos x hpos

/-- Coq `Raux.Ztrunc_div`: `Ztrunc (x / y) = Z.quot x y` for `y ≠ 0`; Coq's
    `Z.quot` (truncated division) is Lean's `Int.tdiv`. -/
theorem Ztrunc_div (x y : Int) (hy : y ≠ 0) :
    Ztrunc ((x : ℝ) / (y : ℝ)) = Int.tdiv x y := by
  -- reduce to nonnegative numerator via `Ztrunc_opp` / `Int.neg_tdiv`,
  -- then to positive divisor via `Int.tdiv_neg`.
  have main : ∀ a : Int, 0 ≤ a → ∀ b : Int, 0 < b →
      Ztrunc ((a : ℝ) / (b : ℝ)) = Int.tdiv a b := by
    intro a ha b hb
    have hnn : (0:ℝ) ≤ (a:ℝ) / (b:ℝ) := by
      apply div_nonneg <;> [exact_mod_cast ha; exact_mod_cast hb.le]
    rw [Ztrunc_floor hnn, Zfloor_div a b (by omega), Int.fdiv_eq_ediv_of_nonneg a hb.le,
        Int.tdiv_eq_ediv_of_nonneg ha]
  have main2 : ∀ a b : Int, 0 < b → Ztrunc ((a : ℝ) / (b : ℝ)) = Int.tdiv a b := by
    intro a b hb
    rcases le_or_gt 0 a with ha | ha
    · exact main a ha b hb
    · have : (a:ℝ) / (b:ℝ) = -(((-a : Int):ℝ) / (b:ℝ)) := by push_cast; ring
      rw [this, Ztrunc_opp, main (-a) (by omega) b hb, ← Int.neg_tdiv, neg_neg]
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have : (x:ℝ) / (y:ℝ) = -((x:ℝ) / ((-y : Int):ℝ)) := by push_cast; ring
    rw [this, Ztrunc_opp, main2 x (-y) (by omega), ← Int.tdiv_neg, neg_neg]
  · exact main2 x y hpos

/-! ## Radix powers — Coq `Raux` section `pow` -/

section Pow

variable (r : Radix)

/-- Coq `Raux.radix_pos`: `0 < IZR r`. -/
theorem radix_pos : (0:ℝ) < (r.val : ℝ) := by exact_mod_cast radix_gt_0 r

/-- `1 < (r : ℝ)` (implicit in Coq, via `IZR_lt` + `radix_gt_1`). -/
theorem radix_gt_1R : (1:ℝ) < (r.val : ℝ) := by exact_mod_cast radix_gt_1 r

/-- Coq `Raux.bpow`: the radix power `r ^ e` as a real (Mathlib `zpow`).
    Coq defines it by cases on the sign of `e` via `Zpower_pos` and `Rinv`;
    `zpow` is extensionally the same function (`IZR_Zpower`, `bpow_opp`). -/
def bpow (e : Int) : ℝ := (r.val : ℝ) ^ e

/-- Coq `Raux.bpow_ge_0`. Mathlib: `zpow_nonneg`. -/
theorem bpow_ge_0 (e : Int) : 0 ≤ bpow r e := zpow_nonneg (radix_pos r).le e

/-- Coq `Raux.bpow_gt_0`. Mathlib: `zpow_pos`. -/
theorem bpow_gt_0 (e : Int) : 0 < bpow r e := zpow_pos (radix_pos r) e

/-- Coq `Raux.bpow_plus`. Mathlib: `zpow_add₀`. -/
theorem bpow_plus (e1 e2 : Int) : bpow r (e1 + e2) = bpow r e1 * bpow r e2 :=
  zpow_add₀ (radix_pos r).ne' e1 e2

/-- Coq `Raux.bpow_1`. Mathlib: `zpow_one`. -/
theorem bpow_1 : bpow r 1 = (r.val : ℝ) := zpow_one _

/-- Coq `Raux.bpow_plus_1`: `bpow (e + 1) = r * bpow e`. -/
theorem bpow_plus_1 (e : Int) : bpow r (e + 1) = (r.val : ℝ) * bpow r e := by
  rw [show e + 1 = 1 + e by ring, bpow_plus, bpow_1]

/-- Coq `Raux.bpow_opp`: `bpow (-e) = (bpow e)⁻¹`. Mathlib: `zpow_neg`. -/
theorem bpow_opp (e : Int) : bpow r (-e) = (bpow r e)⁻¹ := zpow_neg _ e

/-- Coq `Raux.IZR_Zpower`: for `0 ≤ e`, the integer power `Zpower r e`
    (LCC/Flocq/Reals/Zaux.lean) casts to `bpow r e`. -/
theorem IZR_Zpower {e : Int} (he : 0 ≤ e) :
    ((Zpower r.val e : Int) : ℝ) = bpow r e := by
  rw [Zpower_of_nonneg _ he]
  unfold bpow
  have h2 : (r.val : ℝ) ^ e = (r.val : ℝ) ^ ((e.toNat : Int)) := by
    rw [Int.toNat_of_nonneg he]
  rw [h2, zpow_natCast]
  push_cast
  ring

/-- Coq `Raux.bpow_lt`: `e1 < e2 → bpow e1 < bpow e2`.
    Mathlib: `zpow_lt_zpow_right₀`. -/
theorem bpow_lt {e1 e2 : Int} (h : e1 < e2) : bpow r e1 < bpow r e2 :=
  zpow_lt_zpow_right₀ (radix_gt_1R r) h

/-- Coq `Raux.lt_bpow`: `bpow e1 < bpow e2 → e1 < e2`. -/
theorem lt_bpow {e1 e2 : Int} (h : bpow r e1 < bpow r e2) : e1 < e2 :=
  (zpow_lt_zpow_iff_right₀ (radix_gt_1R r)).mp h

/-- Coq `Raux.bpow_le`: `e1 ≤ e2 → bpow e1 ≤ bpow e2`.
    Mathlib: `zpow_le_zpow_right₀`. -/
theorem bpow_le {e1 e2 : Int} (h : e1 ≤ e2) : bpow r e1 ≤ bpow r e2 :=
  zpow_le_zpow_right₀ (radix_gt_1R r).le h

/-- Coq `Raux.le_bpow`: `bpow e1 ≤ bpow e2 → e1 ≤ e2`. -/
theorem le_bpow {e1 e2 : Int} (h : bpow r e1 ≤ bpow r e2) : e1 ≤ e2 :=
  (zpow_le_zpow_iff_right₀ (radix_gt_1R r)).mp h

/-- Coq `Raux.bpow_inj`. -/
theorem bpow_inj {e1 e2 : Int} (h : bpow r e1 = bpow r e2) : e1 = e2 :=
  le_antisymm (le_bpow r h.le) (le_bpow r h.ge)

/-! ### Magnitude — Coq `Raux.mag` and its lemma suite

    Coq constructs `mag` from `ln`; we use Mathlib's `Int.log` on the
    natural-number radix `r.val.toNat` (`= r.val` since a radix is `≥ 2`). -/

/-- Helper (not in Coq): the radix viewed as a `ℕ` is `> 1`, as `Int.log`
    requires. -/
theorem radix_toNat_gt_1 : 1 < r.val.toNat := by
  have := r.prop; omega

/-- Helper (not in Coq): cast plumbing `((r.val.toNat : ℕ) : ℝ) = (r.val : ℝ)`. -/
theorem radix_toNat_cast : ((r.val.toNat : ℕ) : ℝ) = (r.val : ℝ) := by
  have := r.prop
  have h : (r.val.toNat : Int) = r.val := Int.toNat_of_nonneg (by omega)
  exact_mod_cast congrArg (fun z : Int => (z : ℝ)) h

/-- Helper (not in Coq): `bpow` with the `ℕ`-cast base, the form produced by
    `Int.log` lemmas. -/
theorem bpow_natCast_radix (e : Int) :
    ((r.val.toNat : ℕ) : ℝ) ^ e = bpow r e := by
  rw [radix_toNat_cast]; rfl

/-- Coq `Raux.mag` (the integer value `mag_val (mag x)`): the unique `e` with
    `bpow (e - 1) ≤ |x| < bpow e` for `x ≠ 0`.  Built on Mathlib's `Int.log`.
    Deviation: Coq's `mag 0` is unspecified; ours is `1`. -/
def mag (x : ℝ) : Int := Int.log r.val.toNat |x| + 1

/-- Coq `Raux.bpow_mag_le` (also the lower half of Coq's `mag` sig-property):
    `x ≠ 0 → bpow (mag x - 1) ≤ |x|`. Mathlib: `Int.zpow_log_le_self`. -/
theorem bpow_mag_le (x : ℝ) (hx : x ≠ 0) : bpow r (mag r x - 1) ≤ |x| := by
  have h0 : 0 < |x| := abs_pos.mpr hx
  have h := Int.zpow_log_le_self (R := ℝ) (radix_toNat_gt_1 r) h0
  rw [show mag r x - 1 = Int.log r.val.toNat |x| by simp [mag], ← bpow_natCast_radix]
  exact h

/-- Coq `Raux.bpow_mag_gt`: `|x| < bpow (mag x)` (all `x`).
    Mathlib: `Int.lt_zpow_succ_log_self`. -/
theorem bpow_mag_gt (x : ℝ) : |x| < bpow r (mag r x) := by
  have h := Int.lt_zpow_succ_log_self (R := ℝ) (radix_toNat_gt_1 r) |x|
  rw [show mag r x = Int.log r.val.toNat |x| + 1 from rfl, ← bpow_natCast_radix]
  exact h

/-- Coq `Raux.bpow_lt_bpow`: `bpow (e1 - 1) < bpow e2 → e1 ≤ e2`. -/
theorem bpow_lt_bpow {e1 e2 : Int} (h : bpow r (e1 - 1) < bpow r e2) : e1 ≤ e2 := by
  have := lt_bpow r h; omega

/-- Coq `Raux.bpow_unique`: two exponents bracketing the same positive real
    are equal. -/
theorem bpow_unique (x : ℝ) (e1 e2 : Int)
    (h1 : bpow r (e1 - 1) ≤ x ∧ x < bpow r e1)
    (h2 : bpow r (e2 - 1) ≤ x ∧ x < bpow r e2) : e1 = e2 :=
  le_antisymm
    (bpow_lt_bpow r (lt_of_le_of_lt h1.1 h2.2))
    (bpow_lt_bpow r (lt_of_le_of_lt h2.1 h1.2))

/-- Coq `Raux.mag_unique`. -/
theorem mag_unique (x : ℝ) (e : Int)
    (h : bpow r (e - 1) ≤ |x| ∧ |x| < bpow r e) : mag r x = e := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h
    exact absurd h.1 (not_le.mpr (bpow_gt_0 r (e - 1)))
  exact bpow_unique r |x| (mag r x) e ⟨bpow_mag_le r x hx, bpow_mag_gt r x⟩ h

/-- Coq `Raux.mag_opp`. -/
theorem mag_opp (x : ℝ) : mag r (-x) = mag r x := by simp [mag]

/-- Coq `Raux.mag_abs`. -/
theorem mag_abs (x : ℝ) : mag r |x| = mag r x := by simp [mag]

/-- Coq `Raux.mag_unique_pos`: like `mag_unique` but with the absolute value
    stripped (positivity is implied by the lower bound). -/
theorem mag_unique_pos (x : ℝ) (e : Int)
    (h : bpow r (e - 1) ≤ x ∧ x < bpow r e) : mag r x = e := by
  apply mag_unique
  rwa [abs_of_pos (lt_of_lt_of_le (bpow_gt_0 r (e - 1)) h.1)]

/-- Coq `Raux.mag_le_abs`: `x ≠ 0 → |x| ≤ |y| → mag x ≤ mag y`.
    Mathlib: `Int.log_mono_right`. -/
theorem mag_le_abs (x y : ℝ) (hx : x ≠ 0) (hxy : |x| ≤ |y|) :
    mag r x ≤ mag r y := by
  unfold mag
  have := Int.log_mono_right (b := r.val.toNat) (abs_pos.mpr hx) hxy
  omega

/-- Coq `Raux.mag_le`: `0 < x → x ≤ y → mag x ≤ mag y`. -/
theorem mag_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : mag r x ≤ mag r y :=
  mag_le_abs r x y hx.ne' (by rw [abs_of_pos hx, abs_of_pos (hx.trans_le hxy)]; exact hxy)

/-- Coq `Raux.lt_mag`: `0 < y → mag x < mag y → x < y`. -/
theorem lt_mag (x y : ℝ) (hy : 0 < y) (h : mag r x < mag r y) : x < y := by
  by_contra hc
  exact absurd (mag_le r y x hy (not_lt.mp hc)) (by omega)

/-- Coq `Raux.mag_bpow`: `mag (bpow e) = e + 1`. Mathlib: `Int.log_zpow`. -/
theorem mag_bpow (e : Int) : mag r (bpow r e) = e + 1 := by
  unfold mag
  rw [abs_of_pos (bpow_gt_0 r e), ← bpow_natCast_radix,
      Int.log_zpow (radix_toNat_gt_1 r)]

/-- Coq `Raux.mag_mult_bpow`: `x ≠ 0 → mag (x * bpow e) = mag x + e`. -/
theorem mag_mult_bpow (x : ℝ) (e : Int) (hx : x ≠ 0) :
    mag r (x * bpow r e) = mag r x + e := by
  apply mag_unique
  rw [abs_mul, abs_of_pos (bpow_gt_0 r e)]
  constructor
  · rw [show mag r x + e - 1 = (mag r x - 1) + e by ring, bpow_plus]
    exact mul_le_mul_of_nonneg_right (bpow_mag_le r x hx) (bpow_ge_0 r e)
  · rw [bpow_plus]
    exact mul_lt_mul_of_pos_right (bpow_mag_gt r x) (bpow_gt_0 r e)

/-- Coq `Raux.mag_le_bpow`: `x ≠ 0 → |x| < bpow e → mag x ≤ e`. -/
theorem mag_le_bpow (x : ℝ) (e : Int) (hx : x ≠ 0) (h : |x| < bpow r e) :
    mag r x ≤ e :=
  bpow_lt_bpow r (lt_of_le_of_lt (bpow_mag_le r x hx) h)

/-- Coq `Raux.mag_gt_bpow`: `bpow e ≤ |x| → e < mag x`. -/
theorem mag_gt_bpow (x : ℝ) (e : Int) (h : bpow r e ≤ |x|) : e < mag r x :=
  lt_bpow r (lt_of_le_of_lt h (bpow_mag_gt r x))

/-- Coq `Raux.mag_ge_bpow`: `bpow (e - 1) ≤ |x| → e ≤ mag x`. -/
theorem mag_ge_bpow (x : ℝ) (e : Int) (h : bpow r (e - 1) ≤ |x|) : e ≤ mag r x := by
  have := mag_gt_bpow r x (e - 1) h; omega

/-- Coq `Raux.mag_le_Zpower`: `m ≠ 0 → |m| < Zpower r e → mag (m : ℝ) ≤ e`. -/
theorem mag_le_Zpower (m : Int) (e : Int) (hm : m ≠ 0)
    (h : |m| < Zpower r.val e) : mag r (m : ℝ) ≤ e := by
  rcases le_or_gt 0 e with he | he
  · apply mag_le_bpow _ _ _ (by exact_mod_cast hm)
    rw [← IZR_Zpower r he]
    calc |(m : ℝ)| = ((|m| : Int) : ℝ) := by push_cast; ring
    _ < _ := by exact_mod_cast h
  · rw [Zpower_of_neg _ he] at h
    exact absurd h (by simp [abs_nonneg])

/-- Coq `Raux.mag_gt_Zpower`: `m ≠ 0 → Zpower r e ≤ |m| → e < mag (m : ℝ)`. -/
theorem mag_gt_Zpower (m : Int) (e : Int) (hm : m ≠ 0)
    (h : Zpower r.val e ≤ |m|) : e < mag r (m : ℝ) := by
  apply mag_gt_bpow
  rcases le_or_gt 0 e with he | he
  · rw [← IZR_Zpower r he]
    calc ((Zpower r.val e : Int) : ℝ) ≤ ((|m| : Int) : ℝ) := by exact_mod_cast h
    _ = |(m : ℝ)| := by push_cast; ring
  · calc bpow r e ≤ bpow r 0 := bpow_le r he.le
    _ = 1 := rfl
    _ ≤ |(m : ℝ)| := by
        have h0 : (0 : Int) < |m| := abs_pos.mpr hm
        have : (1 : Int) ≤ |m| := h0
        calc (1:ℝ) = ((1 : Int) : ℝ) := by norm_num
        _ ≤ ((|m| : Int) : ℝ) := by exact_mod_cast this
        _ = |(m : ℝ)| := by push_cast; ring

/-- Coq `Raux.mag_1`: `mag 1 = 1`. -/
theorem mag_1 : mag r 1 = 1 := by
  have h := mag_bpow r 0
  rw [show bpow r 0 = 1 from zpow_zero _] at h
  simpa using h

end Pow

/-! ## `cond_Ropp` — Coq `Raux` section `cond_Ropp` -/

/-- Coq `Raux.cond_Ropp`: negate a real when the boolean (a sign) is set. -/
def cond_Ropp (b : Bool) (m : ℝ) : ℝ := if b then -m else m

/-- Coq `Raux.IZR_cond_Zopp`: casting commutes with conditional negation
    (`cond_Zopp` is the kernel's, LCC/Flocq/Round.lean). -/
theorem IZR_cond_Zopp (b : Bool) (m : Int) :
    ((cond_Zopp b m : Int) : ℝ) = cond_Ropp b (m : ℝ) := by
  cases b <;> simp [cond_Zopp, cond_Ropp]

/-- Coq `Raux.abs_cond_Ropp`. -/
theorem abs_cond_Ropp (b : Bool) (m : ℝ) : |cond_Ropp b m| = |m| := by
  cases b <;> simp [cond_Ropp]

/-- Coq `Raux.cond_Ropp_Rlt_bool`: `cond_Ropp (Rlt_bool m 0) m = |m|`. -/
theorem cond_Ropp_Rlt_bool (m : ℝ) : cond_Ropp (Rlt_bool m 0) m = |m| := by
  by_cases h : m < 0
  · rw [Rlt_bool_true h]; simp [cond_Ropp, abs_of_neg h]
  · rw [Rlt_bool_false (not_lt.mp h)]; simp [cond_Ropp, abs_of_nonneg (not_lt.mp h)]

/-- Coq `Raux.Rlt_bool_cond_Ropp`: for `0 < x`, `Rlt_bool (cond_Ropp sx x) 0 = sx`. -/
theorem Rlt_bool_cond_Ropp (x : ℝ) (sx : Bool) (hx : 0 < x) :
    Rlt_bool (cond_Ropp sx x) 0 = sx := by
  cases sx
  · exact Rlt_bool_false (by simpa [cond_Ropp] using hx.le)
  · exact Rlt_bool_true (by simpa [cond_Ropp] using hx)

/-- Coq `Raux.cond_Ropp_involutive`. -/
theorem cond_Ropp_involutive (b : Bool) (x : ℝ) :
    cond_Ropp b (cond_Ropp b x) = x := by
  cases b <;> simp [cond_Ropp]

/-- Coq `Raux.cond_Ropp_inj`. -/
theorem cond_Ropp_inj (b : Bool) (x y : ℝ)
    (h : cond_Ropp b x = cond_Ropp b y) : x = y := by
  rw [← cond_Ropp_involutive b x, h, cond_Ropp_involutive]

/-- Coq `Raux.cond_Ropp_mult_l`. -/
theorem cond_Ropp_mult_l (b : Bool) (x y : ℝ) :
    cond_Ropp b (x * y) = cond_Ropp b x * y := by
  cases b <;> simp [cond_Ropp]

/-- Coq `Raux.cond_Ropp_mult_r`. -/
theorem cond_Ropp_mult_r (b : Bool) (x y : ℝ) :
    cond_Ropp b (x * y) = x * cond_Ropp b y := by
  cases b <;> simp [cond_Ropp]

/-- Coq `Raux.cond_Ropp_plus`. -/
theorem cond_Ropp_plus (b : Bool) (x y : ℝ) :
    cond_Ropp b (x + y) = cond_Ropp b x + cond_Ropp b y := by
  cases b <;> simp [cond_Ropp] <;> ring

end

end LCC.Flocq
