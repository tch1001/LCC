/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Generic_fmt.v` (Flocq 4.2.2): generic floating-point
  formats (`generic_format`), scaled mantissas, and the `round` function with
  its correctness/monotonicity suite.

  Source of truth: /home/degen2/lcc/flocq/Core/Generic_fmt.v

  Conventions:
  - Coq section variables `beta`/`fexp`/`rnd` become explicit arguments;
    the Coq classes `Valid_exp`, `Valid_rnd`, `Exp_not_FTZ`, `Monotone_exp`
    become Lean classes over `fexp`/`rnd` used as instance-implicits.
  - Coq `/2` is written `(1/2 : ℝ)` (matching LCC/Flocq/Reals/Raux.lean's
    `Rcompare_floor_ceil_middle`).

  Coverage: every declaration of Generic_fmt.v is ported (including
  `subnormal_exponent` and the ties-to-zero trio `Znearest0`/`valid_rnd_N0`/
  `round_N0_pt` + `round_N0_opp`), except the four `only parsing`
  backward-compatibility notations `rndDN`/`rndUP`/`rndZR`/`rndNA`
  (Generic_fmt.v:2420-2423, aliases of `Zfloor`/`Zceil`/`Ztrunc`/
  `ZnearestA` kept for Flocq 1.4 clients) — use the target names.
  - `generic_format_satisfies_any` is stated with the `satisfies_any`
    structure from LCC/Flocq/Reals/Round_pred.lean.
-/

import LCC.Flocq.Reals.Float_prop
import LCC.Flocq.Reals.Round_pred

namespace LCC.Flocq

noncomputable section

/-! ## Valid exponent functions — Coq `Generic_fmt.Valid_exp` -/

/-- Coq `Generic_fmt.Valid_exp`: what it takes to be a good `fexp`. -/
class Valid_exp (fexp : Int → Int) : Prop where
  valid_exp : ∀ k : Int,
    ((fexp k < k) → fexp (k + 1) ≤ k) ∧
    (k ≤ fexp k →
      fexp (fexp k + 1) ≤ fexp k ∧ ∀ l : Int, l ≤ fexp k → fexp l = fexp k)


/-! ## Valid rounding functions — Coq `Generic_fmt.Valid_rnd` -/

/-- Coq `Generic_fmt.Valid_rnd`: an integer rounding function `ℝ → ℤ`
    (monotone, identity on integers). -/
class Valid_rnd (rnd : ℝ → Int) : Prop where
  Zrnd_le : ∀ x y : ℝ, x ≤ y → rnd x ≤ rnd y
  Zrnd_IZR : ∀ n : Int, rnd ((n : Int) : ℝ) = n

export Valid_rnd (Zrnd_le Zrnd_IZR)

/-- Coq `Generic_fmt.Zrnd_DN_or_UP`: a valid rounding is floor or ceil,
    pointwise. -/
theorem Zrnd_DN_or_UP (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    rnd x = Zfloor x ∨ rnd x = Zceil x := by
  by_cases hint : ((Zfloor x : Int) : ℝ) = x
  · left
    have h1 : rnd x = rnd ((Zfloor x : Int) : ℝ) := by rw [hint]
    rw [h1, Zrnd_IZR (rnd := rnd)]
  · have hfl : Zfloor x ≤ rnd x := by
      have h := Zrnd_le (rnd := rnd) _ _ (Zfloor_lb x)
      rwa [Zrnd_IZR (rnd := rnd)] at h
    have hcl : rnd x ≤ Zceil x := by
      have h := Zrnd_le (rnd := rnd) _ _ (Zceil_ub x)
      rwa [Zrnd_IZR (rnd := rnd)] at h
    have hceq : Zceil x = Zfloor x + 1 := Zceil_floor_neq hint
    rcases le_or_gt (rnd x) (Zfloor x) with h | h
    · left; omega
    · right; omega

/-- Coq `Generic_fmt.Zrnd_ZR_or_AW`. -/
theorem Zrnd_ZR_or_AW (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    rnd x = Ztrunc x ∨ rnd x = Zaway x := by
  unfold Ztrunc Zaway
  rcases Zrnd_DN_or_UP rnd x with h | h
  · by_cases hx : x < 0
    · right; rw [if_pos hx]; exact h
    · left; rw [if_neg hx]; exact h
  · by_cases hx : x < 0
    · left; rw [if_pos hx]; exact h
    · right; rw [if_neg hx]; exact h

/-- Coq `Generic_fmt.Zrnd_opp`: the rounding function mirrored around 0. -/
def Zrnd_opp (rnd : ℝ → Int) (x : ℝ) : Int := -(rnd (-x))

/-- Coq `Generic_fmt.valid_rnd_opp`. -/
instance valid_rnd_opp (rnd : ℝ → Int) [Valid_rnd rnd] : Valid_rnd (Zrnd_opp rnd) where
  Zrnd_le x y hxy := by
    unfold Zrnd_opp
    have := Zrnd_le (rnd := rnd) (-y) (-x) (by linarith)
    omega
  Zrnd_IZR n := by
    unfold Zrnd_opp
    have : ((-n : Int) : ℝ) = -((n : Int) : ℝ) := by push_cast; ring
    rw [← this, Zrnd_IZR (rnd := rnd)]
    omega

/-- Coq `Generic_fmt.valid_rnd_DN`. -/
instance valid_rnd_DN : Valid_rnd Zfloor where
  Zrnd_le _ _ h := Zfloor_le h
  Zrnd_IZR := Zfloor_IZR

/-- Coq `Generic_fmt.valid_rnd_UP`. -/
instance valid_rnd_UP : Valid_rnd Zceil where
  Zrnd_le _ _ h := Zceil_le h
  Zrnd_IZR := Zceil_IZR

/-- Coq `Generic_fmt.valid_rnd_ZR`. -/
instance valid_rnd_ZR : Valid_rnd Ztrunc where
  Zrnd_le _ _ h := Ztrunc_le h
  Zrnd_IZR := Ztrunc_IZR

/-- Coq `Generic_fmt.valid_rnd_AW`. -/
instance valid_rnd_AW : Valid_rnd Zaway where
  Zrnd_le _ _ h := Zaway_le h
  Zrnd_IZR := Zaway_IZR


section Format

variable (beta : Radix) (fexp : Int → Int)

/-- Coq `Generic_fmt.valid_exp_large`: being "large" propagates upward. -/
theorem valid_exp_large [Valid_exp fexp] (k l : Int)
    (hk : fexp k < k) (h : k ≤ l) : fexp l < l := by
  by_contra hl
  push_neg at hl
  have H := ((Valid_exp.valid_exp (fexp := fexp) l).2 hl).2 k (by omega)
  omega

/-- Coq `Generic_fmt.valid_exp_large'`. -/
theorem valid_exp_large' [Valid_exp fexp] (k l : Int)
    (hk : fexp k < k) (h : l ≤ k) : fexp l < k := by
  by_contra hl
  push_neg at hl
  have H := ((Valid_exp.valid_exp (fexp := fexp) l).2 (by omega)).2 k (by omega)
  omega

/-- Coq `Generic_fmt.cexp`: canonical exponent. -/
def cexp (x : ℝ) : Int := fexp (mag beta x)

/-- Coq `Generic_fmt.canonical`. -/
def canonical (f : FlocqFloat beta) : Prop := f.Fexp = cexp beta fexp (F2R f)

/-- Coq `Generic_fmt.scaled_mantissa`. -/
def scaled_mantissa (x : ℝ) : ℝ := x * bpow beta (-(cexp beta fexp x))

/-- Coq `Generic_fmt.generic_format`: the numbers representable with the
    canonical exponent. -/
def generic_format (x : ℝ) : Prop :=
  x = F2R (⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩ : FlocqFloat beta)

/-- Helper (Coq inlines it): `x * bpow (-e) * bpow e = x`. -/
theorem mul_bpow_neg_cancel (x : ℝ) (e : Int) :
    x * bpow beta (-e) * bpow beta e = x := by
  rw [mul_assoc, ← bpow_plus, show -e + e = 0 by ring,
      show bpow beta 0 = 1 from zpow_zero _, mul_one]

/-- Helper (Coq inlines it): splitting a power at a smaller exponent. -/
theorem bpow_split (e c : Int) (h : c ≤ e) :
    bpow beta e = ((Zpower beta.val (e - c) : Int) : ℝ) * bpow beta c := by
  rw [IZR_Zpower beta (by omega : (0:Int) ≤ e - c), ← bpow_plus]
  congr 1
  ring

/-- Coq `Generic_fmt.generic_format_0`. -/
theorem generic_format_0 : generic_format beta fexp 0 := by
  have h : Ztrunc ((0:ℝ) * bpow beta (-(cexp beta fexp 0))) = 0 := by
    rw [zero_mul, show (0:ℝ) = ((0:Int):ℝ) by norm_num, Ztrunc_IZR]
  unfold generic_format scaled_mantissa
  rw [h, F2R_0]

/-- Coq `Generic_fmt.cexp_opp`. -/
theorem cexp_opp (x : ℝ) : cexp beta fexp (-x) = cexp beta fexp x := by
  unfold cexp
  rw [mag_opp]

/-- Coq `Generic_fmt.cexp_abs`. -/
theorem cexp_abs (x : ℝ) : cexp beta fexp |x| = cexp beta fexp x := by
  unfold cexp
  rw [mag_abs]

/-- Coq `Generic_fmt.canonical_generic_format`. -/
theorem canonical_generic_format (x : ℝ) (hx : generic_format beta fexp x) :
    ∃ f : FlocqFloat beta, x = F2R f ∧ canonical beta fexp f := by
  refine ⟨⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩, hx, ?_⟩
  unfold canonical
  rw [← hx]

/-- Coq `Generic_fmt.generic_format_bpow`. -/
theorem generic_format_bpow (e : Int) (h : fexp (e + 1) ≤ e) :
    generic_format beta fexp (bpow beta e) := by
  unfold generic_format scaled_mantissa cexp
  rw [mag_bpow, ← bpow_plus,
      ← IZR_Zpower beta (by omega : (0:Int) ≤ e + -(fexp (e + 1))), Ztrunc_IZR]
  unfold F2R
  simp only
  rw [IZR_Zpower beta (by omega : (0:Int) ≤ e + -(fexp (e + 1))), ← bpow_plus]
  congr 1
  ring

/-- Coq `Generic_fmt.generic_format_bpow'`. -/
theorem generic_format_bpow' [Valid_exp fexp] (e : Int) (h : fexp e ≤ e) :
    generic_format beta fexp (bpow beta e) := by
  apply generic_format_bpow
  rcases lt_or_eq_of_le h with h' | h'
  · exact (Valid_exp.valid_exp (fexp := fexp) e).1 h'
  · have h2 := ((Valid_exp.valid_exp (fexp := fexp) e).2 (by omega)).1
    rw [h'] at h2
    exact h2

/-- Coq `Generic_fmt.generic_format_F2R`. -/
theorem generic_format_F2R (m e : Int)
    (h : m ≠ 0 → cexp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) ≤ e) :
    generic_format beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) := by
  by_cases hm : m = 0
  · subst hm
    rw [F2R_0]
    exact generic_format_0 beta fexp
  · specialize h hm
    set e' := cexp beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) with he'
    have key : scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) =
        ((m * Zpower beta.val (e - e') : Int) : ℝ) := by
      unfold scaled_mantissa
      rw [← he']
      conv_lhs => rw [F2R_change_exp beta e' m e h]
      unfold F2R
      simp only
      rw [mul_assoc, ← bpow_plus, show e' + -e' = 0 by ring,
          show bpow beta 0 = 1 from zpow_zero _, mul_one]
    unfold generic_format
    rw [key, Ztrunc_IZR, ← he']
    exact F2R_change_exp beta e' m e h

/-- Coq `Generic_fmt.generic_format_F2R'`. -/
theorem generic_format_F2R' (x : ℝ) (f : FlocqFloat beta)
    (h1 : F2R f = x) (h2 : x ≠ 0 → cexp beta fexp x ≤ f.Fexp) :
    generic_format beta fexp x := by
  obtain ⟨m, e⟩ := f
  rw [← h1]
  apply generic_format_F2R
  intro hm
  rw [h1]
  exact h2 (fun h0 => hm (eq_0_F2R beta m e (by rw [h1, h0])))

/-- Coq `Generic_fmt.canonical_opp`. -/
theorem canonical_opp (m e : Int)
    (h : canonical beta fexp (⟨m, e⟩ : FlocqFloat beta)) :
    canonical beta fexp (⟨-m, e⟩ : FlocqFloat beta) := by
  unfold canonical at h ⊢
  simp only at h ⊢
  rw [F2R_Zopp, cexp_opp]
  exact h

/-- Coq `Generic_fmt.canonical_abs`. -/
theorem canonical_abs (m e : Int)
    (h : canonical beta fexp (⟨m, e⟩ : FlocqFloat beta)) :
    canonical beta fexp (⟨|m|, e⟩ : FlocqFloat beta) := by
  unfold canonical at h ⊢
  simp only at h ⊢
  rw [F2R_Zabs, cexp_abs]
  exact h

/-- Coq `Generic_fmt.canonical_0`. -/
theorem canonical_0 : canonical beta fexp (⟨0, fexp (mag beta 0)⟩ : FlocqFloat beta) := by
  unfold canonical cexp
  simp only
  rw [F2R_0]

/-- Coq `Generic_fmt.canonical_unique`. -/
theorem canonical_unique (f1 f2 : FlocqFloat beta)
    (h1 : canonical beta fexp f1) (h2 : canonical beta fexp f2)
    (h : F2R f1 = F2R f2) : f1 = f2 := by
  obtain ⟨m1, e1⟩ := f1
  obtain ⟨m2, e2⟩ := f2
  unfold canonical at h1 h2
  simp only at h1 h2
  have he : e1 = e2 := by rw [h1, h2, h]
  subst he
  have := eq_F2R beta e1 m1 m2 h
  rw [this]

/-- Coq `Generic_fmt.scaled_mantissa_generic`: for a format number the scaled
    mantissa is an integer. -/
theorem scaled_mantissa_generic (x : ℝ) (hx : generic_format beta fexp x) :
    scaled_mantissa beta fexp x =
      ((Ztrunc (scaled_mantissa beta fexp x) : Int) : ℝ) := by
  set n := Ztrunc (scaled_mantissa beta fexp x) with hn
  set c := cexp beta fexp x with hc
  have hx' : x = (n : ℝ) * bpow beta c := hx
  show x * bpow beta (-c) = (n : ℝ)
  rw [hx', mul_assoc, ← bpow_plus, show c + -c = 0 by ring,
      show bpow beta 0 = 1 from zpow_zero _, mul_one]

/-- Coq `Generic_fmt.scaled_mantissa_mult_bpow`. -/
theorem scaled_mantissa_mult_bpow (x : ℝ) :
    scaled_mantissa beta fexp x * bpow beta (cexp beta fexp x) = x :=
  mul_bpow_neg_cancel beta x _

/-- Coq `Generic_fmt.scaled_mantissa_0`. -/
theorem scaled_mantissa_0 : scaled_mantissa beta fexp 0 = 0 := zero_mul _

/-- Coq `Generic_fmt.scaled_mantissa_opp`. -/
theorem scaled_mantissa_opp (x : ℝ) :
    scaled_mantissa beta fexp (-x) = -scaled_mantissa beta fexp x := by
  unfold scaled_mantissa
  rw [cexp_opp]
  ring

/-- Coq `Generic_fmt.scaled_mantissa_abs`. -/
theorem scaled_mantissa_abs (x : ℝ) :
    scaled_mantissa beta fexp |x| = |scaled_mantissa beta fexp x| := by
  unfold scaled_mantissa
  rw [cexp_abs, abs_mul, abs_of_pos (bpow_gt_0 beta _)]

/-- Coq `Generic_fmt.generic_format_opp`. -/
theorem generic_format_opp (x : ℝ) (hx : generic_format beta fexp x) :
    generic_format beta fexp (-x) := by
  unfold generic_format
  rw [scaled_mantissa_opp, cexp_opp, Ztrunc_opp, F2R_Zopp]
  exact congrArg Neg.neg hx

/-- Coq `Generic_fmt.generic_format_abs`. -/
theorem generic_format_abs (x : ℝ) (hx : generic_format beta fexp x) :
    generic_format beta fexp |x| := by
  unfold generic_format
  rw [scaled_mantissa_abs, cexp_abs, Ztrunc_abs, F2R_Zabs]
  exact congrArg abs hx

/-- Coq `Generic_fmt.generic_format_abs_inv`. -/
theorem generic_format_abs_inv (x : ℝ) (hx : generic_format beta fexp |x|) :
    generic_format beta fexp x := by
  rcases le_or_gt 0 x with h | h
  · rwa [abs_of_nonneg h] at hx
  · rw [abs_of_neg h] at hx
    have := generic_format_opp beta fexp (-x) hx
    rwa [neg_neg] at this

/-- Coq `Generic_fmt.cexp_fexp`. -/
theorem cexp_fexp (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ |x| ∧ |x| < bpow beta ex) :
    cexp beta fexp x = fexp ex := by
  unfold cexp
  rw [mag_unique beta x ex hx]

/-- Coq `Generic_fmt.cexp_fexp_pos`. -/
theorem cexp_fexp_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) :
    cexp beta fexp x = fexp ex := by
  apply cexp_fexp
  rwa [abs_of_pos (lt_of_lt_of_le (bpow_gt_0 beta (ex - 1)) hx.1)]

/-- Coq `Generic_fmt.mantissa_small_pos`. -/
theorem mantissa_small_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (he : ex ≤ fexp ex) :
    0 < x * bpow beta (-(fexp ex)) ∧ x * bpow beta (-(fexp ex)) < 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le (bpow_gt_0 beta (ex - 1)) hx.1
  constructor
  · exact mul_pos hx0 (bpow_gt_0 beta _)
  · have hlt : x < bpow beta (fexp ex) := lt_of_lt_of_le hx.2 (bpow_le beta he)
    calc x * bpow beta (-(fexp ex))
        < bpow beta (fexp ex) * bpow beta (-(fexp ex)) :=
          mul_lt_mul_of_pos_right hlt (bpow_gt_0 beta _)
    _ = 1 := by
          rw [← bpow_plus, show fexp ex + -(fexp ex) = 0 by ring]
          exact zpow_zero _

/-- Coq `Generic_fmt.scaled_mantissa_lt_1`. -/
theorem scaled_mantissa_lt_1 [Valid_exp fexp] (x : ℝ) (ex : Int)
    (Ex : |x| < bpow beta ex) (He : ex ≤ fexp ex) :
    |scaled_mantissa beta fexp x| < 1 := by
  by_cases hx : x = 0
  · rw [hx, scaled_mantissa_0, abs_zero]
    norm_num
  · have Ex1 : bpow beta (mag beta x - 1) ≤ |x| := bpow_mag_le beta x hx
    have Ex2 : |x| < bpow beta (mag beta x) := bpow_mag_gt beta x
    have h1 : mag beta x ≤ fexp ex := by
      have : mag beta x ≤ ex := bpow_lt_bpow beta (lt_of_le_of_lt Ex1 Ex)
      omega
    have h2 : fexp (mag beta x) = fexp ex :=
      ((Valid_exp.valid_exp (fexp := fexp) ex).2 He).2 (mag beta x) h1
    have hsm : |scaled_mantissa beta fexp x| = |x| * bpow beta (-(fexp (mag beta x))) := by
      unfold scaled_mantissa cexp
      rw [abs_mul, abs_of_pos (bpow_gt_0 beta _)]
    rw [hsm]
    have hmag : mag beta x ≤ fexp (mag beta x) := by omega
    exact (mantissa_small_pos beta fexp |x| (mag beta x) ⟨Ex1, Ex2⟩ hmag).2

/-- Coq `Generic_fmt.scaled_mantissa_lt_bpow`. -/
theorem scaled_mantissa_lt_bpow (x : ℝ) :
    |scaled_mantissa beta fexp x| < bpow beta (mag beta x - cexp beta fexp x) := by
  have h : |scaled_mantissa beta fexp x| = |x| * bpow beta (-(cexp beta fexp x)) := by
    unfold scaled_mantissa
    rw [abs_mul, abs_of_pos (bpow_gt_0 beta _)]
  rw [h, show mag beta x - cexp beta fexp x = mag beta x + -(cexp beta fexp x) by ring,
      bpow_plus]
  exact mul_lt_mul_of_pos_right (bpow_mag_gt beta x) (bpow_gt_0 beta _)

/-- Coq `Generic_fmt.mag_generic_gt`. -/
theorem mag_generic_gt [Valid_exp fexp] (x : ℝ) (hx : x ≠ 0)
    (hg : generic_format beta fexp x) : cexp beta fexp x < mag beta x := by
  by_contra h
  push_neg at h
  have hlt := scaled_mantissa_lt_1 beta fexp x (mag beta x) (bpow_mag_gt beta x)
    (by unfold cexp at h; omega)
  have hgen := scaled_mantissa_generic beta fexp x hg
  have hz : Ztrunc (scaled_mantissa beta fexp x) = 0 := by
    have h1 : |((Ztrunc (scaled_mantissa beta fexp x) : Int) : ℝ)| < 1 := by
      rw [← hgen]
      exact hlt
    have h2 : |Ztrunc (scaled_mantissa beta fexp x)| < 1 := by exact_mod_cast h1
    rcases abs_lt.mp h2 with ⟨u, v⟩
    omega
  apply hx
  have hxn : x = F2R (⟨Ztrunc (scaled_mantissa beta fexp x),
      cexp beta fexp x⟩ : FlocqFloat beta) := hg
  rw [hz, F2R_0] at hxn
  exact hxn

/-- Coq `Generic_fmt.mantissa_DN_small_pos`. -/
theorem mantissa_DN_small_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (he : ex ≤ fexp ex) :
    Zfloor (x * bpow beta (-(fexp ex))) = 0 := by
  have h := mantissa_small_pos beta fexp x ex hx he
  apply Zfloor_imp
  constructor <;> push_cast <;> linarith [h.1, h.2]

/-- Coq `Generic_fmt.mantissa_UP_small_pos`. -/
theorem mantissa_UP_small_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (he : ex ≤ fexp ex) :
    Zceil (x * bpow beta (-(fexp ex))) = 1 := by
  have h := mantissa_small_pos beta fexp x ex hx he
  apply Zceil_imp
  constructor <;> push_cast <;> linarith [h.1, h.2]

/-- Coq `Generic_fmt.generic_format_discrete`. -/
theorem generic_format_discrete (x : ℝ) (m : Int)
    (hx : F2R (⟨m, cexp beta fexp x⟩ : FlocqFloat beta) < x ∧
          x < F2R (⟨m + 1, cexp beta fexp x⟩ : FlocqFloat beta)) :
    ¬ generic_format beta fexp x := by
  intro hf
  set e := cexp beta fexp x with he
  set n := Ztrunc (scaled_mantissa beta fexp x) with hn
  have hxn : x = F2R (⟨n, e⟩ : FlocqFloat beta) := hf
  have h1 : m < n := lt_F2R beta e m n (by rw [← hxn]; exact hx.1)
  have h2 : n < m + 1 := lt_F2R beta e n (m + 1) (by rw [← hxn]; exact hx.2)
  omega

/-- Coq `Generic_fmt.generic_format_canonical`. -/
theorem generic_format_canonical (f : FlocqFloat beta)
    (hf : canonical beta fexp f) : generic_format beta fexp (F2R f) := by
  obtain ⟨m, e⟩ := f
  unfold canonical at hf
  simp only at hf
  have key : scaled_mantissa beta fexp (F2R (⟨m, e⟩ : FlocqFloat beta)) = (m : ℝ) := by
    unfold scaled_mantissa
    rw [← hf]
    show F2R (⟨m, e⟩ : FlocqFloat beta) * bpow beta (-e) = (m : ℝ)
    unfold F2R
    simp only
    rw [mul_assoc, ← bpow_plus, show e + -e = 0 by ring,
        show bpow beta 0 = 1 from zpow_zero _, mul_one]
  unfold generic_format
  rw [← hf, key, Ztrunc_IZR]

/-- Coq `Generic_fmt.generic_format_ge_bpow`. -/
theorem generic_format_ge_bpow (emin : Int) (hemin : ∀ e, emin ≤ fexp e)
    (x : ℝ) (hx : 0 < x) (hg : generic_format beta fexp x) :
    bpow beta emin ≤ x := by
  set n := Ztrunc (scaled_mantissa beta fexp x) with hn
  have hxn : x = F2R (⟨n, cexp beta fexp x⟩ : FlocqFloat beta) := hg
  have hnpos : 0 < n := gt_0_F2R beta n (cexp beta fexp x) (by rw [← hxn]; exact hx)
  calc bpow beta emin ≤ bpow beta (cexp beta fexp x) := bpow_le beta (hemin _)
  _ ≤ F2R (⟨n, cexp beta fexp x⟩ : FlocqFloat beta) := bpow_le_F2R beta n _ hnpos
  _ = x := hxn.symm

/-- Coq `Generic_fmt.abs_lt_bpow_prec` (holds for FLX, FLT, FTZ). -/
theorem abs_lt_bpow_prec (prec : Int) (hp : ∀ e, e - prec ≤ fexp e) (x : ℝ) :
    |x| < bpow beta (prec + cexp beta fexp x) := by
  by_cases hx : x = 0
  · rw [hx, abs_zero]
    exact bpow_gt_0 beta _
  · calc |x| < bpow beta (mag beta x) := bpow_mag_gt beta x
    _ ≤ bpow beta (prec + cexp beta fexp x) := by
        apply bpow_le
        have := hp (mag beta x)
        unfold cexp
        omega

/-- Coq `Generic_fmt.generic_format_bpow_inv'`. -/
theorem generic_format_bpow_inv' (e : Int)
    (he : generic_format beta fexp (bpow beta e)) : fexp (e + 1) ≤ e := by
  by_contra hc
  push_neg at hc
  have hsm : scaled_mantissa beta fexp (bpow beta e) = bpow beta (e - fexp (e + 1)) := by
    unfold scaled_mantissa cexp
    rw [mag_bpow, ← bpow_plus]
    congr 1
    try ring
  have h01 : 0 < bpow beta (e - fexp (e + 1)) := bpow_gt_0 beta _
  have hlt1 : bpow beta (e - fexp (e + 1)) < 1 := by
    have := bpow_lt beta (show e - fexp (e + 1) < 0 by omega)
    rwa [show bpow beta 0 = 1 from zpow_zero _] at this
  have hz : Ztrunc (scaled_mantissa beta fexp (bpow beta e)) = 0 := by
    rw [hsm, Ztrunc_floor (le_of_lt h01)]
    apply Zfloor_imp
    constructor <;> push_cast <;> linarith
  have hxn : bpow beta e = F2R (⟨Ztrunc (scaled_mantissa beta fexp (bpow beta e)),
      cexp beta fexp (bpow beta e)⟩ : FlocqFloat beta) := he
  rw [hz, F2R_0] at hxn
  exact absurd hxn (ne_of_gt (bpow_gt_0 beta e))

/-- Coq `Generic_fmt.generic_format_bpow_inv`. -/
theorem generic_format_bpow_inv [Valid_exp fexp] (e : Int)
    (he : generic_format beta fexp (bpow beta e)) : fexp e ≤ e := by
  have h' := generic_format_bpow_inv' beta fexp e he
  have := valid_exp_large' fexp (e + 1) e (by omega) (by omega)
  omega


/-! ## The `round` function — Coq `Generic_fmt` section `Fcore_generic_round_pos` -/

/-- Coq `Generic_fmt.round`: round `x` by applying the integer rounding
    function `rnd` to the scaled mantissa. -/
def round (rnd : ℝ → Int) (x : ℝ) : ℝ :=
  F2R (⟨rnd (scaled_mantissa beta fexp x), cexp beta fexp x⟩ : FlocqFloat beta)

/-- Unfolding helper (Coq unfolds `round` inline): `round` at a point whose
    magnitude is bracketed by `ex`. -/
theorem round_eq_fexp (rnd : ℝ → Int) (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) :
    round beta fexp rnd x =
      ((rnd (x * bpow beta (-(fexp ex))) : Int) : ℝ) * bpow beta (fexp ex) := by
  have hce : cexp beta fexp x = fexp ex := cexp_fexp_pos beta fexp x ex hx
  unfold round F2R scaled_mantissa
  simp only
  rw [hce]

/-- Coq `Generic_fmt.round_bounded_large_pos`. -/
theorem round_bounded_large_pos (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (ex : Int)
    (he : fexp ex < ex) (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) :
    bpow beta (ex - 1) ≤ round beta fexp rnd x ∧
      round beta fexp rnd x ≤ bpow beta ex := by
  rw [round_eq_fexp beta fexp rnd x ex hx]
  rcases Zrnd_DN_or_UP rnd (x * bpow beta (-(fexp ex))) with hr | hr <;> rw [hr]
  · constructor
    · rw [bpow_split beta (ex - 1) (fexp ex) (by omega)]
      apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta _)
      have hfl : Zpower beta.val (ex - 1 - fexp ex) ≤ Zfloor (x * bpow beta (-(fexp ex))) := by
        apply Zfloor_lub
        rw [IZR_Zpower beta (by omega : (0:Int) ≤ ex - 1 - fexp ex)]
        have hsplit : bpow beta (ex - 1 - fexp ex) =
            bpow beta (ex - 1) * bpow beta (-(fexp ex)) := by
          rw [← bpow_plus]; congr 1; try ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hx.1 (bpow_ge_0 beta _)
      exact_mod_cast hfl
    · have h1 : ((Zfloor (x * bpow beta (-(fexp ex))) : Int) : ℝ) * bpow beta (fexp ex) ≤ x := by
        calc ((Zfloor (x * bpow beta (-(fexp ex))) : Int) : ℝ) * bpow beta (fexp ex)
            ≤ (x * bpow beta (-(fexp ex))) * bpow beta (fexp ex) :=
              mul_le_mul_of_nonneg_right (Zfloor_lb _) (bpow_ge_0 beta _)
        _ = x := mul_bpow_neg_cancel beta x _
      exact h1.trans hx.2.le
  · constructor
    · apply hx.1.trans
      calc x = (x * bpow beta (-(fexp ex))) * bpow beta (fexp ex) :=
            (mul_bpow_neg_cancel beta x _).symm
      _ ≤ ((Zceil (x * bpow beta (-(fexp ex))) : Int) : ℝ) * bpow beta (fexp ex) :=
            mul_le_mul_of_nonneg_right (Zceil_ub _) (bpow_ge_0 beta _)
    · rw [bpow_split beta ex (fexp ex) (by omega)]
      apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta _)
      have hcl : Zceil (x * bpow beta (-(fexp ex))) ≤ Zpower beta.val (ex - fexp ex) := by
        apply Zceil_glb
        rw [IZR_Zpower beta (by omega : (0:Int) ≤ ex - fexp ex)]
        have hsplit : bpow beta (ex - fexp ex) = bpow beta ex * bpow beta (-(fexp ex)) := by
          rw [← bpow_plus]; congr 1; try ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hx.2.le (bpow_ge_0 beta _)
      exact_mod_cast hcl

/-- Coq `Generic_fmt.round_bounded_small_pos`. -/
theorem round_bounded_small_pos (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (ex : Int)
    (he : ex ≤ fexp ex) (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) :
    round beta fexp rnd x = 0 ∨ round beta fexp rnd x = bpow beta (fexp ex) := by
  rw [round_eq_fexp beta fexp rnd x ex hx]
  rcases Zrnd_DN_or_UP rnd (x * bpow beta (-(fexp ex))) with hr | hr <;> rw [hr]
  · left
    rw [mantissa_DN_small_pos beta fexp x ex hx he]
    simp
  · right
    rw [mantissa_UP_small_pos beta fexp x ex hx he]
    simp

/-- Bounds `bpow (mag x - 1) ≤ x < bpow (mag x)` for positive `x`
    (helper; Coq destructs `mag` instead). -/
theorem mag_bounds_pos (x : ℝ) (hx : 0 < x) :
    bpow beta (mag beta x - 1) ≤ x ∧ x < bpow beta (mag beta x) := by
  have h1 := bpow_mag_le beta x hx.ne'
  have h2 := bpow_mag_gt beta x
  rw [abs_of_pos hx] at h1 h2
  exact ⟨h1, h2⟩

/-- Coq `Generic_fmt.round_le_pos`. -/
theorem round_le_pos [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x y : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) :
    round beta fexp rnd x ≤ round beta fexp rnd y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have Hex := mag_bounds_pos beta x hx
  have Hey := mag_bounds_pos beta y hy
  set ex := mag beta x with hex
  set ey := mag beta y with hey
  have He : ex ≤ ey := bpow_lt_bpow beta (lt_of_le_of_lt Hex.1 (lt_of_le_of_lt hxy Hey.2))
  have Heq : fexp ex = fexp ey → round beta fexp rnd x ≤ round beta fexp rnd y := by
    intro h
    have hcx : cexp beta fexp x = fexp ex := cexp_fexp_pos beta fexp x ex Hex
    have hcy : cexp beta fexp y = fexp ey := cexp_fexp_pos beta fexp y ey Hey
    rw [round_eq_fexp beta fexp rnd x ex Hex, round_eq_fexp beta fexp rnd y ey Hey, ← h]
    apply mul_le_mul_of_nonneg_right _ (bpow_ge_0 beta _)
    have : rnd (x * bpow beta (-(fexp ex))) ≤ rnd (y * bpow beta (-(fexp ex))) :=
      Zrnd_le _ _ (mul_le_mul_of_nonneg_right hxy (bpow_ge_0 beta _))
    exact_mod_cast this
  rcases le_or_gt ey (fexp ey) with Hy1 | Hy1
  · exact Heq (((Valid_exp.valid_exp (fexp := fexp) ey).2 Hy1).2 ex (by omega))
  · rcases lt_or_eq_of_le He with He' | He'
    · have hry : bpow beta (ey - 1) ≤ round beta fexp rnd y :=
        (round_bounded_large_pos beta fexp rnd y ey Hy1 Hey).1
      refine le_trans ?_ hry
      rcases le_or_gt ex (fexp ex) with Hx1 | Hx1
      · rcases round_bounded_small_pos beta fexp rnd x ex Hx1 Hex with hr | hr <;> rw [hr]
        · exact bpow_ge_0 beta _
        · apply bpow_le
          have hv := ((Valid_exp.valid_exp (fexp := fexp) ex).2 Hx1).2 ey
          by_contra hcon
          push_neg at hcon
          have := hv (by omega)
          omega
      · exact (round_bounded_large_pos beta fexp rnd x ex Hx1 Hex).2.trans
          (bpow_le beta (by omega))
    · exact Heq (by rw [He'])

/-- Coq `Generic_fmt.round_generic`. -/
theorem round_generic (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : generic_format beta fexp x) : round beta fexp rnd x = x := by
  unfold round
  rw [scaled_mantissa_generic beta fexp x hx, Zrnd_IZR (rnd := rnd)]
  exact hx.symm

/-- Coq `Generic_fmt.round_0`. -/
theorem round_0 (rnd : ℝ → Int) [Valid_rnd rnd] : round beta fexp rnd 0 = 0 := by
  unfold round
  rw [show scaled_mantissa beta fexp 0 = ((0 : Int) : ℝ) by
        rw [scaled_mantissa_0]; norm_num,
      Zrnd_IZR (rnd := rnd), F2R_0]

/-- Coq `Generic_fmt.exp_small_round_0_pos`. -/
theorem exp_small_round_0_pos (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex)
    (h : round beta fexp rnd x = 0) : ex ≤ fexp ex := by
  by_contra V
  push_neg at V
  have h1 := (round_bounded_large_pos beta fexp rnd x ex V hx).1
  rw [h] at h1
  exact absurd h1 (not_le.mpr (bpow_gt_0 beta _))

/-- Coq `Generic_fmt.generic_format_round_pos`. -/
theorem generic_format_round_pos [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) (hx : 0 < x) :
    generic_format beta fexp (round beta fexp rnd x) := by
  have Hex := mag_bounds_pos beta x hx
  set ex := mag beta x with hexd
  rcases le_or_gt ex (fexp ex) with He | He
  · rcases round_bounded_small_pos beta fexp rnd x ex He Hex with hr | hr <;> rw [hr]
    · exact generic_format_0 beta fexp
    · exact generic_format_bpow beta fexp (fexp ex)
        ((Valid_exp.valid_exp (fexp := fexp) ex).2 He).1
  · have Hr := round_bounded_large_pos beta fexp rnd x ex He Hex
    rcases le_or_gt (bpow beta ex) (round beta fexp rnd x) with Hr2 | Hr2
    · have heq : round beta fexp rnd x = bpow beta ex := le_antisymm Hr.2 Hr2
      rw [heq]
      exact generic_format_bpow beta fexp ex ((Valid_exp.valid_exp (fexp := fexp) ex).1 He)
    · have hrw : round beta fexp rnd x =
          F2R (⟨rnd (scaled_mantissa beta fexp x), cexp beta fexp x⟩ : FlocqFloat beta) := rfl
      rw [hrw]
      apply generic_format_F2R
      intro _
      rw [← hrw,
          cexp_fexp_pos beta fexp (round beta fexp rnd x) ex ⟨Hr.1, Hr2⟩,
          cexp_fexp_pos beta fexp x ex Hex]

/-- Coq `Generic_fmt.round_ext`. -/
theorem round_ext (rnd1 rnd2 : ℝ → Int) (h : ∀ x, rnd1 x = rnd2 x) (x : ℝ) :
    round beta fexp rnd1 x = round beta fexp rnd2 x := by
  unfold round
  rw [h]

/-- Coq `Generic_fmt.round_opp`. -/
theorem round_opp (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    round beta fexp rnd (-x) = -(round beta fexp (Zrnd_opp rnd) x) := by
  unfold round
  rw [cexp_opp, scaled_mantissa_opp, ← F2R_Zopp]
  congr 2
  unfold Zrnd_opp
  omega


/-! ## Rounding: monotonicity and format membership — Coq `Generic_fmt`
    sections `monotone`, `monotone_abs` and the following theorems -/

/-- Helper (Coq inlines it via `Zrnd_IZR 0`): rounding preserves
    nonnegativity. -/
theorem round_ge_0 (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ round beta fexp rnd x := by
  apply F2R_ge_0
  show (0:Int) ≤ rnd (scaled_mantissa beta fexp x)
  have h : ((0 : Int) : ℝ) ≤ scaled_mantissa beta fexp x := by
    unfold scaled_mantissa
    push_cast
    exact mul_nonneg hx (bpow_ge_0 beta _)
  have h2 := Zrnd_le (rnd := rnd) _ _ h
  rwa [Zrnd_IZR (rnd := rnd)] at h2

/-- Helper (Coq inlines it via `Zrnd_IZR 0`): rounding preserves
    nonpositivity. -/
theorem round_le_0 (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (hx : x ≤ 0) :
    round beta fexp rnd x ≤ 0 := by
  apply F2R_le_0
  show rnd (scaled_mantissa beta fexp x) ≤ (0:Int)
  have h : scaled_mantissa beta fexp x ≤ ((0 : Int) : ℝ) := by
    unfold scaled_mantissa
    push_cast
    have hb := bpow_gt_0 beta (-(cexp beta fexp x))
    nlinarith
  have h2 := Zrnd_le (rnd := rnd) _ _ h
  rwa [Zrnd_IZR (rnd := rnd)] at h2

/-- Helper (Coq inlines it via `Ropp_involutive`): `round` at `x` through the
    mirrored rounding function at `-x`. -/
theorem round_opp' (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    round beta fexp rnd x = -(round beta fexp (Zrnd_opp rnd) (-x)) := by
  have h := round_opp beta fexp rnd (-x)
  rwa [neg_neg] at h

/-- Coq `Generic_fmt.round_DN_or_UP`. -/
theorem round_DN_or_UP (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    round beta fexp rnd x = round beta fexp Zfloor x ∨
      round beta fexp rnd x = round beta fexp Zceil x := by
  unfold round
  rcases Zrnd_DN_or_UP rnd (scaled_mantissa beta fexp x) with h | h
  · left; rw [h]
  · right; rw [h]

/-- Coq `Generic_fmt.round_ZR_or_AW`. -/
theorem round_ZR_or_AW (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) :
    round beta fexp rnd x = round beta fexp Ztrunc x ∨
      round beta fexp rnd x = round beta fexp Zaway x := by
  unfold round
  rcases Zrnd_ZR_or_AW rnd (scaled_mantissa beta fexp x) with h | h
  · left; rw [h]
  · right; rw [h]

/-- Coq `Generic_fmt.round_le`. -/
theorem round_le [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x y : ℝ)
    (hxy : x ≤ y) : round beta fexp rnd x ≤ round beta fexp rnd y := by
  rcases lt_trichotomy x 0 with Hx | Hx | Hx
  · rcases lt_or_ge y 0 with Hy | Hy
    · have h := round_le_pos beta fexp (Zrnd_opp rnd) (-y) (-x)
        (by linarith) (by linarith)
      rw [round_opp' beta fexp rnd x, round_opp' beta fexp rnd y]
      linarith
    · exact le_trans (round_le_0 beta fexp rnd x Hx.le)
        (round_ge_0 beta fexp rnd y Hy)
  · rw [Hx, round_0]
    exact round_ge_0 beta fexp rnd y (by linarith)
  · exact round_le_pos beta fexp rnd x y Hx hxy

/-- Coq `Generic_fmt.round_ge_generic`. -/
theorem round_ge_generic [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x y : ℝ) (hx : generic_format beta fexp x) (hxy : x ≤ y) :
    x ≤ round beta fexp rnd y := by
  rw [← round_generic beta fexp rnd x hx]
  exact round_le beta fexp rnd x y hxy

/-- Coq `Generic_fmt.round_le_generic`. -/
theorem round_le_generic [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x y : ℝ) (hy : generic_format beta fexp y) (hxy : x ≤ y) :
    round beta fexp rnd x ≤ y := by
  rw [← round_generic beta fexp rnd y hy]
  exact round_le beta fexp rnd x y hxy

/-- Coq `Generic_fmt.round_abs_abs`: transfer a property of rounding of
    nonnegative reals to absolute values. -/
theorem round_abs_abs (P : ℝ → ℝ → Prop)
    (hP : ∀ (rnd : ℝ → Int), Valid_rnd rnd → ∀ y : ℝ, 0 ≤ y →
      P y (round beta fexp rnd y))
    (rnd : ℝ → Int) [hr : Valid_rnd rnd] (x : ℝ) :
    P |x| |round beta fexp rnd x| := by
  rcases le_or_gt 0 x with Hx | Hx
  · rw [abs_of_nonneg Hx, abs_of_nonneg (round_ge_0 beta fexp rnd x Hx)]
    exact hP rnd hr x Hx
  · rw [abs_of_neg Hx, abs_of_nonpos (round_le_0 beta fexp rnd x Hx.le)]
    rw [round_opp' beta fexp rnd x, neg_neg]
    exact hP (Zrnd_opp rnd) (valid_rnd_opp rnd) (-x) (by linarith)

/-- Coq `Generic_fmt.round_bounded_large`. -/
theorem round_bounded_large (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (ex : Int)
    (he : fexp ex < ex) (hx : bpow beta (ex - 1) ≤ |x| ∧ |x| < bpow beta ex) :
    bpow beta (ex - 1) ≤ |round beta fexp rnd x| ∧
      |round beta fexp rnd x| ≤ bpow beta ex := by
  have H := round_abs_abs beta fexp
    (fun t rt => (bpow beta (ex - 1) ≤ t ∧ t < bpow beta ex) →
      bpow beta (ex - 1) ≤ rt ∧ rt ≤ bpow beta ex) ?_ rnd x
  · exact H hx
  · intro rnd' hr' y _ hy
    haveI := hr'
    exact round_bounded_large_pos beta fexp rnd' y ex he hy

/-- Coq `Generic_fmt.exp_small_round_0`. -/
theorem exp_small_round_0 (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ |x| ∧ |x| < bpow beta ex)
    (h : round beta fexp rnd x = 0) : ex ≤ fexp ex := by
  have habs : |round beta fexp rnd x| = 0 := by rw [h, abs_zero]
  have H := round_abs_abs beta fexp
    (fun t rt => (bpow beta (ex - 1) ≤ t ∧ t < bpow beta ex) → rt = 0 →
      ex ≤ fexp ex) ?_ rnd x
  · exact H hx habs
  · intro rnd' hr' y _ hy hy0
    haveI := hr'
    exact exp_small_round_0_pos beta fexp rnd' y ex hy hy0

/-- Coq `Generic_fmt.abs_round_ge_generic`. -/
theorem abs_round_ge_generic [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x y : ℝ) (hx : generic_format beta fexp x) (hxy : x ≤ |y|) :
    x ≤ |round beta fexp rnd y| := by
  have H := round_abs_abs beta fexp (fun t rt => x ≤ t → x ≤ rt) ?_ rnd y
  · exact H hxy
  · intro rnd' hr' z _ hz
    haveI := hr'
    exact round_ge_generic beta fexp rnd' x z hx hz

/-- Coq `Generic_fmt.abs_round_le_generic`. -/
theorem abs_round_le_generic [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x y : ℝ) (hy : generic_format beta fexp y) (hxy : |x| ≤ y) :
    |round beta fexp rnd x| ≤ y := by
  have H := round_abs_abs beta fexp (fun t rt => t ≤ y → rt ≤ y) ?_ rnd x
  · exact H hxy
  · intro rnd' hr' z _ hz
    haveI := hr'
    exact round_le_generic beta fexp rnd' z y hy hz

/-- Coq `Generic_fmt.round_DN_opp` (uses Mathlib `Int.floor_neg`). -/
theorem round_DN_opp (x : ℝ) :
    round beta fexp Zfloor (-x) = -(round beta fexp Zceil x) := by
  unfold round
  rw [scaled_mantissa_opp, cexp_opp, ← F2R_Zopp]
  congr 2
  show Zfloor (-(scaled_mantissa beta fexp x)) = -(Zceil (scaled_mantissa beta fexp x))
  unfold Zfloor Zceil
  exact Int.floor_neg

/-- Coq `Generic_fmt.round_UP_opp` (uses Mathlib `Int.ceil_neg`). -/
theorem round_UP_opp (x : ℝ) :
    round beta fexp Zceil (-x) = -(round beta fexp Zfloor x) := by
  unfold round
  rw [scaled_mantissa_opp, cexp_opp, ← F2R_Zopp]
  congr 2
  show Zceil (-(scaled_mantissa beta fexp x)) = -(Zfloor (scaled_mantissa beta fexp x))
  unfold Zfloor Zceil
  exact Int.ceil_neg

/-- Coq `Generic_fmt.round_ZR_opp`. -/
theorem round_ZR_opp (x : ℝ) :
    round beta fexp Ztrunc (-x) = -(round beta fexp Ztrunc x) := by
  unfold round
  rw [scaled_mantissa_opp, cexp_opp, Ztrunc_opp, F2R_Zopp]

/-- Coq `Generic_fmt.round_ZR_abs`. -/
theorem round_ZR_abs (x : ℝ) :
    round beta fexp Ztrunc |x| = |round beta fexp Ztrunc x| := by
  rcases le_or_gt 0 x with Hx | Hx
  · rw [abs_of_nonneg Hx, abs_of_nonneg (round_ge_0 beta fexp Ztrunc x Hx)]
  · rw [abs_of_neg Hx, round_ZR_opp,
        abs_of_nonpos (round_le_0 beta fexp Ztrunc x Hx.le)]

/-- Coq `Generic_fmt.round_AW_opp`. -/
theorem round_AW_opp (x : ℝ) :
    round beta fexp Zaway (-x) = -(round beta fexp Zaway x) := by
  unfold round
  rw [scaled_mantissa_opp, cexp_opp, Zaway_opp, F2R_Zopp]

/-- Coq `Generic_fmt.round_AW_abs`. -/
theorem round_AW_abs (x : ℝ) :
    round beta fexp Zaway |x| = |round beta fexp Zaway x| := by
  rcases le_or_gt 0 x with Hx | Hx
  · rw [abs_of_nonneg Hx, abs_of_nonneg (round_ge_0 beta fexp Zaway x Hx)]
  · rw [abs_of_neg Hx, round_AW_opp,
        abs_of_nonpos (round_le_0 beta fexp Zaway x Hx.le)]

/-- Coq `Generic_fmt.round_ZR_DN`. -/
theorem round_ZR_DN (x : ℝ) (hx : 0 ≤ x) :
    round beta fexp Ztrunc x = round beta fexp Zfloor x := by
  unfold round
  congr 2
  apply Ztrunc_floor
  unfold scaled_mantissa
  exact mul_nonneg hx (bpow_ge_0 beta _)

/-- Coq `Generic_fmt.round_ZR_UP`. -/
theorem round_ZR_UP (x : ℝ) (hx : x ≤ 0) :
    round beta fexp Ztrunc x = round beta fexp Zceil x := by
  unfold round
  congr 2
  apply Ztrunc_ceil
  unfold scaled_mantissa
  have hb := bpow_gt_0 beta (-(cexp beta fexp x))
  nlinarith

/-- Coq `Generic_fmt.round_AW_UP`. -/
theorem round_AW_UP (x : ℝ) (hx : 0 ≤ x) :
    round beta fexp Zaway x = round beta fexp Zceil x := by
  unfold round
  congr 2
  apply Zaway_ceil
  unfold scaled_mantissa
  exact mul_nonneg hx (bpow_ge_0 beta _)

/-- Coq `Generic_fmt.round_AW_DN`. -/
theorem round_AW_DN (x : ℝ) (hx : x ≤ 0) :
    round beta fexp Zaway x = round beta fexp Zfloor x := by
  unfold round
  congr 2
  apply Zaway_floor
  unfold scaled_mantissa
  have hb := bpow_gt_0 beta (-(cexp beta fexp x))
  nlinarith

/-- Coq `Generic_fmt.generic_format_round`. -/
theorem generic_format_round [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd]
    (x : ℝ) : generic_format beta fexp (round beta fexp rnd x) := by
  rcases lt_trichotomy x 0 with Hx | Hx | Hx
  · rcases round_DN_or_UP beta fexp rnd x with h | h <;> rw [h]
    · have h2 : round beta fexp Zfloor x = -(round beta fexp Zceil (-x)) := by
        conv_lhs => rw [show x = -(-x) by ring]
        exact round_DN_opp beta fexp (-x)
      rw [h2]
      exact generic_format_opp beta fexp _
        (generic_format_round_pos beta fexp Zceil (-x) (by linarith))
    · have h2 : round beta fexp Zceil x = -(round beta fexp Zfloor (-x)) := by
        conv_lhs => rw [show x = -(-x) by ring]
        exact round_UP_opp beta fexp (-x)
      rw [h2]
      exact generic_format_opp beta fexp _
        (generic_format_round_pos beta fexp Zfloor (-x) (by linarith))
  · rw [Hx, round_0]
    exact generic_format_0 beta fexp
  · exact generic_format_round_pos beta fexp rnd x Hx

/-- Coq `Generic_fmt.round_DN_pt`. -/
theorem round_DN_pt [Valid_exp fexp] (x : ℝ) :
    Rnd_DN_pt (generic_format beta fexp) x (round beta fexp Zfloor x) := by
  refine ⟨generic_format_round beta fexp Zfloor x, ?_, ?_⟩
  · conv_rhs => rw [← scaled_mantissa_mult_bpow beta fexp x]
    unfold round F2R
    exact mul_le_mul_of_nonneg_right (Zfloor_lb _) (bpow_ge_0 beta _)
  · intro g hg hgx
    exact round_ge_generic beta fexp Zfloor g x hg hgx

/-- Coq `Generic_fmt.generic_format_satisfies_any`. -/
theorem generic_format_satisfies_any [Valid_exp fexp] :
    satisfies_any (generic_format beta fexp) :=
  ⟨generic_format_0 beta fexp, generic_format_opp beta fexp,
    fun x => ⟨round beta fexp Zfloor x, round_DN_pt beta fexp x⟩⟩

/-- Coq `Generic_fmt.round_UP_pt`. -/
theorem round_UP_pt [Valid_exp fexp] (x : ℝ) :
    Rnd_UP_pt (generic_format beta fexp) x (round beta fexp Zceil x) := by
  have h : round beta fexp Zceil x = -(round beta fexp Zfloor (-x)) := by
    conv_lhs => rw [show x = -(-x) by ring]
    exact round_UP_opp beta fexp (-x)
  have hup := Rnd_UP_pt_opp (generic_format beta fexp)
    (generic_format_opp beta fexp) (-x) _ (round_DN_pt beta fexp (-x))
  rw [neg_neg] at hup
  rwa [h]

/-- Coq `Generic_fmt.round_ZR_pt`. -/
theorem round_ZR_pt [Valid_exp fexp] (x : ℝ) :
    Rnd_ZR_pt (generic_format beta fexp) x (round beta fexp Ztrunc x) := by
  constructor
  · intro hx
    rw [round_ZR_DN beta fexp x hx]
    exact round_DN_pt beta fexp x
  · intro hx
    rw [round_ZR_UP beta fexp x hx]
    exact round_UP_pt beta fexp x

/-- Coq `Generic_fmt.round_DN_small_pos`. -/
theorem round_DN_small_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (he : ex ≤ fexp ex) :
    round beta fexp Zfloor x = 0 := by
  rw [round_eq_fexp beta fexp Zfloor x ex hx,
      mantissa_DN_small_pos beta fexp x ex hx he]
  norm_num

/-- Coq `Generic_fmt.round_UP_small_pos`. -/
theorem round_UP_small_pos (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (he : ex ≤ fexp ex) :
    round beta fexp Zceil x = bpow beta (fexp ex) := by
  rw [round_eq_fexp beta fexp Zceil x ex hx,
      mantissa_UP_small_pos beta fexp x ex hx he]
  norm_num

/-- Coq `Generic_fmt.round_DN_UP_lt`. -/
theorem round_DN_UP_lt [Valid_exp fexp] (x : ℝ)
    (hx : ¬ generic_format beta fexp x) :
    round beta fexp Zfloor x < x ∧ x < round beta fexp Zceil x := by
  have hd := round_DN_pt beta fexp x
  have hu := round_UP_pt beta fexp x
  constructor
  · rcases lt_or_eq_of_le hd.2.1 with h | h
    · exact h
    · exact absurd (h ▸ hd.1) hx
  · rcases lt_or_eq_of_le hu.2.1 with h | h
    · exact h
    · have hgen : generic_format beta fexp x := by rw [h]; exact hu.1
      exact absurd hgen hx

/-- Coq `Generic_fmt.generic_format_EM` (classical, via Lean's `Classical.em`). -/
theorem generic_format_EM (x : ℝ) :
    generic_format beta fexp x ∨ ¬ generic_format beta fexp x :=
  Classical.em _

/-- Coq `Generic_fmt.round_large_pos_ge_bpow`. -/
theorem round_large_pos_ge_bpow (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ) (e : Int)
    (hd : 0 < round beta fexp rnd x) (hex : bpow beta e ≤ x) :
    bpow beta e ≤ round beta fexp rnd x := by
  have hx : 0 < x := lt_of_lt_of_le (bpow_gt_0 beta e) hex
  have He := mag_bounds_pos beta x hx
  have h1 : e ≤ mag beta x - 1 := by
    have : e < mag beta x := lt_bpow beta (lt_of_le_of_lt hex He.2)
    omega
  refine le_trans (bpow_le beta h1) ?_
  rcases le_or_gt (mag beta x) (fexp (mag beta x)) with H | H
  · rcases round_bounded_small_pos beta fexp rnd x (mag beta x) H He with hr | hr
    · rw [hr] at hd
      exact absurd hd (lt_irrefl 0)
    · rw [hr]
      exact bpow_le beta (by omega)
  · exact (round_bounded_large_pos beta fexp rnd x (mag beta x) H He).1

/-- Coq `Generic_fmt.mag_round_ZR`. -/
theorem mag_round_ZR [Valid_exp fexp] (x : ℝ)
    (hr : round beta fexp Ztrunc x ≠ 0) :
    mag beta (round beta fexp Ztrunc x) = mag beta x := by
  by_cases hx : x = 0
  · rw [hx, round_0] at hr
    exact absurd rfl hr
  · apply mag_unique
    have Ex1 := bpow_mag_le beta x hx
    have Ex2 := bpow_mag_gt beta x
    rw [← round_ZR_abs]
    constructor
    · apply round_large_pos_ge_bpow beta fexp Ztrunc |x| _ _ Ex1
      rw [round_ZR_abs]
      exact abs_pos.mpr hr
    · apply lt_of_le_of_lt _ Ex2
      rw [round_ZR_DN beta fexp |x| (abs_nonneg x)]
      exact (round_DN_pt beta fexp |x|).2.1

/-- Coq `Generic_fmt.mag_round`. -/
theorem mag_round [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hr : round beta fexp rnd x ≠ 0) :
    mag beta (round beta fexp rnd x) = mag beta x ∨
      |round beta fexp rnd x| =
        bpow beta (max (mag beta x) (fexp (mag beta x))) := by
  rcases round_ZR_or_AW beta fexp rnd x with h | h <;> rw [h] at hr ⊢
  · exact Or.inl (mag_round_ZR beta fexp x hr)
  · by_cases hx : x = 0
    · rw [hx, round_0] at hr
      exact absurd rfl hr
    have Ex1 := bpow_mag_le beta x hx
    have Ex2 := bpow_mag_gt beta x
    rw [← mag_abs beta (round beta fexp Zaway x), ← round_AW_abs]
    rcases le_or_gt (mag beta x) (fexp (mag beta x)) with He | He
    · right
      rw [max_eq_right He, round_AW_UP beta fexp |x| (abs_nonneg x)]
      exact round_UP_small_pos beta fexp |x| (mag beta x) ⟨Ex1, Ex2⟩ He
    · obtain ⟨H1, H2⟩ :=
        round_bounded_large_pos beta fexp Zaway |x| (mag beta x) He ⟨Ex1, Ex2⟩
      rcases lt_or_eq_of_le H2 with H2' | H2'
      · left
        apply mag_unique
        rw [abs_of_pos (lt_of_lt_of_le (bpow_gt_0 beta _) H1)]
        exact ⟨H1, H2'⟩
      · right
        rw [max_eq_left He.le]
        exact H2'

/-- Coq `Generic_fmt.mag_DN`. -/
theorem mag_DN [Valid_exp fexp] (x : ℝ) (hd : 0 < round beta fexp Zfloor x) :
    mag beta (round beta fexp Zfloor x) = mag beta x := by
  have hx : 0 < x := lt_of_lt_of_le hd (round_DN_pt beta fexp x).2.1
  rw [← round_ZR_DN beta fexp x hx.le] at hd ⊢
  exact mag_round_ZR beta fexp x (ne_of_gt hd)

/-- Coq `Generic_fmt.cexp_DN`. -/
theorem cexp_DN [Valid_exp fexp] (x : ℝ) (hd : 0 < round beta fexp Zfloor x) :
    cexp beta fexp (round beta fexp Zfloor x) = cexp beta fexp x := by
  unfold cexp
  rw [mag_DN beta fexp x hd]

/-- Coq `Generic_fmt.scaled_mantissa_DN`. -/
theorem scaled_mantissa_DN [Valid_exp fexp] (x : ℝ)
    (hd : 0 < round beta fexp Zfloor x) :
    scaled_mantissa beta fexp (round beta fexp Zfloor x) =
      ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) := by
  unfold scaled_mantissa
  rw [cexp_DN beta fexp x hd]
  show round beta fexp Zfloor x * _ = _
  unfold round F2R
  rw [mul_assoc, ← bpow_plus,
      show cexp beta fexp x + -(cexp beta fexp x) = 0 by ring,
      show bpow beta 0 = 1 from zpow_zero _, mul_one]
  rfl

/-- Coq `Generic_fmt.generic_N_pt_DN_or_UP`. -/
theorem generic_N_pt_DN_or_UP [Valid_exp fexp] (x f : ℝ)
    (hf : Rnd_N_pt (generic_format beta fexp) x f) :
    f = round beta fexp Zfloor x ∨ f = round beta fexp Zceil x := by
  rcases Rnd_N_pt_DN_or_UP _ x f hf with h | h
  · exact Or.inl (Rnd_DN_pt_unique _ x f _ h (round_DN_pt beta fexp x))
  · exact Or.inr (Rnd_UP_pt_unique _ x f _ h (round_UP_pt beta fexp x))

/-! ## Exponent-function classes — Coq `Generic_fmt` sections `not_FTZ` and
    `monotone_exp` -/

/-- Coq `Generic_fmt.Exp_not_FTZ`. -/
class Exp_not_FTZ : Prop where
  exp_not_FTZ : ∀ e : Int, fexp (fexp e + 1) ≤ fexp e

/-- Coq `Generic_fmt.Monotone_exp`. -/
class Monotone_exp : Prop where
  monotone_exp : ∀ ex ey : Int, ex ≤ ey → fexp ex ≤ fexp ey

/-- Coq `Generic_fmt.monotone_exp_not_FTZ`. -/
instance monotone_exp_not_FTZ [Valid_exp fexp] [Monotone_exp fexp] :
    Exp_not_FTZ fexp where
  exp_not_FTZ e := by
    rcases lt_or_ge (fexp e) e with He | He
    · exact Monotone_exp.monotone_exp (fexp := fexp) _ _ (by omega)
    · exact ((Valid_exp.valid_exp (fexp := fexp) e).2 He).1

/-- Coq `Generic_fmt.subnormal_exponent`: below the flush threshold
    (`e ≤ fexp e`) any format number can be written with exponent `fexp e`. -/
theorem subnormal_exponent [Valid_exp fexp] [Exp_not_FTZ fexp] (e : Int) (x : ℝ)
    (he : e ≤ fexp e) (hx : generic_format beta fexp x) :
    x = F2R (⟨Ztrunc (x * bpow beta (-(fexp e))), fexp e⟩ : FlocqFloat beta) := by
  have hle : fexp e ≤ cexp beta fexp x := by
    have H1 := ((Valid_exp.valid_exp (fexp := fexp) e).2 he).2 (fexp (mag beta x) + 1)
    have H2 := Exp_not_FTZ.exp_not_FTZ (fexp := fexp) (mag beta x)
    unfold cexp
    rcases le_or_gt (fexp e) (fexp (mag beta x)) with h | h
    · exact h
    · have := H1 (by omega)
      omega
  set m := Ztrunc (scaled_mantissa beta fexp x) with hm_def
  have hm : x * bpow beta (-(fexp e)) =
      ((m * Zpower beta.val (cexp beta fexp x - fexp e) : Int) : ℝ) := by
    conv_lhs => rw [hx]
    unfold F2R
    push_cast
    rw [IZR_Zpower beta (by omega), mul_assoc, ← bpow_plus,
        show cexp beta fexp x + -(fexp e) = cexp beta fexp x - fexp e by ring]
  rw [hm, Ztrunc_IZR]
  unfold F2R
  push_cast
  rw [IZR_Zpower beta (by omega), mul_assoc, ← bpow_plus,
      show cexp beta fexp x - fexp e + fexp e = cexp beta fexp x by ring]
  exact hx

/-- Coq `Generic_fmt.cexp_le_bpow`. -/
theorem cexp_le_bpow [Monotone_exp fexp] (x : ℝ) (e : Int) (hx : x ≠ 0)
    (h : |x| < bpow beta e) : cexp beta fexp x ≤ fexp e :=
  Monotone_exp.monotone_exp (fexp := fexp) _ _ (mag_le_bpow beta x e hx h)

/-- Coq `Generic_fmt.cexp_ge_bpow`. -/
theorem cexp_ge_bpow [Monotone_exp fexp] (x : ℝ) (e : Int)
    (h : bpow beta (e - 1) ≤ |x|) : fexp e ≤ cexp beta fexp x :=
  Monotone_exp.monotone_exp (fexp := fexp) _ _ (mag_ge_bpow beta x e h)

/-- Coq `Generic_fmt.lt_cexp_pos`. -/
theorem lt_cexp_pos [Monotone_exp fexp] (x y : ℝ) (hy : 0 < y)
    (he : cexp beta fexp x < cexp beta fexp y) : x < y := by
  apply lt_mag beta x y hy
  by_contra hmag
  push_neg at hmag
  have := Monotone_exp.monotone_exp (fexp := fexp) _ _ hmag
  unfold cexp at he
  omega

/-- Coq `Generic_fmt.lt_cexp`. -/
theorem lt_cexp [Monotone_exp fexp] (x y : ℝ) (hy : y ≠ 0)
    (he : cexp beta fexp x < cexp beta fexp y) : |x| < |y| := by
  apply lt_cexp_pos beta fexp _ _ (abs_pos.mpr hy)
  rwa [cexp_abs, cexp_abs]

/-- Coq `Generic_fmt.mag_round_ge`. -/
theorem mag_round_ge [Valid_exp fexp] (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hr : round beta fexp rnd x ≠ 0) :
    mag beta x ≤ mag beta (round beta fexp rnd x) := by
  rcases round_ZR_or_AW beta fexp rnd x with h | h <;> rw [h] at hr ⊢
  · rw [mag_round_ZR beta fexp x hr]
  · have hx : x ≠ 0 := by
      intro h0
      rw [h0, round_0] at hr
      exact hr rfl
    apply mag_le_abs beta x _ hx
    rw [← round_AW_abs beta fexp x, round_AW_UP beta fexp |x| (abs_nonneg x)]
    exact (round_UP_pt beta fexp |x|).2.1

/-- Coq `Generic_fmt.cexp_round_ge`. -/
theorem cexp_round_ge [Valid_exp fexp] [Monotone_exp fexp] (rnd : ℝ → Int)
    [Valid_rnd rnd] (x : ℝ) (hr : round beta fexp rnd x ≠ 0) :
    cexp beta fexp x ≤ cexp beta fexp (round beta fexp rnd x) :=
  Monotone_exp.monotone_exp (fexp := fexp) _ _ (mag_round_ge beta fexp rnd x hr)


/-! ## Round to nearest — Coq `Generic_fmt` section `Znearest`

    The `Rnd_N0` (`Znearest0`, ties-to-zero) half stays dropped, see header. -/

/-- Coq `Generic_fmt.Znearest`: round to nearest, breaking ties with
    `choice` applied to `Zfloor x`. -/
def Znearest (choice : Int → Bool) (x : ℝ) : Int :=
  match Rcompare (x - ((Zfloor x : Int) : ℝ)) (1/2) with
  | .lt => Zfloor x
  | .eq => if choice (Zfloor x) then Zceil x else Zfloor x
  | .gt => Zceil x

/-- Unfolding helper (Coq unfolds `Znearest` inline): below the midpoint. -/
theorem Znearest_eq_DN (choice : Int → Bool) {x : ℝ}
    (h : x - ((Zfloor x : Int) : ℝ) < 1/2) : Znearest choice x = Zfloor x := by
  unfold Znearest
  rw [Rcompare_Lt h]

/-- Unfolding helper (Coq unfolds `Znearest` inline): at the midpoint. -/
theorem Znearest_eq_mid (choice : Int → Bool) {x : ℝ}
    (h : x - ((Zfloor x : Int) : ℝ) = 1/2) :
    Znearest choice x = if choice (Zfloor x) then Zceil x else Zfloor x := by
  unfold Znearest
  rw [Rcompare_Eq h]

/-- Unfolding helper (Coq unfolds `Znearest` inline): above the midpoint. -/
theorem Znearest_eq_UP (choice : Int → Bool) {x : ℝ}
    (h : 1/2 < x - ((Zfloor x : Int) : ℝ)) : Znearest choice x = Zceil x := by
  unfold Znearest
  rw [Rcompare_Gt h]

/-- Helper (Coq inlines it): `Znearest` only looks at `choice` pointwise. -/
theorem Znearest_ext (c1 c2 : Int → Bool) (h : ∀ t, c1 t = c2 t) (x : ℝ) :
    Znearest c1 x = Znearest c2 x := by
  unfold Znearest
  cases Rcompare (x - ((Zfloor x : Int) : ℝ)) (1/2) with
  | lt => rfl
  | eq => rw [h]
  | gt => rfl

/-- Coq `Generic_fmt.Znearest_DN_or_UP`. -/
theorem Znearest_DN_or_UP (choice : Int → Bool) (x : ℝ) :
    Znearest choice x = Zfloor x ∨ Znearest choice x = Zceil x := by
  unfold Znearest
  cases Rcompare (x - ((Zfloor x : Int) : ℝ)) (1/2) with
  | lt => exact Or.inl rfl
  | eq =>
    by_cases hc : choice (Zfloor x) = true
    · rw [if_pos hc]; exact Or.inr rfl
    · rw [if_neg hc]; exact Or.inl rfl
  | gt => exact Or.inr rfl

/-- Coq `Generic_fmt.Znearest_ge_floor`. -/
theorem Znearest_ge_floor (choice : Int → Bool) (x : ℝ) :
    Zfloor x ≤ Znearest choice x := by
  rcases Znearest_DN_or_UP choice x with h | h <;> rw [h]
  exact Int.floor_le_ceil x

/-- Coq `Generic_fmt.Znearest_le_ceil`. -/
theorem Znearest_le_ceil (choice : Int → Bool) (x : ℝ) :
    Znearest choice x ≤ Zceil x := by
  rcases Znearest_DN_or_UP choice x with h | h <;> rw [h]
  exact Int.floor_le_ceil x

/-- Coq `Generic_fmt.valid_rnd_N`. -/
instance valid_rnd_N (choice : Int → Bool) : Valid_rnd (Znearest choice) where
  Zrnd_le x y hxy := by
    rcases le_or_gt ((Zceil x : Int) : ℝ) y with H | H
    · exact le_trans (Znearest_le_ceil choice x)
        (le_trans (Zfloor_lub H) (Znearest_ge_floor choice y))
    · have Hf : Zfloor y = Zfloor x := by
        apply Zfloor_imp
        constructor
        · have h1 : ((Zfloor x : Int) : ℝ) ≤ ((Zfloor y : Int) : ℝ) := by
            exact_mod_cast Zfloor_le hxy
          exact h1.trans (Zfloor_lb y)
        · have h2 : Zceil x ≤ Zfloor x + 1 :=
            Zceil_glb (by push_cast; exact le_of_lt (Zfloor_ub x))
          have h3 : ((Zceil x : Int) : ℝ) ≤ ((Zfloor x + 1 : Int) : ℝ) := by
            exact_mod_cast h2
          linarith
      rcases lt_trichotomy (x - ((Zfloor x : Int) : ℝ)) (1/2) with hx2 | hx2 | hx2
      · rw [Znearest_eq_DN choice hx2, ← Hf]
        exact Znearest_ge_floor choice y
      · rcases lt_trichotomy (y - ((Zfloor y : Int) : ℝ)) (1/2) with hy2 | hy2 | hy2
        · exfalso
          rw [Hf] at hy2
          linarith
        · have hxy' : x = y := by
            rw [Hf] at hy2
            linarith
          rw [hxy']
        · rw [Znearest_eq_mid choice hx2, Znearest_eq_UP choice hy2]
          have hcc : Zceil x ≤ Zceil y := Zceil_le hxy
          by_cases hch : choice (Zfloor x) = true
          · rw [if_pos hch]; exact hcc
          · rw [if_neg hch]
            exact le_trans (Int.floor_le_ceil x) hcc
      · have hy2 : 1/2 < y - ((Zfloor y : Int) : ℝ) := by
          rw [Hf]; linarith
        rw [Znearest_eq_UP choice hx2, Znearest_eq_UP choice hy2]
        exact Zceil_le hxy
  Zrnd_IZR n := by
    unfold Znearest
    rw [Zfloor_IZR, sub_self, Rcompare_Lt (by norm_num : (0:ℝ) < 1/2)]

/-- Coq `Generic_fmt.Znearest_N_strict`. -/
theorem Znearest_N_strict (choice : Int → Bool) (x : ℝ)
    (h : x - ((Zfloor x : Int) : ℝ) ≠ 1/2) :
    |x - ((Znearest choice x : Int) : ℝ)| < 1/2 := by
  have hfl := Zfloor_lb x
  rcases lt_trichotomy (x - ((Zfloor x : Int) : ℝ)) (1/2) with hc | hc | hc
  · rw [Znearest_eq_DN choice hc, abs_of_nonneg (by linarith)]
    exact hc
  · exact absurd hc h
  · have hint : ((Zfloor x : Int) : ℝ) ≠ x := by
      intro he
      have hz0 : x - ((Zfloor x : Int) : ℝ) = 0 := sub_eq_zero.mpr he.symm
      rw [hz0] at hc
      norm_num at hc
    have hceq : Zceil x = Zfloor x + 1 := Zceil_floor_neq hint
    rw [Znearest_eq_UP choice hc, hceq]
    push_cast
    rw [abs_of_nonpos (by linarith [Zfloor_ub x])]
    linarith [Zfloor_ub x]

/-- Coq `Generic_fmt.Znearest_half`. -/
theorem Znearest_half (choice : Int → Bool) (x : ℝ) :
    |x - ((Znearest choice x : Int) : ℝ)| ≤ 1/2 := by
  by_cases h : x - ((Zfloor x : Int) : ℝ) = 1/2
  · have hint : ((Zfloor x : Int) : ℝ) ≠ x := by
      intro he
      have hz0 : x - ((Zfloor x : Int) : ℝ) = 0 := sub_eq_zero.mpr he.symm
      have h0 : (0:ℝ) = 1/2 := hz0.symm.trans h
      norm_num at h0
    have hceq : Zceil x = Zfloor x + 1 := Zceil_floor_neq hint
    rcases Znearest_DN_or_UP choice x with hz | hz <;> rw [hz]
    · rw [abs_of_nonneg (by linarith [Zfloor_lb x])]
      linarith
    · rw [hceq]
      push_cast
      rw [abs_of_nonpos (by linarith [Zfloor_ub x])]
      linarith
  · exact (Znearest_N_strict choice x h).le

/-- Coq `Generic_fmt.Znearest_imp`. -/
theorem Znearest_imp (choice : Int → Bool) (x : ℝ) (n : Int)
    (h : |x - (n : ℝ)| < 1/2) : Znearest choice x = n := by
  have h1 : |((Znearest choice x : Int) : ℝ) - (n : ℝ)| < 1 := by
    calc |((Znearest choice x : Int) : ℝ) - (n : ℝ)|
        ≤ |((Znearest choice x : Int) : ℝ) - x| + |x - (n : ℝ)| := abs_sub_le _ x _
    _ < 1/2 + 1/2 := by
        apply add_lt_add_of_le_of_lt _ h
        rw [abs_sub_comm]
        exact Znearest_half choice x
    _ = 1 := by norm_num
  have h2 : |Znearest choice x - n| < 1 := by exact_mod_cast h1
  rcases abs_lt.mp h2 with ⟨hu, hv⟩
  omega

/-- Helper (Coq inlines it in `round_N_pt`): the nearest integer lies within
    both one-sided gaps around `t`. -/
theorem Znearest_bounds (choice : Int → Bool) (t : ℝ) :
    |((Znearest choice t : Int) : ℝ) - t| ≤ t - ((Zfloor t : Int) : ℝ) ∧
      |((Znearest choice t : Int) : ℝ) - t| ≤ ((Zceil t : Int) : ℝ) - t := by
  have hfl := Zfloor_lb t
  have hcl := Zceil_ub t
  by_cases hint : ((Zfloor t : Int) : ℝ) = t
  · have hceq : Zceil t = Zfloor t := by
      have h := Zceil_IZR (Zfloor t)
      rw [hint] at h
      exact h
    have hz : Znearest choice t = Zfloor t := by
      apply Znearest_eq_DN
      rw [hint]
      norm_num
    rw [hz, hceq, hint]
    simp
  · have hceq : Zceil t = Zfloor t + 1 := Zceil_floor_neq hint
    have hlt : ((Zfloor t : Int) : ℝ) < t := lt_of_le_of_ne hfl hint
    rcases lt_trichotomy (t - ((Zfloor t : Int) : ℝ)) (1/2) with hc | hc | hc
    · rw [Znearest_eq_DN choice hc, abs_of_nonpos (by linarith)]
      constructor
      · linarith
      · rw [hceq]; push_cast; linarith
    · rw [Znearest_eq_mid choice hc]
      by_cases hch : choice (Zfloor t) = true
      · rw [if_pos hch, abs_of_nonneg (by linarith)]
        constructor
        · rw [hceq]; push_cast; linarith
        · linarith
      · rw [if_neg hch, abs_of_nonpos (by linarith)]
        constructor
        · linarith
        · rw [hceq]; push_cast; linarith
    · rw [Znearest_eq_UP choice hc, abs_of_nonneg (by linarith)]
      constructor
      · rw [hceq]; push_cast; linarith
      · linarith

/-- Coq `Generic_fmt.round_N_pt`. -/
theorem round_N_pt [Valid_exp fexp] (choice : Int → Bool) (x : ℝ) :
    Rnd_N_pt (generic_format beta fexp) x
      (round beta fexp (Znearest choice) x) := by
  set mx := scaled_mantissa beta fexp x with hmx
  set bx := bpow beta (cexp beta fexp x) with hbx
  have hbx0 : (0:ℝ) ≤ bx := bpow_ge_0 beta _
  have hxmb : x = mx * bx := (scaled_mantissa_mult_bpow beta fexp x).symm
  have hb := Znearest_bounds choice mx
  have hr : round beta fexp (Znearest choice) x
      = ((Znearest choice mx : Int) : ℝ) * bx := rfl
  have hdr : round beta fexp Zfloor x = ((Zfloor mx : Int) : ℝ) * bx := rfl
  have hur : round beta fexp Zceil x = ((Zceil mx : Int) : ℝ) * bx := rfl
  have habs : |round beta fexp (Znearest choice) x - x| =
      |((Znearest choice mx : Int) : ℝ) - mx| * bx := by
    rw [hr]
    conv_lhs => rw [hxmb]
    rw [← sub_mul, abs_mul, abs_of_nonneg hbx0]
  apply Rnd_N_pt_DN_UP (generic_format beta fexp) x
    (round beta fexp Zfloor x) (round beta fexp Zceil x) _
    (generic_format_round beta fexp (Znearest choice) x)
    (round_DN_pt beta fexp x) (round_UP_pt beta fexp x)
  · rw [habs, hdr]
    have hsplit : x - ((Zfloor mx : Int) : ℝ) * bx
        = (mx - ((Zfloor mx : Int) : ℝ)) * bx := by
      conv_lhs => rw [hxmb]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hb.1 hbx0
  · rw [habs, hur]
    have hsplit : ((Zceil mx : Int) : ℝ) * bx - x
        = (((Zceil mx : Int) : ℝ) - mx) * bx := by
      conv_lhs => rw [hxmb]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hb.2 hbx0

/-- Coq `Generic_fmt.round_N_middle`. -/
theorem round_N_middle (choice : Int → Bool) (x : ℝ)
    (h : x - round beta fexp Zfloor x = round beta fexp Zceil x - x) :
    round beta fexp (Znearest choice) x =
      if choice (Zfloor (scaled_mantissa beta fexp x)) then
        round beta fexp Zceil x
      else round beta fexp Zfloor x := by
  set mx := scaled_mantissa beta fexp x with hmx
  set bx := bpow beta (cexp beta fexp x) with hbx
  have hxmb : x = mx * bx := (scaled_mantissa_mult_bpow beta fexp x).symm
  have hr : round beta fexp (Znearest choice) x
      = ((Znearest choice mx : Int) : ℝ) * bx := rfl
  have hdr : round beta fexp Zfloor x = ((Zfloor mx : Int) : ℝ) * bx := rfl
  have hur : round beta fexp Zceil x = ((Zceil mx : Int) : ℝ) * bx := rfl
  by_cases hint : ((Zfloor mx : Int) : ℝ) = mx
  · have hceq : Zceil mx = Zfloor mx := by
      have h2 := Zceil_IZR (Zfloor mx)
      rw [hint] at h2
      exact h2
    have hz : Znearest choice mx = Zfloor mx := by
      apply Znearest_eq_DN
      rw [hint]
      norm_num
    rw [hr, hur, hdr, hz, hceq]
    by_cases hch : choice (Zfloor mx) = true
    · rw [if_pos hch]
    · rw [if_neg hch]
  · have hbxpos : (0:ℝ) < bx := bpow_gt_0 beta _
    have hmid : mx - ((Zfloor mx : Int) : ℝ) = ((Zceil mx : Int) : ℝ) - mx := by
      have h' := h
      rw [hdr, hur] at h'
      have hd2 : x - ((Zfloor mx : Int) : ℝ) * bx
          = (mx - ((Zfloor mx : Int) : ℝ)) * bx := by
        conv_lhs => rw [hxmb]
        ring
      have hu2 : ((Zceil mx : Int) : ℝ) * bx - x
          = (((Zceil mx : Int) : ℝ) - mx) * bx := by
        conv_lhs => rw [hxmb]
        ring
      rw [hd2, hu2] at h'
      exact mul_right_cancel₀ (ne_of_gt hbxpos) h'
    have heq : mx - ((Zfloor mx : Int) : ℝ) = 1/2 := by
      rw [Zceil_floor_neq hint] at hmid
      push_cast at hmid
      linarith
    rw [hr, hur, hdr, Znearest_eq_mid choice heq]
    by_cases hch : choice (Zfloor mx) = true
    · rw [if_pos hch, if_pos hch]
    · rw [if_neg hch, if_neg hch]

/-- Coq `Generic_fmt.ZnearestA` (the `Znearest (Zle_bool 0)` notation):
    round to nearest, ties away from zero. -/
def ZnearestA : ℝ → Int := Znearest (fun m => decide (0 ≤ m))

/-- Coq `Generic_fmt.valid_rnd_NA`. -/
instance valid_rnd_NA : Valid_rnd ZnearestA := valid_rnd_N _

/-- Coq `Generic_fmt.round_NA_pt`. -/
theorem round_NA_pt [Valid_exp fexp] (x : ℝ) :
    Rnd_NA_pt (generic_format beta fexp) x (round beta fexp ZnearestA x) := by
  have Rxf := round_N_pt beta fexp (fun m => decide (0 ≤ m)) x
  show Rnd_NA_pt (generic_format beta fexp) x
    (round beta fexp (Znearest (fun m => decide (0 ≤ m))) x)
  by_cases Hm : x - round beta fexp Zfloor x = round beta fexp Zceil x - x
  · apply Rnd_NA_pt_N _ (generic_format_0 beta fexp) x _ Rxf
    rcases le_or_gt 0 x with Hx | Hx
    · rw [abs_of_nonneg Hx, abs_of_nonneg
        (Rnd_N_pt_ge_0 _ (generic_format_0 beta fexp) x _ Hx Rxf)]
      rw [round_N_middle beta fexp _ x Hm]
      have hc : (0:Int) ≤ Zfloor (scaled_mantissa beta fexp x) := by
        apply Zfloor_lub
        unfold scaled_mantissa
        push_cast
        exact mul_nonneg Hx (bpow_ge_0 beta _)
      rw [if_pos (by simpa using hc)]
      exact (round_UP_pt beta fexp x).2.1
    · rw [abs_of_neg Hx, abs_of_nonpos
        (Rnd_N_pt_le_0 _ (generic_format_0 beta fexp) x _ Hx.le Rxf)]
      apply neg_le_neg
      rw [round_N_middle beta fexp _ x Hm]
      have hsm : scaled_mantissa beta fexp x < 0 := by
        unfold scaled_mantissa
        have hb := bpow_gt_0 beta (-(cexp beta fexp x))
        nlinarith
      have hc : Zfloor (scaled_mantissa beta fexp x) < 0 := by
        have h1 : ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) < 0 :=
          lt_of_le_of_lt (Zfloor_lb _) hsm
        exact_mod_cast h1
      rw [if_neg (by simpa using not_le.mpr hc)]
      exact (round_DN_pt beta fexp x).2.1
  · refine ⟨Rxf, fun g Rxg => ?_⟩
    rw [Rnd_N_pt_unique _ x (round beta fexp Zfloor x) (round beta fexp Zceil x)
      g _ (round_DN_pt beta fexp x) (round_UP_pt beta fexp x) Hm Rxg Rxf]

/-- Coq `Generic_fmt.Znearest0` (the `Znearest (fun x => Zlt_bool x 0)`
    notation): round to nearest, ties toward zero. -/
def Znearest0 : ℝ → Int := Znearest (fun m => decide (m < 0))

/-- Coq `Generic_fmt.valid_rnd_N0`. -/
instance valid_rnd_N0 : Valid_rnd Znearest0 := valid_rnd_N _

/-- Coq `Generic_fmt.round_N0_pt`. -/
theorem round_N0_pt [Valid_exp fexp] (x : ℝ) :
    Rnd_N0_pt (generic_format beta fexp) x (round beta fexp Znearest0 x) := by
  have Rxf := round_N_pt beta fexp (fun m => decide (m < 0)) x
  show Rnd_N0_pt (generic_format beta fexp) x
    (round beta fexp (Znearest (fun m => decide (m < 0))) x)
  by_cases Hm : x - round beta fexp Zfloor x = round beta fexp Zceil x - x
  · apply Rnd_N0_pt_N _ (generic_format_0 beta fexp) x _ Rxf
    rcases le_or_gt 0 x with Hx | Hx
    · rw [abs_of_nonneg Hx, abs_of_nonneg
        (Rnd_N_pt_ge_0 _ (generic_format_0 beta fexp) x _ Hx Rxf)]
      rw [round_N_middle beta fexp _ x Hm]
      have hc : (0:Int) ≤ Zfloor (scaled_mantissa beta fexp x) := by
        apply Zfloor_lub
        unfold scaled_mantissa
        push_cast
        exact mul_nonneg Hx (bpow_ge_0 beta _)
      rw [if_neg (by simpa using not_lt.mpr hc)]
      exact (round_DN_pt beta fexp x).2.1
    · rw [abs_of_neg Hx, abs_of_nonpos
        (Rnd_N_pt_le_0 _ (generic_format_0 beta fexp) x _ Hx.le Rxf)]
      apply neg_le_neg
      rw [round_N_middle beta fexp _ x Hm]
      have hsm : scaled_mantissa beta fexp x < 0 := by
        unfold scaled_mantissa
        have hb := bpow_gt_0 beta (-(cexp beta fexp x))
        nlinarith
      have hc : Zfloor (scaled_mantissa beta fexp x) < 0 := by
        have h1 : ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) < 0 :=
          lt_of_le_of_lt (Zfloor_lb _) hsm
        exact_mod_cast h1
      rw [if_pos (by simpa using hc)]
      exact (round_UP_pt beta fexp x).2.1
  · refine ⟨Rxf, fun g Rxg => ?_⟩
    rw [Rnd_N_pt_unique _ x (round beta fexp Zfloor x) (round beta fexp Zceil x)
      g _ (round_DN_pt beta fexp x) (round_UP_pt beta fexp x) Hm Rxg Rxf]

/-- Coq `Generic_fmt.Znearest_opp`. -/
theorem Znearest_opp (choice : Int → Bool) (x : ℝ) :
    Znearest choice (-x) = -(Znearest (fun t => !(choice (-(t+1)))) x) := by
  by_cases hint : ((Zfloor x : Int) : ℝ) = x
  · rw [hint.symm]
    rw [show -((Zfloor x : Int) : ℝ) = (((-(Zfloor x)) : Int) : ℝ) by push_cast; ring]
    rw [Zrnd_IZR (rnd := Znearest choice),
        Zrnd_IZR (rnd := Znearest (fun t => !(choice (-(t+1)))))]
  · have hfneg : Zfloor (-x) = -(Zceil x) := by
      unfold Zfloor Zceil
      exact Int.floor_neg
    have hcneg : Zceil (-x) = -(Zfloor x) := by
      unfold Zfloor Zceil
      exact Int.ceil_neg
    have hkey : -x - ((Zfloor (-x) : Int) : ℝ) = ((Zceil x : Int) : ℝ) - x := by
      rw [hfneg]
      push_cast
      ring
    have hceq : Zceil x = Zfloor x + 1 := Zceil_floor_neq hint
    rcases lt_trichotomy (x - ((Zfloor x : Int) : ℝ)) (1/2) with hc | hc | hc
    · have hc2 : 1/2 < -x - ((Zfloor (-x) : Int) : ℝ) := by
        rw [hkey, hceq]
        push_cast
        linarith
      rw [Znearest_eq_UP choice hc2, Znearest_eq_DN _ hc, hcneg]
    · have hc2 : -x - ((Zfloor (-x) : Int) : ℝ) = 1/2 := by
        rw [hkey, hceq]
        push_cast
        linarith
      rw [Znearest_eq_mid choice hc2, Znearest_eq_mid _ hc, hfneg, hcneg, hceq]
      show (if choice (-(Zfloor x + 1)) = true then -(Zfloor x) else -(Zfloor x + 1)) =
        -(if (!(choice (-(Zfloor x + 1)))) = true then Zfloor x + 1 else Zfloor x)
      rcases Bool.eq_false_or_eq_true (choice (-(Zfloor x + 1))) with hch | hch <;>
        rw [hch] <;> simp
    · have hc2 : -x - ((Zfloor (-x) : Int) : ℝ) < 1/2 := by
        rw [hkey, hceq]
        push_cast
        linarith
      rw [Znearest_eq_DN choice hc2, Znearest_eq_UP _ hc, hfneg]

/-- Coq `Generic_fmt.round_N_opp`. -/
theorem round_N_opp (choice : Int → Bool) (x : ℝ) :
    round beta fexp (Znearest choice) (-x) =
      -(round beta fexp (Znearest (fun t => !(choice (-(t+1))))) x) := by
  unfold round
  rw [cexp_opp, scaled_mantissa_opp, Znearest_opp, ← F2R_Zopp]

/-- Coq `Generic_fmt.round_NA_opp` (from section `rndNA_opp`). -/
theorem round_NA_opp (x : ℝ) :
    round beta fexp ZnearestA (-x) = -(round beta fexp ZnearestA x) := by
  show round beta fexp (Znearest (fun m => decide (0 ≤ m))) (-x) = _
  rw [round_N_opp beta fexp (fun m => decide (0 ≤ m)) x]
  congr 1
  apply round_ext
  intro y
  apply Znearest_ext
  intro t
  change (!(decide (0 ≤ -(t+1)))) = decide (0 ≤ t)
  rcases le_or_gt 0 t with h | h
  · rw [decide_eq_true h, decide_eq_false (show ¬(0 ≤ -(t+1)) by omega)]
    rfl
  · rw [decide_eq_false (show ¬(0 ≤ t) by omega),
        decide_eq_true (show (0:Int) ≤ -(t+1) by omega)]
    rfl

/-- Coq `Generic_fmt.round_N0_opp`. -/
theorem round_N0_opp (x : ℝ) :
    round beta fexp Znearest0 (-x) = -(round beta fexp Znearest0 x) := by
  show round beta fexp (Znearest (fun m => decide (m < 0))) (-x) = _
  rw [round_N_opp beta fexp (fun m => decide (m < 0)) x]
  congr 1
  apply round_ext
  intro y
  apply Znearest_ext
  intro t
  rcases lt_or_ge t 0 with h | h
  · rw [decide_eq_true h, decide_eq_false (show ¬(-(t+1) < 0) by omega)]
    rfl
  · rw [decide_eq_false (show ¬(t < 0) by omega),
        decide_eq_true (show -(t+1) < 0 by omega)]
    rfl

/-- Coq `Generic_fmt.round_N_small_pos`. -/
theorem round_N_small_pos (choice : Int → Bool) (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ x ∧ x < bpow beta ex) (hex : ex < fexp ex) :
    round beta fexp (Znearest choice) x = 0 := by
  rw [round_eq_fexp beta fexp _ x ex hx]
  have h0 : 0 < x := lt_of_lt_of_le (bpow_gt_0 beta _) hx.1
  have hr2 : (2:ℝ) ≤ (beta.val : ℝ) := by exact_mod_cast beta.prop
  have hhalf : bpow beta (-1) ≤ 1/2 := by
    rw [bpow_opp, bpow_1, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hr2
  have hlt : x * bpow beta (-(fexp ex)) < 1/2 := by
    have h1 : x * bpow beta (-(fexp ex)) < bpow beta ex * bpow beta (-(fexp ex)) :=
      mul_lt_mul_of_pos_right hx.2 (bpow_gt_0 beta _)
    have h2 : bpow beta ex * bpow beta (-(fexp ex)) ≤ bpow beta (-1) := by
      rw [← bpow_plus]
      exact bpow_le beta (by omega)
    linarith
  have hz : Znearest choice (x * bpow beta (-(fexp ex))) = 0 := by
    apply Znearest_imp
    push_cast
    rw [sub_zero, abs_of_nonneg (le_of_lt (mul_pos h0 (bpow_gt_0 beta _)))]
    exact hlt
  rw [hz]
  norm_num

/-- Coq `Generic_fmt.round_N_small`. -/
theorem round_N_small (choice : Int → Bool) (x : ℝ) (ex : Int)
    (hx : bpow beta (ex - 1) ≤ |x| ∧ |x| < bpow beta ex) (hex : ex < fexp ex) :
    round beta fexp (Znearest choice) x = 0 := by
  rcases le_or_gt 0 x with Px | Nx
  · rw [abs_of_nonneg Px] at hx
    exact round_N_small_pos beta fexp choice x ex hx hex
  · rw [abs_of_neg Nx] at hx
    have h := round_N_small_pos beta fexp (fun t => !(choice (-(t+1)))) (-x) ex hx hex
    rw [show x = -(-x) by ring, round_N_opp beta fexp choice (-x), h, neg_zero]

end Format

/-! ## Inclusion of a format into another — Coq `Generic_fmt` section
    `Inclusion` -/

section Inclusion

variable (beta : Radix) (fexp1 fexp2 : Int → Int)

/-- Coq `Generic_fmt.generic_inclusion_mag`. -/
theorem generic_inclusion_mag (x : ℝ)
    (he : x ≠ 0 → fexp2 (mag beta x) ≤ fexp1 (mag beta x))
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact generic_format_0 beta fexp2
  · rw [hf]
    apply generic_format_F2R
    intro _
    rw [← hf]
    exact he hx0

/-- Coq `Generic_fmt.generic_inclusion_lt_ge`. -/
theorem generic_inclusion_lt_ge (e1 e2 : Int)
    (he : ∀ e, e1 < e ∧ e ≤ e2 → fexp2 e ≤ fexp1 e) (x : ℝ)
    (hx : bpow beta e1 ≤ |x| ∧ |x| < bpow beta e2)
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  apply generic_inclusion_mag beta fexp1 fexp2 x _ hf
  intro hx0
  exact he _ ⟨mag_gt_bpow beta x e1 hx.1, mag_le_bpow beta x e2 hx0 hx.2⟩

/-- Coq `Generic_fmt.generic_inclusion`. -/
theorem generic_inclusion [Valid_exp fexp1] [Valid_exp fexp2] (e : Int)
    (he : fexp2 e ≤ fexp1 e) (x : ℝ)
    (hx : bpow beta (e - 1) ≤ |x| ∧ |x| ≤ bpow beta e)
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  rcases lt_or_eq_of_le hx.2 with hx2 | hx2
  · apply generic_inclusion_mag beta fexp1 fexp2 x _ hf
    intro _
    rwa [mag_unique beta x e ⟨hx.1, hx2⟩]
  · apply generic_format_abs_inv
    rw [hx2]
    apply generic_format_bpow'
    refine le_trans he ?_
    apply generic_format_bpow_inv beta fexp1 e
    rw [← hx2]
    exact generic_format_abs beta fexp1 x hf

/-- Coq `Generic_fmt.generic_inclusion_le_ge`. -/
theorem generic_inclusion_le_ge [Valid_exp fexp1] [Valid_exp fexp2]
    (e1 e2 : Int) (he12 : e1 < e2)
    (he : ∀ e, e1 < e ∧ e ≤ e2 → fexp2 e ≤ fexp1 e) (x : ℝ)
    (hx : bpow beta e1 ≤ |x| ∧ |x| ≤ bpow beta e2)
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  rcases lt_or_eq_of_le hx.2 with hx2 | hx2
  · exact generic_inclusion_lt_ge beta fexp1 fexp2 e1 e2 he x ⟨hx.1, hx2⟩ hf
  · apply generic_inclusion beta fexp1 fexp2 e2
      (he e2 ⟨he12, le_refl e2⟩) x _ hf
    rw [hx2]
    exact ⟨bpow_le beta (by omega), le_refl _⟩

/-- Coq `Generic_fmt.generic_inclusion_le`. -/
theorem generic_inclusion_le [Valid_exp fexp1] [Valid_exp fexp2] (e2 : Int)
    (he : ∀ e, e ≤ e2 → fexp2 e ≤ fexp1 e) (x : ℝ)
    (hx : |x| ≤ bpow beta e2)
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  rcases lt_or_eq_of_le hx with hx2 | hx2
  · apply generic_inclusion_mag beta fexp1 fexp2 x _ hf
    intro hx0
    exact he _ (mag_le_bpow beta x e2 hx0 hx2)
  · apply generic_inclusion beta fexp1 fexp2 e2 (he e2 (le_refl e2)) x _ hf
    rw [hx2]
    exact ⟨bpow_le beta (by omega), le_refl _⟩

/-- Coq `Generic_fmt.generic_inclusion_ge`. -/
theorem generic_inclusion_ge (e1 : Int)
    (he : ∀ e, e1 < e → fexp2 e ≤ fexp1 e) (x : ℝ)
    (hx : bpow beta e1 ≤ |x|)
    (hf : generic_format beta fexp1 x) : generic_format beta fexp2 x := by
  apply generic_inclusion_mag beta fexp1 fexp2 x _ hf
  intro _
  exact he _ (mag_gt_bpow beta x e1 hx)

/-- Coq `Generic_fmt.generic_round_generic`: rounding in a second format
    stays in the first format. -/
theorem generic_round_generic [Valid_exp fexp1] [Valid_exp fexp2]
    (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : generic_format beta fexp1 x) :
    generic_format beta fexp1 (round beta fexp2 rnd x) := by
  apply generic_format_abs_inv
  have hax : generic_format beta fexp1 |x| := generic_format_abs beta fexp1 x hx
  have H := round_abs_abs beta fexp2
    (fun t rt => generic_format beta fexp1 t → generic_format beta fexp1 rt)
    ?_ rnd x
  · exact H hax
  · intro rnd' hr' y hy Gy
    haveI := hr'
    rcases lt_or_eq_of_le hy with hy0 | hy0
    case inr => rw [← hy0, round_0]; exact generic_format_0 beta fexp1
    have Hey := mag_bounds_pos beta y hy0
    have He' : fexp1 (mag beta y) < mag beta y := by
      have h := mag_generic_gt beta fexp1 y (ne_of_gt hy0) Gy
      unfold cexp at h
      omega
    rcases le_or_gt (mag beta y) (fexp2 (mag beta y)) with He | He
    · rcases round_bounded_small_pos beta fexp2 rnd' y (mag beta y) He Hey
        with hr | hr <;> rw [hr]
      · exact generic_format_0 beta fexp1
      · exact generic_format_bpow' beta fexp1 _
          (le_of_lt (valid_exp_large fexp1 (mag beta y) (fexp2 (mag beta y)) He' He))
    · rcases le_or_gt (cexp beta fexp2 y) (cexp beta fexp1 y) with He'' | He''
      · have hGy2 : generic_format beta fexp2 y := by
          rw [Gy]
          apply generic_format_F2R
          intro _
          rw [← Gy]
          exact He''
        rw [round_generic beta fexp2 rnd' y hGy2]
        exact Gy
      · obtain ⟨Hr1, Hr2⟩ :=
          round_bounded_large_pos beta fexp2 rnd' y (mag beta y) He Hey
        rcases lt_or_eq_of_le Hr2 with Hr2' | Hr2'
        · show generic_format beta fexp1
            (F2R (⟨rnd' (scaled_mantissa beta fexp2 y), cexp beta fexp2 y⟩ :
              FlocqFloat beta))
          apply generic_format_F2R
          intro _
          have hmagr : mag beta (round beta fexp2 rnd' y) = mag beta y :=
            mag_unique_pos beta _ (mag beta y) ⟨Hr1, Hr2'⟩
          show cexp beta fexp1 (round beta fexp2 rnd' y) ≤ cexp beta fexp2 y
          unfold cexp at He'' ⊢
          rw [hmagr]
          omega
        · rw [Hr2']
          exact generic_format_bpow' beta fexp1 _ (le_of_lt He')

end Inclusion

end

end LCC.Flocq
