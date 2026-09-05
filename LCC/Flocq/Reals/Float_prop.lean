/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Float_prop.v` (Flocq 4.2.2): properties of `F2R`.

  Source of truth: /home/degen2/lcc/flocq/Core/Float_prop.v

  Coverage: all 36 declarations of Float_prop.v are ported.  The three
  `Zdigits`-flavoured ones (`Zdigits_mag`, `mag_F2R_Zdigits`,
  `mag_F2R_bounds_Zdigits`; Float_prop.v:464-495) are ported in
  LCC/Flocq/Reals/Bracket.lean (prelude), because they need `Zdigits` from
  LCC/Flocq/Reals/Digits.lean, which imports this file.
-/

import LCC.Flocq.Reals.Defs

namespace LCC.Flocq

noncomputable section

variable (beta : Radix)

/-- Coq `Float_prop.Rcompare_F2R`: comparing two floats with the same exponent
    compares the mantissas (`Zcompare` is the kernel's, LCC/Flocq/Binary.lean). -/
theorem Rcompare_F2R (e m1 m2 : Int) :
    Rcompare (F2R (⟨m1, e⟩ : FlocqFloat beta)) (F2R (⟨m2, e⟩ : FlocqFloat beta)) =
      Zcompare m1 m2 := by
  unfold F2R
  rw [Rcompare_mult_r (bpow_gt_0 beta e)]
  exact Rcompare_IZR m1 m2

/-- Coq `Float_prop.le_F2R`. -/
theorem le_F2R (e m1 m2 : Int)
    (h : F2R (⟨m1, e⟩ : FlocqFloat beta) ≤ F2R (⟨m2, e⟩ : FlocqFloat beta)) :
    m1 ≤ m2 := by
  have := le_of_mul_le_mul_right h (bpow_gt_0 beta e)
  exact_mod_cast this

/-- Coq `Float_prop.F2R_le`. -/
theorem F2R_le (m1 m2 e : Int) (h : m1 ≤ m2) :
    F2R (⟨m1, e⟩ : FlocqFloat beta) ≤ F2R (⟨m2, e⟩ : FlocqFloat beta) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (bpow_ge_0 beta e)

/-- Coq `Float_prop.lt_F2R`. -/
theorem lt_F2R (e m1 m2 : Int)
    (h : F2R (⟨m1, e⟩ : FlocqFloat beta) < F2R (⟨m2, e⟩ : FlocqFloat beta)) :
    m1 < m2 := by
  have := lt_of_mul_lt_mul_right h (bpow_ge_0 beta e)
  exact_mod_cast this

/-- Coq `Float_prop.F2R_lt`. -/
theorem F2R_lt (e m1 m2 : Int) (h : m1 < m2) :
    F2R (⟨m1, e⟩ : FlocqFloat beta) < F2R (⟨m2, e⟩ : FlocqFloat beta) :=
  mul_lt_mul_of_pos_right (by exact_mod_cast h) (bpow_gt_0 beta e)

/-- Coq `Float_prop.F2R_eq`. -/
theorem F2R_eq (e m1 m2 : Int) (h : m1 = m2) :
    F2R (⟨m1, e⟩ : FlocqFloat beta) = F2R (⟨m2, e⟩ : FlocqFloat beta) := by
  rw [h]

/-- Coq `Float_prop.eq_F2R`. -/
theorem eq_F2R (e m1 m2 : Int)
    (h : F2R (⟨m1, e⟩ : FlocqFloat beta) = F2R (⟨m2, e⟩ : FlocqFloat beta)) :
    m1 = m2 :=
  le_antisymm (le_F2R beta e m1 m2 h.le) (le_F2R beta e m2 m1 h.ge)

/-- Coq `Float_prop.F2R_Zabs`: `F2R ⟨|m|, e⟩ = |F2R ⟨m, e⟩|`. -/
theorem F2R_Zabs (m e : Int) :
    F2R (⟨|m|, e⟩ : FlocqFloat beta) = |F2R (⟨m, e⟩ : FlocqFloat beta)| := by
  unfold F2R
  rw [abs_mul, abs_of_pos (bpow_gt_0 beta e)]
  push_cast
  ring

/-- Coq `Float_prop.F2R_Zopp`. -/
theorem F2R_Zopp (m e : Int) :
    F2R (⟨-m, e⟩ : FlocqFloat beta) = -F2R (⟨m, e⟩ : FlocqFloat beta) := by
  unfold F2R
  push_cast
  ring

/-- Coq `Float_prop.F2R_cond_Zopp`. -/
theorem F2R_cond_Zopp (b : Bool) (m e : Int) :
    F2R (⟨cond_Zopp b m, e⟩ : FlocqFloat beta) =
      cond_Ropp b (F2R (⟨m, e⟩ : FlocqFloat beta)) := by
  cases b <;> simp [cond_Zopp, cond_Ropp, F2R] <;> push_cast <;> ring

/-- Coq `Float_prop.F2R_0`. -/
theorem F2R_0 (e : Int) : F2R (⟨0, e⟩ : FlocqFloat beta) = 0 := by
  simp [F2R]

/-- Coq `Float_prop.eq_0_F2R`. -/
theorem eq_0_F2R (m e : Int) (h : F2R (⟨m, e⟩ : FlocqFloat beta) = 0) :
    m = 0 :=
  eq_F2R beta e m 0 (by rw [h, F2R_0])

/-- Coq `Float_prop.ge_0_F2R`. -/
theorem ge_0_F2R (m e : Int) (h : 0 ≤ F2R (⟨m, e⟩ : FlocqFloat beta)) :
    0 ≤ m :=
  le_F2R beta e 0 m (by rw [F2R_0]; exact h)

/-- Coq `Float_prop.le_0_F2R`. -/
theorem le_0_F2R (m e : Int) (h : F2R (⟨m, e⟩ : FlocqFloat beta) ≤ 0) :
    m ≤ 0 :=
  le_F2R beta e m 0 (by rw [F2R_0]; exact h)

/-- Coq `Float_prop.gt_0_F2R`. -/
theorem gt_0_F2R (m e : Int) (h : 0 < F2R (⟨m, e⟩ : FlocqFloat beta)) :
    0 < m :=
  lt_F2R beta e 0 m (by rw [F2R_0]; exact h)

/-- Coq `Float_prop.lt_0_F2R`. -/
theorem lt_0_F2R (m e : Int) (h : F2R (⟨m, e⟩ : FlocqFloat beta) < 0) :
    m < 0 :=
  lt_F2R beta e m 0 (by rw [F2R_0]; exact h)

/-- Coq `Float_prop.F2R_ge_0`. -/
theorem F2R_ge_0 (f : FlocqFloat beta) (h : 0 ≤ f.Fnum) : 0 ≤ F2R f := by
  have := F2R_le beta 0 f.Fnum f.Fexp h
  rwa [F2R_0] at this

/-- Coq `Float_prop.F2R_le_0`. -/
theorem F2R_le_0 (f : FlocqFloat beta) (h : f.Fnum ≤ 0) : F2R f ≤ 0 := by
  have := F2R_le beta f.Fnum 0 f.Fexp h
  rwa [F2R_0] at this

/-- Coq `Float_prop.F2R_gt_0`. -/
theorem F2R_gt_0 (f : FlocqFloat beta) (h : 0 < f.Fnum) : 0 < F2R f := by
  have := F2R_lt beta f.Fexp 0 f.Fnum h
  rwa [F2R_0] at this

/-- Coq `Float_prop.F2R_lt_0`. -/
theorem F2R_lt_0 (f : FlocqFloat beta) (h : f.Fnum < 0) : F2R f < 0 := by
  have := F2R_lt beta f.Fexp f.Fnum 0 h
  rwa [F2R_0] at this

/-- Coq `Float_prop.F2R_neq_0`. -/
theorem F2R_neq_0 (f : FlocqFloat beta) (h : f.Fnum ≠ 0) : F2R f ≠ 0 :=
  fun hc => h (eq_0_F2R beta f.Fnum f.Fexp hc)

/-- Coq `Float_prop.Fnum_ge_0`. -/
theorem Fnum_ge_0 (f : FlocqFloat beta) (h : 0 ≤ F2R f) : 0 ≤ f.Fnum := by
  by_contra hc
  exact absurd h (not_le.mpr (F2R_lt_0 beta f (by omega)))

/-- Coq `Float_prop.Fnum_le_0`. -/
theorem Fnum_le_0 (f : FlocqFloat beta) (h : F2R f ≤ 0) : f.Fnum ≤ 0 := by
  by_contra hc
  exact absurd h (not_le.mpr (F2R_gt_0 beta f (by omega)))

/-! ### Floats and `bpow` -/

/-- Coq `Float_prop.F2R_bpow`. -/
theorem F2R_bpow (e : Int) : F2R (⟨1, e⟩ : FlocqFloat beta) = bpow beta e := by
  simp [F2R]

/-- Coq `Float_prop.bpow_le_F2R`. -/
theorem bpow_le_F2R (m e : Int) (hm : 0 < m) :
    bpow beta e ≤ F2R (⟨m, e⟩ : FlocqFloat beta) := by
  rw [← F2R_bpow beta e]
  exact F2R_le beta 1 m e (by omega)

/-- Coq `Float_prop.F2R_p1_le_bpow`: below a power of the radix, the successor
    float stays below it. -/
theorem F2R_p1_le_bpow (m e1 e2 : Int) (hm : 0 < m)
    (h : F2R (⟨m, e1⟩ : FlocqFloat beta) < bpow beta e2) :
    F2R (⟨m + 1, e1⟩ : FlocqFloat beta) ≤ bpow beta e2 := by
  have he : e1 ≤ e2 := by
    apply le_bpow beta
    calc bpow beta e1 ≤ F2R (⟨m, e1⟩ : FlocqFloat beta) := bpow_le_F2R beta m e1 hm
    _ ≤ bpow beta e2 := h.le
  have hsplit : bpow beta e2 =
      ((Zpower beta.val (e2 - e1) : Int) : ℝ) * bpow beta e1 := by
    rw [IZR_Zpower beta (by omega : (0:Int) ≤ e2 - e1), ← bpow_plus]
    congr 1
    ring
  have hZ : m < Zpower beta.val (e2 - e1) := by
    rw [hsplit] at h
    have := lt_of_mul_lt_mul_right h (bpow_ge_0 beta e1)
    exact_mod_cast this
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) (bpow_ge_0 beta e1)

/-- Coq `Float_prop.bpow_le_F2R_m1`: above a power of the radix, the
    predecessor float stays at or above it. -/
theorem bpow_le_F2R_m1 (m e1 e2 : Int) (hm : 1 < m)
    (h : bpow beta e2 < F2R (⟨m, e1⟩ : FlocqFloat beta)) :
    bpow beta e2 ≤ F2R (⟨m - 1, e1⟩ : FlocqFloat beta) := by
  rcases le_or_gt e1 e2 with he | he
  · have hsplit : bpow beta e2 =
        ((Zpower beta.val (e2 - e1) : Int) : ℝ) * bpow beta e1 := by
      rw [IZR_Zpower beta (by omega : (0:Int) ≤ e2 - e1), ← bpow_plus]
      congr 1
      ring
    have hZ : Zpower beta.val (e2 - e1) < m := by
      rw [hsplit] at h
      have := lt_of_mul_lt_mul_right h (bpow_ge_0 beta e1)
      exact_mod_cast this
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Zpower beta.val (e2 - e1) ≤ m - 1)) (bpow_ge_0 beta e1)
  · calc bpow beta e2 ≤ bpow beta e1 := bpow_le beta he.le
    _ = F2R (⟨1, e1⟩ : FlocqFloat beta) := (F2R_bpow beta e1).symm
    _ ≤ _ := F2R_le beta 1 (m - 1) e1 (by omega)

/-- Coq `Float_prop.F2R_lt_bpow`. -/
theorem F2R_lt_bpow (f : FlocqFloat beta) (e' : Int)
    (h : |f.Fnum| < Zpower beta.val (e' - f.Fexp)) :
    |F2R f| < bpow beta e' := by
  obtain ⟨m, e⟩ := f
  simp only at h
  rcases le_or_gt e e' with he | he
  · rw [← F2R_Zabs]
    have hsplit : bpow beta e' =
        ((Zpower beta.val (e' - e) : Int) : ℝ) * bpow beta e := by
      rw [IZR_Zpower beta (by omega : (0:Int) ≤ e' - e), ← bpow_plus]
      congr 1
      ring
    rw [hsplit]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (bpow_gt_0 beta e)
  · rw [Zpower_of_neg _ (by omega : e' - e < 0)] at h
    exact absurd h (not_lt.mpr (abs_nonneg _))

/-- Coq `Float_prop.F2R_change_exp`: lowering the exponent, exactly. -/
theorem F2R_change_exp (e' m e : Int) (he : e' ≤ e) :
    F2R (⟨m, e⟩ : FlocqFloat beta) =
      F2R (⟨m * Zpower beta.val (e - e'), e'⟩ : FlocqFloat beta) := by
  unfold F2R
  push_cast
  rw [IZR_Zpower beta (by omega : (0:Int) ≤ e - e')]
  rw [mul_assoc, ← bpow_plus]
  congr 2
  ring

/-- Coq `Float_prop.F2R_prec_normalize`. -/
theorem F2R_prec_normalize (m e e' p : Int)
    (hm : |m| < Zpower beta.val p)
    (hf : bpow beta (e' - 1) ≤ |F2R (⟨m, e⟩ : FlocqFloat beta)|) :
    F2R (⟨m, e⟩ : FlocqFloat beta) =
      F2R (⟨m * Zpower beta.val (e - e' + p), e' - p⟩ : FlocqFloat beta) := by
  have hp : 0 ≤ p := by
    by_contra hc
    rw [Zpower_of_neg _ (by omega : p < 0)] at hm
    exact absurd hm (not_lt.mpr (abs_nonneg m))
  have hkey : e' - 1 < e + p := by
    apply lt_bpow beta
    apply lt_of_le_of_lt hf
    rw [← F2R_Zabs]
    have hsplit : bpow beta (e + p) =
        ((Zpower beta.val p : Int) : ℝ) * bpow beta e := by
      rw [IZR_Zpower beta hp, ← bpow_plus]
      congr 1
      ring
    rw [hsplit]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (bpow_gt_0 beta e)
  have := F2R_change_exp beta (e' - p) m e (by omega)
  rw [this]
  congr 2
  ring

/-! ### Floats and `mag` -/

/-- Coq `Float_prop.mag_F2R_bounds`. -/
theorem mag_F2R_bounds (x : ℝ) (m e : Int) (hm : 0 < m)
    (hx : F2R (⟨m, e⟩ : FlocqFloat beta) ≤ x ∧
          x < F2R (⟨m + 1, e⟩ : FlocqFloat beta)) :
    mag beta x = mag beta (F2R (⟨m, e⟩ : FlocqFloat beta)) := by
  have hp1 : 0 < F2R (⟨m, e⟩ : FlocqFloat beta) := F2R_gt_0 beta _ hm
  have hx1 : 0 < x := lt_of_lt_of_le hp1 hx.1
  set ex := mag beta (F2R (⟨m, e⟩ : FlocqFloat beta)) with hex
  have He := And.intro
    (bpow_mag_le beta (F2R (⟨m, e⟩ : FlocqFloat beta)) hp1.ne')
    (bpow_mag_gt beta (F2R (⟨m, e⟩ : FlocqFloat beta)))
  rw [abs_of_pos hp1] at He
  apply mag_unique
  rw [abs_of_pos hx1]
  constructor
  · exact le_trans He.1 hx.1
  · exact lt_of_lt_of_le hx.2 (F2R_p1_le_bpow beta m e ex hm He.2)

/-- Coq `Float_prop.mag_F2R`: `mag (F2R ⟨m, e⟩) = mag m + e` for `m ≠ 0`. -/
theorem mag_F2R (m e : Int) (hm : m ≠ 0) :
    mag beta (F2R (⟨m, e⟩ : FlocqFloat beta)) = mag beta (m : ℝ) + e := by
  unfold F2R
  exact mag_mult_bpow beta _ e (by exact_mod_cast hm)

/-- Coq `Float_prop.float_distribution_pos`: a float strictly between
    `⟨m1, e1⟩` and `⟨m1 + 1, e1⟩` (with `0 < m1`) has a smaller exponent and
    the same `mag`-of-mantissa-plus-exponent.  (Unused in Flocq 4.2.2 itself;
    ported for completeness of this file.) -/
theorem float_distribution_pos (m1 e1 m2 e2 : Int) (hp1 : 0 < m1)
    (h : F2R (⟨m1, e1⟩ : FlocqFloat beta) < F2R (⟨m2, e2⟩ : FlocqFloat beta) ∧
         F2R (⟨m2, e2⟩ : FlocqFloat beta) < F2R (⟨m1 + 1, e1⟩ : FlocqFloat beta)) :
    e2 < e1 ∧ e1 + mag beta (m1 : ℝ) = e2 + mag beta (m2 : ℝ) := by
  obtain ⟨H12, H21⟩ := h
  have He : e2 < e1 := by
    by_contra H0
    rw [F2R_change_exp beta e1 m2 e2 (not_lt.mp H0)] at H12 H21
    have h1 := lt_F2R beta e1 m1 _ H12
    have h2 := lt_F2R beta e1 _ (m1 + 1) H21
    omega
  refine ⟨He, ?_⟩
  have hp2 : 0 < m2 :=
    gt_0_F2R beta m2 e2 (lt_trans (F2R_gt_0 beta ⟨m1, e1⟩ hp1) H12)
  rw [add_comm e1, add_comm e2, ← mag_F2R beta m1 e1 hp1.ne',
      ← mag_F2R beta m2 e2 hp2.ne']
  exact (mag_F2R_bounds beta _ m1 e1 hp1 ⟨H12.le, H21⟩).symm

end

end LCC.Flocq
