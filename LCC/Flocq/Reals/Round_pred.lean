/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Round_pred.v` (Flocq 4.2.2): properties of the abstract
  rounding predicates of `Core/Defs.v`.

  Source of truth: /home/degen2/lcc/flocq/Core/Round_pred.v

  Scope: the subset that `Generic_fmt.v` (and hence this wave) depends on:
  uniqueness/monotonicity of the DN/UP/N points, the opp lemmas, the
  DN/UP-split characterization of round-to-nearest, the sign lemmas, and
  `Rnd_NA_pt_N`.  The `round_val_of_pred`/`round_fun_of_pred` choice gadgets
  and the remaining `Rnd_NG`/`Rnd_N0` theory are dropped this wave
  -- TODO(flocq-reals): port on demand (nothing in the CompCert-needed
  surface uses them directly; `Rnd_NG_pt` uniqueness comes with Round_NE).
-/

import LCC.Flocq.Reals.Defs

namespace LCC.Flocq

noncomputable section

/-- Coq `Round_pred.Rnd_DN_pt_monotone`. -/
theorem Rnd_DN_pt_monotone (F : ℝ → Prop) : round_pred_monotone (Rnd_DN_pt F) :=
  fun _x _y _f _g hx hy hxy =>
    hy.2.2 _ hx.1 (le_trans hx.2.1 hxy)

/-- Coq `Round_pred.Rnd_DN_pt_unique`. -/
theorem Rnd_DN_pt_unique (F : ℝ → Prop) (x f1 f2 : ℝ)
    (h1 : Rnd_DN_pt F x f1) (h2 : Rnd_DN_pt F x f2) : f1 = f2 :=
  le_antisymm (h2.2.2 f1 h1.1 h1.2.1) (h1.2.2 f2 h2.1 h2.2.1)

/-- Coq `Round_pred.Rnd_UP_pt_monotone`. -/
theorem Rnd_UP_pt_monotone (F : ℝ → Prop) : round_pred_monotone (Rnd_UP_pt F) :=
  fun _x _y _f _g hx hy hxy =>
    hx.2.2 _ hy.1 (le_trans hxy hy.2.1)

/-- Coq `Round_pred.Rnd_UP_pt_unique`. -/
theorem Rnd_UP_pt_unique (F : ℝ → Prop) (x f1 f2 : ℝ)
    (h1 : Rnd_UP_pt F x f1) (h2 : Rnd_UP_pt F x f2) : f1 = f2 :=
  le_antisymm (h1.2.2 f2 h2.1 h2.2.1) (h2.2.2 f1 h1.1 h1.2.1)

/-- Coq `Round_pred.Rnd_UP_pt_opp`: negating a DN point gives an UP point. -/
theorem Rnd_UP_pt_opp (F : ℝ → Prop) (hF : ∀ x, F x → F (-x))
    (x f : ℝ) (h : Rnd_DN_pt F x f) : Rnd_UP_pt F (-x) (-f) := by
  refine ⟨hF f h.1, by linarith [h.2.1], ?_⟩
  intro g hg hxg
  have := h.2.2 (-g) (hF g hg) (by linarith)
  linarith

/-- Coq `Round_pred.Rnd_DN_pt_opp`: negating an UP point gives a DN point. -/
theorem Rnd_DN_pt_opp (F : ℝ → Prop) (hF : ∀ x, F x → F (-x))
    (x f : ℝ) (h : Rnd_UP_pt F x f) : Rnd_DN_pt F (-x) (-f) := by
  refine ⟨hF f h.1, by linarith [h.2.1], ?_⟩
  intro g hg hxg
  have := h.2.2 (-g) (hF g hg) (by linarith)
  linarith

/-- Coq `Round_pred.Rnd_DN_UP_pt_split`: any format point is at or below the
    DN point or at or above the UP point. -/
theorem Rnd_DN_UP_pt_split (F : ℝ → Prop) (x d u : ℝ)
    (hd : Rnd_DN_pt F x d) (hu : Rnd_UP_pt F x u)
    (f : ℝ) (hf : F f) : f ≤ d ∨ u ≤ f := by
  rcases le_or_gt f x with h | h
  · exact Or.inl (hd.2.2 f hf h)
  · exact Or.inr (hu.2.2 f hf h.le)

/-- Coq `Round_pred.Rnd_DN_pt_refl`. -/
theorem Rnd_DN_pt_refl (F : ℝ → Prop) (x : ℝ) (hx : F x) : Rnd_DN_pt F x x :=
  ⟨hx, le_refl x, fun _g _ h => h⟩

/-- Coq `Round_pred.Rnd_DN_pt_idempotent`. -/
theorem Rnd_DN_pt_idempotent (F : ℝ → Prop) (x f : ℝ)
    (h : Rnd_DN_pt F x f) (hx : F x) : f = x :=
  le_antisymm h.2.1 (h.2.2 x hx (le_refl x))

/-- Coq `Round_pred.Rnd_UP_pt_refl`. -/
theorem Rnd_UP_pt_refl (F : ℝ → Prop) (x : ℝ) (hx : F x) : Rnd_UP_pt F x x :=
  ⟨hx, le_refl x, fun _g _ h => h⟩

/-- Coq `Round_pred.Rnd_UP_pt_idempotent`. -/
theorem Rnd_UP_pt_idempotent (F : ℝ → Prop) (x f : ℝ)
    (h : Rnd_UP_pt F x f) (hx : F x) : f = x :=
  le_antisymm (h.2.2 x hx (le_refl x)) h.2.1

/-- Coq `Round_pred.Rnd_N_pt_DN_or_UP`: a nearest point is a DN or an UP point. -/
theorem Rnd_N_pt_DN_or_UP (F : ℝ → Prop) (x f : ℝ) (hf : Rnd_N_pt F x f) :
    Rnd_DN_pt F x f ∨ Rnd_UP_pt F x f := by
  rcases le_or_gt x f with hxf | hxf
  · right
    refine ⟨hf.1, hxf, ?_⟩
    intro g hg hxg
    have h := hf.2 g hg
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
    linarith
  · left
    refine ⟨hf.1, hxf.le, ?_⟩
    intro g hg hgx
    have h := hf.2 g hg
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
    linarith

/-- Coq `Round_pred.Rnd_N_pt_DN_or_UP_eq`. -/
theorem Rnd_N_pt_DN_or_UP_eq (F : ℝ → Prop) (x fd fu f : ℝ)
    (hd : Rnd_DN_pt F x fd) (hu : Rnd_UP_pt F x fu) (hf : Rnd_N_pt F x f) :
    f = fd ∨ f = fu := by
  rcases Rnd_N_pt_DN_or_UP F x f hf with h | h
  · exact Or.inl (Rnd_DN_pt_unique F x f fd h hd)
  · exact Or.inr (Rnd_UP_pt_unique F x f fu h hu)

/-- Coq `Round_pred.Rnd_N_pt_opp_inv`. -/
theorem Rnd_N_pt_opp_inv (F : ℝ → Prop) (hF : ∀ x, F x → F (-x))
    (x f : ℝ) (h : Rnd_N_pt F (-x) (-f)) : Rnd_N_pt F x f := by
  refine ⟨by simpa using hF _ h.1, ?_⟩
  intro g hg
  have := h.2 (-g) (hF g hg)
  calc |f - x| = |(-f) - (-x)| := by rw [show (-f) - (-x) = -(f - x) by ring, abs_neg]
  _ ≤ |(-g) - (-x)| := this
  _ = |g - x| := by rw [show (-g) - (-x) = -(g - x) by ring, abs_neg]

/-- Coq `Round_pred.Rnd_N_pt_monotone`. -/
theorem Rnd_N_pt_monotone (F : ℝ → Prop) (x y f g : ℝ)
    (hf : Rnd_N_pt F x f) (hg : Rnd_N_pt F y g) (hxy : x < y) : f ≤ g := by
  by_contra hgf
  push_neg at hgf
  have h1 := hf.2 g hg.1
  have h2 := hg.2 f hf.1
  rcases le_or_gt x g with hxg | hgx
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
    linarith
  · rcases le_or_gt f y with hfy | hyf
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h2
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h1
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h2
      linarith

/-- Coq `Round_pred.Rnd_N_pt_unique`: away from the midpoint, the nearest
    point is unique. -/
theorem Rnd_N_pt_unique (F : ℝ → Prop) (x d u f1 f2 : ℝ)
    (hd : Rnd_DN_pt F x d) (hu : Rnd_UP_pt F x u)
    (hdu : x - d ≠ u - x)
    (h1 : Rnd_N_pt F x f1) (h2 : Rnd_N_pt F x f2) : f1 = f2 := by
  have key : ∀ a b : ℝ, Rnd_N_pt F x a → Rnd_N_pt F x b → a < b → False := by
    intro a b ha hb hab
    rcases Rnd_N_pt_DN_or_UP F x a ha with hda | hua
    · rcases Rnd_N_pt_DN_or_UP F x b hb with hdb | hub
      · exact absurd (Rnd_DN_pt_unique F x a b hda hdb) (ne_of_lt hab)
      · have had : a = d := Rnd_DN_pt_unique F x a d hda hd
        have hbu : b = u := Rnd_UP_pt_unique F x b u hub hu
        have e1 := ha.2 b hb.1
        have e2 := hb.2 a ha.1
        have hax : a ≤ x := hda.2.1
        have hxb : x ≤ b := hub.2.1
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at e1
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at e2
        exact hdu (by rw [← had, ← hbu]; linarith)
    · rcases Rnd_N_pt_DN_or_UP F x b hb with hdb | hub
      · have hbx : b ≤ x := hdb.2.1
        have hxa : x ≤ a := hua.2.1
        linarith
      · exact absurd (Rnd_UP_pt_unique F x a b hua hub) (ne_of_lt hab)
  rcases lt_trichotomy f1 f2 with h | h | h
  · exact absurd (key f1 f2 h1 h2 h) not_false
  · exact h
  · exact absurd (key f2 f1 h2 h1 h) not_false

/-- Coq `Round_pred.Rnd_N_pt_refl`. -/
theorem Rnd_N_pt_refl (F : ℝ → Prop) (x : ℝ) (hx : F x) : Rnd_N_pt F x x :=
  ⟨hx, fun g _ => by simpa using abs_nonneg (g - x)⟩

/-- Coq `Round_pred.Rnd_N_pt_idempotent`. -/
theorem Rnd_N_pt_idempotent (F : ℝ → Prop) (x f : ℝ)
    (h : Rnd_N_pt F x f) (hx : F x) : f = x := by
  have := h.2 x hx
  simp only [sub_self, abs_zero] at this
  have := abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  linarith [this]

/-- Coq `Round_pred.Rnd_N_pt_0`. -/
theorem Rnd_N_pt_0 (F : ℝ → Prop) (hF : F 0) : Rnd_N_pt F 0 0 :=
  ⟨hF, fun g _ => by simpa using abs_nonneg g⟩

/-- Coq `Round_pred.Rnd_N_pt_ge_0`. -/
theorem Rnd_N_pt_ge_0 (F : ℝ → Prop) (hF : F 0) (x f : ℝ)
    (hx : 0 ≤ x) (hxf : Rnd_N_pt F x f) : 0 ≤ f := by
  rcases hx.lt_or_eq with h | h
  · exact Rnd_N_pt_monotone F 0 x 0 f (Rnd_N_pt_0 F hF) hxf h
  · rw [← h] at hxf
    rw [Rnd_N_pt_idempotent F 0 f hxf hF]

/-- Coq `Round_pred.Rnd_N_pt_le_0`. -/
theorem Rnd_N_pt_le_0 (F : ℝ → Prop) (hF : F 0) (x f : ℝ)
    (hx : x ≤ 0) (hxf : Rnd_N_pt F x f) : f ≤ 0 := by
  rcases hx.lt_or_eq with h | h
  · exact Rnd_N_pt_monotone F x 0 f 0 hxf (Rnd_N_pt_0 F hF) h
  · rw [h] at hxf
    rw [Rnd_N_pt_idempotent F 0 f hxf hF]

/-- Coq `Round_pred.Rnd_N_pt_abs`. -/
theorem Rnd_N_pt_abs (F : ℝ → Prop) (hF0 : F 0) (hF : ∀ x, F x → F (-x))
    (x f : ℝ) (hxf : Rnd_N_pt F x f) : Rnd_N_pt F |x| |f| := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [abs_of_neg hx, abs_of_nonpos (Rnd_N_pt_le_0 F hF0 x f hx.le hxf)]
    exact Rnd_N_pt_opp_inv F hF (-x) (-f) (by simpa using hxf)
  · rw [abs_of_nonneg hx, abs_of_nonneg (Rnd_N_pt_ge_0 F hF0 x f hx hxf)]
    exact hxf

/-- Coq `Round_pred.Rnd_N_pt_DN_UP`: a format point within both half-gaps is
    a nearest point. -/
theorem Rnd_N_pt_DN_UP (F : ℝ → Prop) (x d u f : ℝ) (hf : F f)
    (hxd : Rnd_DN_pt F x d) (hxu : Rnd_UP_pt F x u)
    (hd : |f - x| ≤ x - d) (hu : |f - x| ≤ u - x) : Rnd_N_pt F x f := by
  refine ⟨hf, ?_⟩
  intro g hg
  rcases Rnd_DN_UP_pt_split F x d u hxd hxu g hg with hgd | hgu
  · calc |f - x| ≤ x - d := hd
    _ ≤ x - g := by linarith
    _ = |g - x| := by
        rw [abs_of_nonpos (by linarith [hxd.2.1])]
        ring
  · calc |f - x| ≤ u - x := hu
    _ ≤ g - x := by linarith
    _ = |g - x| := by
        rw [abs_of_nonneg (by linarith [hxu.2.1])]

/-- Coq `Round_pred.Rnd_N_pt_DN`: when the DN point is at least as close,
    it is a nearest point. -/
theorem Rnd_N_pt_DN (F : ℝ → Prop) (x d u : ℝ)
    (hd : Rnd_DN_pt F x d) (hu : Rnd_UP_pt F x u)
    (hx : x - d ≤ u - x) : Rnd_N_pt F x d := by
  apply Rnd_N_pt_DN_UP F x d u d hd.1 hd hu
  · rw [abs_of_nonpos (by linarith [hd.2.1])]
    linarith
  · rw [abs_of_nonpos (by linarith [hd.2.1])]
    linarith

/-- Coq `Round_pred.Rnd_N_pt_UP`: when the UP point is at least as close,
    it is a nearest point. -/
theorem Rnd_N_pt_UP (F : ℝ → Prop) (x d u : ℝ)
    (hd : Rnd_DN_pt F x d) (hu : Rnd_UP_pt F x u)
    (hx : u - x ≤ x - d) : Rnd_N_pt F x u := by
  apply Rnd_N_pt_DN_UP F x d u u hu.1 hd hu
  · rw [abs_of_nonneg (by linarith [hu.2.1])]
    linarith
  · rw [abs_of_nonneg (by linarith [hu.2.1])]

/-- Coq `Round_pred.Rnd_NA_pt_N`: a nearest point at least as large as `x` in
    magnitude is a ties-away nearest point. -/
theorem Rnd_NA_pt_N (F : ℝ → Prop) (hF : F 0) (x f : ℝ)
    (hxf : Rnd_N_pt F x f) (h : |x| ≤ |f|) : Rnd_NA_pt F x f := by
  refine ⟨hxf, ?_⟩
  intro g hg
  have e1 : |f - x| ≤ |g - x| := hxf.2 g hg.1
  have e2 : |g - x| ≤ |f - x| := hg.2 f hxf.1
  rcases abs_eq_abs.mp (le_antisymm e1 e2) with heq | heq
  · have : f = g := by linarith
    rw [this]
  · have hg2 : g = 2 * x - f := by linarith
    rcases le_or_gt 0 x with hx | hx
    · have hf0 : 0 ≤ f := Rnd_N_pt_ge_0 F hF x f hx hxf
      have hg0 : 0 ≤ g := Rnd_N_pt_ge_0 F hF x g hx hg
      rw [abs_of_nonneg hx, abs_of_nonneg hf0] at h
      rw [abs_of_nonneg hg0, abs_of_nonneg hf0]
      linarith
    · have hf0 : f ≤ 0 := Rnd_N_pt_le_0 F hF x f hx.le hxf
      have hg0 : g ≤ 0 := Rnd_N_pt_le_0 F hF x g hx.le hg
      rw [abs_of_neg hx, abs_of_nonpos hf0] at h
      rw [abs_of_nonpos hg0, abs_of_nonpos hf0]
      linarith

/-- Coq `Round_pred.satisfies_any` (the `Inductive` becomes a structure). -/
structure satisfies_any (F : ℝ → Prop) : Prop where
  any_0 : F 0
  any_opp : ∀ x : ℝ, F x → F (-x)
  any_DN : round_pred_total (Rnd_DN_pt F)

/-- Coq `Round_pred.satisfies_any_eq`: `satisfies_any` transports along
    pointwise equivalence of formats. -/
theorem satisfies_any_eq (F1 F2 : ℝ → Prop) (heq : ∀ x, F1 x ↔ F2 x)
    (h : satisfies_any F1) : satisfies_any F2 := by
  refine ⟨(heq 0).mp h.any_0,
    fun x hx => (heq _).mp (h.any_opp x ((heq x).mpr hx)),
    fun x => ?_⟩
  obtain ⟨f, hf⟩ := h.any_DN x
  exact ⟨f, (heq f).mp hf.1, hf.2.1,
    fun g hg hgx => hf.2.2 g ((heq g).mpr hg) hgx⟩

end

end LCC.Flocq
