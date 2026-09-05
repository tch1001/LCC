/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Round_pred.v` (Flocq 4.2.2): properties of the abstract
  rounding predicates of `Core/Defs.v`.

  Source of truth: /home/degen2/lcc/flocq/Core/Round_pred.v

  Coverage (see docs/progress/Flocq-Reals-markers.md): all 78 declarations of
  Round_pred.v are ported, here or in one other place:
  - the `Rnd_NG_pt_*` family (`Rnd_NG_pt_unique_prop`, `Rnd_NG_pt_unique`,
    `Rnd_NG_pt_monotone`, `Rnd_NG_pt_refl`, `Rnd_NG_pt_opp_inv`;
    Round_pred.v:701-753) is ported in LCC/Flocq/Reals/Round_NE.lean (that
    wave's decision; Round_NE.lean sits above this file);
  - TODO(flocq-reals): `Rnd_NG_unique` (Round_pred.v:778) is not ported
    anywhere yet — it is the one-line function corollary of
    `Rnd_NG_pt_unique` and, like it, belongs in Round_NE.lean (cannot be
    stated here); nothing in Flocq or CompCert uses it.
  - `Rnd_NA_pt_unique_prop`/`Rnd_N0_pt_unique_prop` are stated with
    `Rnd_NG_pt_unique_prop` unfolded (definitional), and the NA/N0
    uniqueness/monotonicity proofs are direct instead of going through the
    NG lemmas.
  - `round_val_of_pred`/`round_fun_of_pred` are `Classical.choose` plus a
    separate `_spec` theorem (Coq's sig type).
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

/-! ## Appendix: the rest of `Round_pred.v` (deferred from wave 1) —
    rounding *functions* (`Rnd_DN` … `Rnd_N0`), the choice gadgets, the
    `ZR` lemmas, the `Rnd_NA`/`Rnd_N0` theory, the sign lemmas for
    predicates, the `equiv_format` lemmas and `satisfies_any_imp_*`.
    The `Rnd_NG_pt_*` lemmas themselves live in LCC/Flocq/Reals/Round_NE.lean
    (above this file), so the NA/N0 proofs below are direct rather than via
    `Rnd_NG_pt_unique`/`Rnd_NG_pt_monotone`. -/

section Round_pred_appendix

/-- Coq `Round_pred.Rnd_DN`: `rnd` is a round-down function for `F`. -/
def Rnd_DN (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_DN_pt F x (rnd x)

/-- Coq `Round_pred.Rnd_UP`. -/
def Rnd_UP (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_UP_pt F x (rnd x)

/-- Coq `Round_pred.Rnd_ZR`. -/
def Rnd_ZR (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_ZR_pt F x (rnd x)

/-- Coq `Round_pred.Rnd_N`. -/
def Rnd_N (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_N_pt F x (rnd x)

/-- Coq `Round_pred.Rnd_NG`. -/
def Rnd_NG (F : ℝ → Prop) (P : ℝ → ℝ → Prop) (rnd : ℝ → ℝ) : Prop :=
  ∀ x, Rnd_NG_pt F P x (rnd x)

/-- Coq `Round_pred.Rnd_NA`. -/
def Rnd_NA (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_NA_pt F x (rnd x)

/-- Coq `Round_pred.Rnd_N0`. -/
def Rnd_N0 (F : ℝ → Prop) (rnd : ℝ → ℝ) : Prop := ∀ x, Rnd_N0_pt F x (rnd x)

/-- Coq `Round_pred.round_val_of_pred` (Coq builds the `{f | rnd x f}`
    witness with `completeness`; here it is `Classical.choose`, with the
    sig-property split off as `round_val_of_pred_spec`). -/
noncomputable def round_val_of_pred (rnd : ℝ → ℝ → Prop) (h : round_pred rnd)
    (x : ℝ) : ℝ :=
  Classical.choose (h.1 x)

/-- The sig-property of Coq `Round_pred.round_val_of_pred`. -/
theorem round_val_of_pred_spec (rnd : ℝ → ℝ → Prop) (h : round_pred rnd) (x : ℝ) :
    rnd x (round_val_of_pred rnd h x) :=
  Classical.choose_spec (h.1 x)

/-- Coq `Round_pred.round_fun_of_pred` (the function half of the sig). -/
noncomputable def round_fun_of_pred (rnd : ℝ → ℝ → Prop) (h : round_pred rnd) :
    ℝ → ℝ :=
  fun x => round_val_of_pred rnd h x

/-- The sig-property of Coq `Round_pred.round_fun_of_pred`. -/
theorem round_fun_of_pred_spec (rnd : ℝ → ℝ → Prop) (h : round_pred rnd) :
    ∀ x, rnd x (round_fun_of_pred rnd h x) :=
  fun x => round_val_of_pred_spec rnd h x

/-- Coq `Round_pred.round_unique`. -/
theorem round_unique (rnd : ℝ → ℝ → Prop) (hr : round_pred_monotone rnd)
    (x f1 f2 : ℝ) (h1 : rnd x f1) (h2 : rnd x f2) : f1 = f2 :=
  le_antisymm (hr x x f1 f2 h1 h2 le_rfl) (hr x x f2 f1 h2 h1 le_rfl)

/-- Coq `Round_pred.Rnd_DN_unique`. -/
theorem Rnd_DN_unique (F : ℝ → Prop) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_DN F rnd1) (h2 : Rnd_DN F rnd2) (x : ℝ) : rnd1 x = rnd2 x :=
  Rnd_DN_pt_unique F x _ _ (h1 x) (h2 x)

/-- Coq `Round_pred.Rnd_UP_unique`. -/
theorem Rnd_UP_unique (F : ℝ → Prop) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_UP F rnd1) (h2 : Rnd_UP F rnd2) (x : ℝ) : rnd1 x = rnd2 x :=
  Rnd_UP_pt_unique F x _ _ (h1 x) (h2 x)

/-- Coq `Round_pred.Rnd_DN_opp`. -/
theorem Rnd_DN_opp (F : ℝ → Prop) (hF : ∀ x, F x → F (-x)) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_DN F rnd1) (h2 : Rnd_UP F rnd2) (x : ℝ) : rnd1 (-x) = -rnd2 x := by
  have h := Rnd_UP_pt_opp F hF (-x) _ (h1 (-x))
  rw [neg_neg] at h
  have := Rnd_UP_pt_unique F x _ _ h (h2 x)
  linarith

/-- Coq `Round_pred.Only_DN_or_UP`. -/
theorem Only_DN_or_UP (F : ℝ → Prop) (x fd fu f : ℝ)
    (hd : Rnd_DN_pt F x fd) (hu : Rnd_UP_pt F x fu) (hf : F f)
    (h : fd ≤ f ∧ f ≤ fu) : f = fd ∨ f = fu := by
  rcases le_or_gt x f with hxf | hxf
  · exact Or.inr (le_antisymm h.2 (hu.2.2 f hf hxf))
  · exact Or.inl (le_antisymm (hd.2.2 f hf hxf.le) h.1)

/-- Coq `Round_pred.Rnd_ZR_abs`. -/
theorem Rnd_ZR_abs (F : ℝ → Prop) (rnd : ℝ → ℝ) (h : Rnd_ZR F rnd) (x : ℝ) :
    |rnd x| ≤ |x| := by
  have hF0 : F 0 := by
    have h0 := (h 0).1 le_rfl
    have h0' := (h 0).2 le_rfl
    have : rnd 0 = 0 := le_antisymm h0.2.1 h0'.2.1
    rw [← this]
    exact h0.1
  rcases le_or_gt 0 x with hx | hx
  · have hd := (h x).1 hx
    rw [abs_of_nonneg hx, abs_of_nonneg (hd.2.2 0 hF0 hx)]
    exact hd.2.1
  · have hu := (h x).2 hx.le
    rw [abs_of_neg hx, abs_of_nonpos (hu.2.2 0 hF0 hx.le)]
    linarith [hu.2.1]

/-- Coq `Round_pred.Rnd_ZR_pt_monotone`. -/
theorem Rnd_ZR_pt_monotone (F : ℝ → Prop) (hF : F 0) :
    round_pred_monotone (Rnd_ZR_pt F) := by
  intro x y f g hx hy hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · have hxd := hx.1 hx0
    have hyd := hy.1 (le_trans hx0 hxy)
    exact hyd.2.2 f hxd.1 (le_trans hxd.2.1 hxy)
  · have hxu := hx.2 hx0.le
    rcases le_or_gt 0 y with hy0 | hy0
    · have hyd := hy.1 hy0
      exact le_trans (hxu.2.2 0 hF hx0.le) (hyd.2.2 0 hF hy0)
    · have hyu := hy.2 hy0.le
      exact hxu.2.2 g hyu.1 (le_trans hxy hyu.2.1)

/-! ### Ties away from zero — Coq `Rnd_NA_*` -/

/-- Coq `Round_pred.Rnd_NA_NG_pt`. -/
theorem Rnd_NA_NG_pt (F : ℝ → Prop) (hF : F 0) (x f : ℝ) :
    Rnd_NA_pt F x f ↔ Rnd_NG_pt F (fun x f => |x| ≤ |f|) x f := by
  rcases le_or_gt 0 x with hx | hx
  · constructor
    · rintro ⟨h1, h2⟩
      have hf := Rnd_N_pt_ge_0 F hF x f hx h1
      refine ⟨h1, ?_⟩
      rcases Rnd_N_pt_DN_or_UP F x f h1 with h3 | h3
      · right
        intro f2 hxf2
        have h2' := h2 f2 hxf2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h4 | h4
        · exact Rnd_DN_pt_unique F x f2 f h4 h3
        · have hf2 := Rnd_N_pt_ge_0 F hF x f2 hx hxf2
          rw [abs_of_nonneg hf2, abs_of_nonneg hf] at h2'
          exact le_antisymm h2' (le_trans h3.2.1 h4.2.1)
      · left
        show |x| ≤ |f|
        rw [abs_of_nonneg hf, abs_of_nonneg hx]
        exact h3.2.1
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f2 hxf2 => ?_⟩
      rcases h2 with h2 | h2
      · have hf := Rnd_N_pt_ge_0 F hF x f hx h1
        have hf2 := Rnd_N_pt_ge_0 F hF x f2 hx hxf2
        rw [abs_of_nonneg hf2, abs_of_nonneg hf]
        rw [abs_of_nonneg hx, abs_of_nonneg hf] at h2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h3 | h3
        · exact le_trans h3.2.1 h2
        · exact h3.2.2 f h1.1 h2
      · rw [h2 f2 hxf2]
  · have hx' := hx.le
    constructor
    · rintro ⟨h1, h2⟩
      have hf := Rnd_N_pt_le_0 F hF x f hx' h1
      refine ⟨h1, ?_⟩
      rcases Rnd_N_pt_DN_or_UP F x f h1 with h3 | h3
      · left
        show |x| ≤ |f|
        rw [abs_of_nonpos hf, abs_of_nonpos hx']
        linarith [h3.2.1]
      · right
        intro f2 hxf2
        have h2' := h2 f2 hxf2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h4 | h4
        · have hf2 := Rnd_N_pt_le_0 F hF x f2 hx' hxf2
          rw [abs_of_nonpos hf2, abs_of_nonpos hf] at h2'
          exact le_antisymm (le_trans h4.2.1 h3.2.1) (by linarith)
        · exact Rnd_UP_pt_unique F x f2 f h4 h3
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f2 hxf2 => ?_⟩
      rcases h2 with h2 | h2
      · have hf := Rnd_N_pt_le_0 F hF x f hx' h1
        have hf2 := Rnd_N_pt_le_0 F hF x f2 hx' hxf2
        rw [abs_of_nonpos hf2, abs_of_nonpos hf]
        rw [abs_of_nonpos hx', abs_of_nonpos hf] at h2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h3 | h3
        · exact neg_le_neg (h3.2.2 f h1.1 (by linarith))
        · exact neg_le_neg (le_trans (by linarith) h3.2.1)
      · rw [h2 f2 hxf2]

/-- Coq `Round_pred.Rnd_NA_pt_unique_prop`, stated with Coq's
    `Rnd_NG_pt_unique_prop F (fun a b => |a| ≤ |b|)` unfolded (that
    definition lives in LCC/Flocq/Reals/Round_NE.lean, above this file; the
    two are definitionally equal, so this term can be passed wherever the
    folded form is expected). -/
theorem Rnd_NA_pt_unique_prop (F : ℝ → Prop) (hF : F 0) :
    ∀ x d u : ℝ, Rnd_DN_pt F x d → Rnd_N_pt F x d → Rnd_UP_pt F x u → Rnd_N_pt F x u →
      |x| ≤ |u| → |x| ≤ |d| → d = u := by
  intro x d u hxd1 _ hxu1 _ hu hd
  apply le_antisymm (le_trans hxd1.2.1 hxu1.2.1)
  rcases le_or_gt 0 x with hx | hx
  · have hd0 : 0 ≤ d := hxd1.2.2 0 hF hx
    rw [abs_of_nonneg hx, abs_of_nonneg hd0] at hd
    exact hxu1.2.2 d hxd1.1 hd
  · have hu0 : u ≤ 0 := hxu1.2.2 0 hF hx.le
    rw [abs_of_neg hx, abs_of_nonpos hu0] at hu
    exact hxd1.2.2 u hxu1.1 (by linarith)

/-- Coq `Round_pred.Rnd_NA_pt_unique` (direct proof: two ties-away points
    have equal absolute values and the same sign). -/
theorem Rnd_NA_pt_unique (F : ℝ → Prop) (hF : F 0) (x f1 f2 : ℝ)
    (h1 : Rnd_NA_pt F x f1) (h2 : Rnd_NA_pt F x f2) : f1 = f2 := by
  have heq : |f1| = |f2| := le_antisymm (h2.2 f1 h1.1) (h1.2 f2 h2.1)
  rcases le_or_gt 0 x with hx | hx
  · rwa [abs_of_nonneg (Rnd_N_pt_ge_0 F hF x f1 hx h1.1),
         abs_of_nonneg (Rnd_N_pt_ge_0 F hF x f2 hx h2.1)] at heq
  · rw [abs_of_nonpos (Rnd_N_pt_le_0 F hF x f1 hx.le h1.1),
        abs_of_nonpos (Rnd_N_pt_le_0 F hF x f2 hx.le h2.1)] at heq
    linarith

/-- Coq `Round_pred.Rnd_NA_unique`. -/
theorem Rnd_NA_unique (F : ℝ → Prop) (hF : F 0) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_NA F rnd1) (h2 : Rnd_NA F rnd2) (x : ℝ) : rnd1 x = rnd2 x :=
  Rnd_NA_pt_unique F hF x _ _ (h1 x) (h2 x)

/-- Coq `Round_pred.Rnd_NA_pt_monotone`. -/
theorem Rnd_NA_pt_monotone (F : ℝ → Prop) (hF : F 0) :
    round_pred_monotone (Rnd_NA_pt F) := by
  intro x y f g hxf hyg hxy
  rcases hxy.lt_or_eq with hxy | hxy
  · exact Rnd_N_pt_monotone F x y f g hxf.1 hyg.1 hxy
  · subst hxy
    exact le_of_eq (Rnd_NA_pt_unique F hF x f g hxf hyg)

/-- Coq `Round_pred.Rnd_NA_pt_refl`. -/
theorem Rnd_NA_pt_refl (F : ℝ → Prop) (x : ℝ) (hx : F x) : Rnd_NA_pt F x x :=
  ⟨Rnd_N_pt_refl F x hx, fun f hxf => by rw [Rnd_N_pt_idempotent F x f hxf hx]⟩

/-- Coq `Round_pred.Rnd_NA_pt_idempotent`. -/
theorem Rnd_NA_pt_idempotent (F : ℝ → Prop) (x f : ℝ)
    (h : Rnd_NA_pt F x f) (hx : F x) : f = x :=
  Rnd_N_pt_idempotent F x f h.1 hx

/-! ### Ties toward zero — Coq `Rnd_N0_*` -/

/-- Coq `Round_pred.Rnd_N0_NG_pt`. -/
theorem Rnd_N0_NG_pt (F : ℝ → Prop) (hF : F 0) (x f : ℝ) :
    Rnd_N0_pt F x f ↔ Rnd_NG_pt F (fun x f => |f| ≤ |x|) x f := by
  rcases le_or_gt 0 x with hx | hx
  · constructor
    · rintro ⟨h1, h2⟩
      have hf := Rnd_N_pt_ge_0 F hF x f hx h1
      refine ⟨h1, ?_⟩
      rcases Rnd_N_pt_DN_or_UP F x f h1 with h3 | h3
      · left
        show |f| ≤ |x|
        rw [abs_of_nonneg hf, abs_of_nonneg hx]
        exact h3.2.1
      · right
        intro f2 hxf2
        have h2' := h2 f2 hxf2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h4 | h4
        · have hf2 := Rnd_N_pt_ge_0 F hF x f2 hx hxf2
          rw [abs_of_nonneg hf, abs_of_nonneg hf2] at h2'
          exact le_antisymm (le_trans h4.2.1 h3.2.1) h2'
        · exact Rnd_UP_pt_unique F x f2 f h4 h3
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f2 hxf2 => ?_⟩
      rcases h2 with h2 | h2
      · have hf := Rnd_N_pt_ge_0 F hF x f hx h1
        have hf2 := Rnd_N_pt_ge_0 F hF x f2 hx hxf2
        rw [abs_of_nonneg hf, abs_of_nonneg hf2]
        rw [abs_of_nonneg hx, abs_of_nonneg hf] at h2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h3 | h3
        · exact h3.2.2 f h1.1 h2
        · exact le_trans h2 h3.2.1
      · rw [h2 f2 hxf2]
  · have hx' := hx.le
    constructor
    · rintro ⟨h1, h2⟩
      have hf := Rnd_N_pt_le_0 F hF x f hx' h1
      refine ⟨h1, ?_⟩
      rcases Rnd_N_pt_DN_or_UP F x f h1 with h3 | h3
      · right
        intro f2 hxf2
        have h2' := h2 f2 hxf2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h4 | h4
        · exact Rnd_DN_pt_unique F x f2 f h4 h3
        · have hf2 := Rnd_N_pt_le_0 F hF x f2 hx' hxf2
          rw [abs_of_nonpos hf, abs_of_nonpos hf2] at h2'
          exact le_antisymm (by linarith) (le_trans h3.2.1 h4.2.1)
      · left
        show |f| ≤ |x|
        rw [abs_of_nonpos hf, abs_of_nonpos hx']
        linarith [h3.2.1]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun f2 hxf2 => ?_⟩
      rcases h2 with h2 | h2
      · have hf := Rnd_N_pt_le_0 F hF x f hx' h1
        have hf2 := Rnd_N_pt_le_0 F hF x f2 hx' hxf2
        rw [abs_of_nonpos hf, abs_of_nonpos hf2]
        rw [abs_of_nonpos hx', abs_of_nonpos hf] at h2
        rcases Rnd_N_pt_DN_or_UP F x f2 hxf2 with h3 | h3
        · exact neg_le_neg (le_trans h3.2.1 (by linarith))
        · exact neg_le_neg (h3.2.2 f h1.1 (by linarith))
      · rw [h2 f2 hxf2]

/-- Coq `Round_pred.Rnd_N0_pt_unique_prop`, stated with
    `Rnd_NG_pt_unique_prop F (fun a b => |b| ≤ |a|)` unfolded (see
    `Rnd_NA_pt_unique_prop`). -/
theorem Rnd_N0_pt_unique_prop (F : ℝ → Prop) (_hF : F 0) :
    ∀ x d u : ℝ, Rnd_DN_pt F x d → Rnd_N_pt F x d → Rnd_UP_pt F x u → Rnd_N_pt F x u →
      |u| ≤ |x| → |d| ≤ |x| → d = u := by
  intro x d u hxd1 _ hxu1 _ hu hd
  apply le_antisymm (le_trans hxd1.2.1 hxu1.2.1)
  rcases le_or_gt 0 x with hx | hx
  · have hu0 : 0 ≤ u := le_trans hx hxu1.2.1
    rw [abs_of_nonneg hx, abs_of_nonneg hu0] at hu
    exact hxd1.2.2 u hxu1.1 hu
  · have hd0 : d ≤ 0 := le_trans hxd1.2.1 hx.le
    rw [abs_of_neg hx, abs_of_nonpos hd0] at hd
    exact hxu1.2.2 d hxd1.1 (by linarith)

/-- Coq `Round_pred.Rnd_N0_pt_unique` (direct proof, as `Rnd_NA_pt_unique`). -/
theorem Rnd_N0_pt_unique (F : ℝ → Prop) (hF : F 0) (x f1 f2 : ℝ)
    (h1 : Rnd_N0_pt F x f1) (h2 : Rnd_N0_pt F x f2) : f1 = f2 := by
  have heq : |f1| = |f2| := le_antisymm (h1.2 f2 h2.1) (h2.2 f1 h1.1)
  rcases le_or_gt 0 x with hx | hx
  · rwa [abs_of_nonneg (Rnd_N_pt_ge_0 F hF x f1 hx h1.1),
         abs_of_nonneg (Rnd_N_pt_ge_0 F hF x f2 hx h2.1)] at heq
  · rw [abs_of_nonpos (Rnd_N_pt_le_0 F hF x f1 hx.le h1.1),
        abs_of_nonpos (Rnd_N_pt_le_0 F hF x f2 hx.le h2.1)] at heq
    linarith

/-- Coq `Round_pred.Rnd_N0_pt_N`: a nearest point at most as large as `x`
    in magnitude is a ties-to-zero nearest point. -/
theorem Rnd_N0_pt_N (F : ℝ → Prop) (hF : F 0) (x f : ℝ)
    (hxf : Rnd_N_pt F x f) (h : |f| ≤ |x|) : Rnd_N0_pt F x f := by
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

/-- Coq `Round_pred.Rnd_N0_unique`. -/
theorem Rnd_N0_unique (F : ℝ → Prop) (hF : F 0) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_N0 F rnd1) (h2 : Rnd_N0 F rnd2) (x : ℝ) : rnd1 x = rnd2 x :=
  Rnd_N0_pt_unique F hF x _ _ (h1 x) (h2 x)

/-- Coq `Round_pred.Rnd_N0_pt_monotone`. -/
theorem Rnd_N0_pt_monotone (F : ℝ → Prop) (hF : F 0) :
    round_pred_monotone (Rnd_N0_pt F) := by
  intro x y f g hxf hyg hxy
  rcases hxy.lt_or_eq with hxy | hxy
  · exact Rnd_N_pt_monotone F x y f g hxf.1 hyg.1 hxy
  · subst hxy
    exact le_of_eq (Rnd_N0_pt_unique F hF x f g hxf hyg)

/-- Coq `Round_pred.Rnd_N0_pt_refl`. -/
theorem Rnd_N0_pt_refl (F : ℝ → Prop) (x : ℝ) (hx : F x) : Rnd_N0_pt F x x :=
  ⟨Rnd_N_pt_refl F x hx, fun f hxf => by rw [Rnd_N_pt_idempotent F x f hxf hx]⟩

/-- Coq `Round_pred.Rnd_N0_pt_idempotent`. -/
theorem Rnd_N0_pt_idempotent (F : ℝ → Prop) (x f : ℝ)
    (h : Rnd_N0_pt F x f) (hx : F x) : f = x :=
  Rnd_N_pt_idempotent F x f h.1 hx

/-! ### Sign lemmas for monotone predicates -/

/-- Coq `Round_pred.round_pred_ge_0`. -/
theorem round_pred_ge_0 (P : ℝ → ℝ → Prop) (hP : round_pred_monotone P)
    (hP0 : P 0 0) (x f : ℝ) (hxf : P x f) (hx : 0 ≤ x) : 0 ≤ f :=
  hP 0 x 0 f hP0 hxf hx

/-- Coq `Round_pred.round_pred_gt_0`. -/
theorem round_pred_gt_0 (P : ℝ → ℝ → Prop) (hP : round_pred_monotone P)
    (hP0 : P 0 0) (x f : ℝ) (hxf : P x f) (hf : 0 < f) : 0 < x := by
  by_contra hx
  exact absurd (hP x 0 f 0 hxf hP0 (not_lt.mp hx)) (not_le.mpr hf)

/-- Coq `Round_pred.round_pred_le_0`. -/
theorem round_pred_le_0 (P : ℝ → ℝ → Prop) (hP : round_pred_monotone P)
    (hP0 : P 0 0) (x f : ℝ) (hxf : P x f) (hx : x ≤ 0) : f ≤ 0 :=
  hP x 0 f 0 hxf hP0 hx

/-- Coq `Round_pred.round_pred_lt_0`. -/
theorem round_pred_lt_0 (P : ℝ → ℝ → Prop) (hP : round_pred_monotone P)
    (hP0 : P 0 0) (x f : ℝ) (hxf : P x f) (hf : f < 0) : x < 0 := by
  by_contra hx
  exact absurd (hP 0 x 0 f hP0 hxf (not_lt.mp hx)) (not_le.mpr hf)

/-! ### Transport along locally equivalent formats -/

/-- Coq `Round_pred.Rnd_DN_pt_equiv_format`. -/
theorem Rnd_DN_pt_equiv_format (F1 F2 : ℝ → Prop) (a b : ℝ) (ha : F1 a)
    (hF : ∀ x, a ≤ x ∧ x ≤ b → (F1 x ↔ F2 x)) (x f : ℝ) (hx : a ≤ x ∧ x ≤ b)
    (h : Rnd_DN_pt F1 x f) : Rnd_DN_pt F2 x f := by
  obtain ⟨h1, h2, h3⟩ := h
  have haf : a ≤ f := h3 a ha hx.1
  refine ⟨(hF f ⟨haf, le_trans h2 hx.2⟩).mp h1, h2, ?_⟩
  intro k hk hl
  rcases lt_or_ge k a with hka | hka
  · exact le_trans hka.le haf
  · exact h3 k ((hF k ⟨hka, le_trans hl hx.2⟩).mpr hk) hl

/-- Coq `Round_pred.Rnd_UP_pt_equiv_format`. -/
theorem Rnd_UP_pt_equiv_format (F1 F2 : ℝ → Prop) (a b : ℝ) (hb : F1 b)
    (hF : ∀ x, a ≤ x ∧ x ≤ b → (F1 x ↔ F2 x)) (x f : ℝ) (hx : a ≤ x ∧ x ≤ b)
    (h : Rnd_UP_pt F1 x f) : Rnd_UP_pt F2 x f := by
  obtain ⟨h1, h2, h3⟩ := h
  have hfb : f ≤ b := h3 b hb hx.2
  refine ⟨(hF f ⟨le_trans hx.1 h2, hfb⟩).mp h1, h2, ?_⟩
  intro k hk hl
  rcases le_or_gt k b with hkb | hkb
  · exact h3 k ((hF k ⟨le_trans hx.1 hl, hkb⟩).mpr hk) hl
  · exact le_trans hfb hkb.le

/-! ### Existence of rounded values from `satisfies_any` -/

/-- Coq `Round_pred.satisfies_any_imp_DN`. -/
theorem satisfies_any_imp_DN (F : ℝ → Prop) (h : satisfies_any F) :
    round_pred (Rnd_DN_pt F) :=
  ⟨h.any_DN, Rnd_DN_pt_monotone F⟩

/-- Coq `Round_pred.satisfies_any_imp_UP`. -/
theorem satisfies_any_imp_UP (F : ℝ → Prop) (h : satisfies_any F) :
    round_pred (Rnd_UP_pt F) := by
  refine ⟨fun x => ?_, Rnd_UP_pt_monotone F⟩
  obtain ⟨f, hf⟩ := h.any_DN (-x)
  refine ⟨-f, ?_⟩
  have := Rnd_UP_pt_opp F h.any_opp (-x) f hf
  rwa [neg_neg] at this

/-- Coq `Round_pred.satisfies_any_imp_ZR`. -/
theorem satisfies_any_imp_ZR (F : ℝ → Prop) (h : satisfies_any F) :
    round_pred (Rnd_ZR_pt F) := by
  refine ⟨fun x => ?_, Rnd_ZR_pt_monotone F h.any_0⟩
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨f, hf⟩ := (satisfies_any_imp_DN F h).1 x
    refine ⟨f, fun _ => hf, fun hx' => ?_⟩
    have hx0 : x = 0 := le_antisymm hx' hx
    subst hx0
    rw [Rnd_DN_pt_idempotent F 0 f hf h.any_0]
    exact Rnd_UP_pt_refl F 0 h.any_0
  · obtain ⟨f, hf⟩ := (satisfies_any_imp_UP F h).1 x
    exact ⟨f, fun hx' => absurd (lt_of_lt_of_le hx hx') (lt_irrefl x), fun _ => hf⟩

/-- Coq `Round_pred.NG_existence_prop`. -/
def NG_existence_prop (F : ℝ → Prop) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ x d u, ¬F x → Rnd_DN_pt F x d → Rnd_UP_pt F x u → P x u ∨ P x d

/-- Coq `Round_pred.satisfies_any_imp_NG`. -/
theorem satisfies_any_imp_NG (F : ℝ → Prop) (P : ℝ → ℝ → Prop)
    (hany : satisfies_any F) (hP : NG_existence_prop F P) :
    round_pred_total (Rnd_NG_pt F P) := by
  intro x
  obtain ⟨d, hd⟩ := (satisfies_any_imp_DN F hany).1 x
  obtain ⟨u, hu⟩ := (satisfies_any_imp_UP F hany).1 x
  have hdx : d ≤ x := hd.2.1
  have hxu : x ≤ u := hu.2.1
  have hNu : u - x ≤ x - d → Rnd_N_pt F x u := Rnd_N_pt_UP F x d u hd hu
  have hNd : x - d ≤ u - x → Rnd_N_pt F x d := Rnd_N_pt_DN F x d u hd hu
  rcases lt_trichotomy (u - x) (x - d) with H | H | H
  · -- |u - x| < |d - x|
    refine ⟨u, hNu H.le, Or.inr fun f hf => ?_⟩
    rcases Rnd_N_pt_DN_or_UP_eq F x d u f hd hu hf with K | K
    · exfalso
      have := hf.2 u hu.1
      rw [K, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at this
      linarith
    · exact K
  · -- |u - x| = |d - x|
    by_cases He : x = d
    · have hFx : F x := by rw [He]; exact hd.1
      exact ⟨x, Rnd_N_pt_refl F x hFx,
        Or.inr fun f hf => Rnd_N_pt_idempotent F x f hf hFx⟩
    · have hFx : ¬F x := fun hFx => He (Rnd_DN_pt_idempotent F x d hd hFx).symm
      rcases hP x d u hFx hd hu with H' | H'
      · exact ⟨u, hNu H.le, Or.inl H'⟩
      · exact ⟨d, hNd H.symm.le, Or.inl H'⟩
  · -- |u - x| > |d - x|
    refine ⟨d, hNd H.le, Or.inr fun f hf => ?_⟩
    rcases Rnd_N_pt_DN_or_UP_eq F x d u f hd hu hf with K | K
    · exact K
    · exfalso
      have := hf.2 d hd.1
      rw [K, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at this
      linarith

/-- Coq `Round_pred.satisfies_any_imp_NA`. -/
theorem satisfies_any_imp_NA (F : ℝ → Prop) (hany : satisfies_any F) :
    round_pred (Rnd_NA_pt F) := by
  refine ⟨fun x => ?_, Rnd_NA_pt_monotone F hany.any_0⟩
  have H : round_pred_total (Rnd_NG_pt F (fun a b => |a| ≤ |b|)) := by
    apply satisfies_any_imp_NG F _ hany
    intro x d u _ hd hu
    rcases le_or_gt 0 x with hx | hx
    · left
      show |x| ≤ |u|
      rw [abs_of_nonneg hx, abs_of_nonneg (le_trans hx hu.2.1)]
      exact hu.2.1
    · right
      show |x| ≤ |d|
      rw [abs_of_neg hx, abs_of_nonpos (le_trans hd.2.1 hx.le)]
      linarith [hd.2.1]
  obtain ⟨f, hf⟩ := H x
  exact ⟨f, (Rnd_NA_NG_pt F hany.any_0 x f).mpr hf⟩

/-- Coq `Round_pred.satisfies_any_imp_N0`. -/
theorem satisfies_any_imp_N0 (F : ℝ → Prop) (hF0 : F 0) (hany : satisfies_any F) :
    round_pred (Rnd_N0_pt F) := by
  refine ⟨fun x => ?_, Rnd_N0_pt_monotone F hF0⟩
  have H : round_pred_total (Rnd_NG_pt F (fun a b => |b| ≤ |a|)) := by
    apply satisfies_any_imp_NG F _ hany
    intro x d u _ hd hu
    rcases le_or_gt 0 x with hx | hx
    · right
      show |d| ≤ |x|
      rw [abs_of_nonneg hx, abs_of_nonneg (hd.2.2 0 hF0 hx)]
      exact hd.2.1
    · left
      show |u| ≤ |x|
      rw [abs_of_neg hx, abs_of_nonpos (hu.2.2 0 hF0 hx.le)]
      linarith [hu.2.1]
  obtain ⟨f, hf⟩ := H x
  exact ⟨f, (Rnd_N0_NG_pt F hF0 x f).mpr hf⟩

end Round_pred_appendix

end

end LCC.Flocq
