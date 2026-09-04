/-
  LCC — Lean C Compiler
  Port of Flocq `Prop/Round_odd.v` (Flocq 4.2.2): rounding to odd
  (`Zrnd_odd`), its rounding predicate `Rnd_odd_pt`, and the double-rounding
  theorem `round_N_odd`: rounding to odd in a format with (at least) two more
  digits and then to nearest is the same as rounding to nearest directly.
  This is what CompCert's `IEEE754_extra.BofZ_round_odd` (hence
  `Float.of_longu`/`Float32.of_long*`) rests on.

  Source of truth: /home/degen2/lcc/flocq/Prop/Round_odd.v (line numbers in
  the doc comments refer to that file).

  Conventions (see docs/progress/Flocq-Reals-substrate.md and
  docs/progress/Flocq-Ulp-RoundNE.md):
  - Coq section variables (`beta`, `fexp`, `fexpe`, `choice`, `x`, `d`, `u`)
    and section hypotheses (`Even_beta`, `fexpe_fexp`, `Hd`, `Cd`, `Hu`,
    `Cu`, `xPos`) are explicit arguments of every lemma that needs them;
    the Coq classes are Lean instance-implicits.
  - Parity is arithmetic: Coq `Z.even m = true` is `m % 2 = 0`, `Z.even m =
    false` is `m % 2 = 1`, `Z.even (radix_val beta) = true` is
    `beta.val % 2 = 0` (all `omega`-native).
  - Coq's `let m := ((F2R d + F2R u) / 2)%R` (section `Odd_prop_aux`) is
    inlined into the statements.
  - `Zrnd_odd` decides `x = IZR (Zfloor x)` with Lean's classical `if`
    (Coq: `Req_EM_T`); the unfolding helpers `Zrnd_odd_int`/`Zrnd_odd_even`/
    `Zrnd_odd_odd` are the only places that look inside it.
-/

import LCC.Flocq.Reals.Round_NE

namespace LCC.Flocq

noncomputable section

/-! ## Rounding to odd on the integers — Round_odd.v:26–160 -/

/-- Coq `Round_odd.Zrnd_odd` (Round_odd.v:26): round to an integer; a
    non-integer is rounded to whichever of its floor/ceiling is odd. -/
def Zrnd_odd (x : ℝ) : Int :=
  if x = ((Zfloor x : Int) : ℝ) then Zfloor x
  else if Zfloor x % 2 = 0 then Zceil x else Zfloor x

/-- Unfolding helper (Coq: the `left` branch of `Req_EM_T`). -/
theorem Zrnd_odd_int {x : ℝ} (h : x = ((Zfloor x : Int) : ℝ)) :
    Zrnd_odd x = Zfloor x := by
  unfold Zrnd_odd
  rw [if_pos h]

/-- Unfolding helper (Coq: `right` branch, `Z.even (Zfloor x) = true`). -/
theorem Zrnd_odd_even {x : ℝ} (h : x ≠ ((Zfloor x : Int) : ℝ))
    (he : Zfloor x % 2 = 0) : Zrnd_odd x = Zceil x := by
  unfold Zrnd_odd
  rw [if_neg h, if_pos he]

/-- Unfolding helper (Coq: `right` branch, `Z.even (Zfloor x) = false`). -/
theorem Zrnd_odd_odd {x : ℝ} (h : x ≠ ((Zfloor x : Int) : ℝ))
    (ho : Zfloor x % 2 ≠ 0) : Zrnd_odd x = Zfloor x := by
  unfold Zrnd_odd
  rw [if_neg h, if_neg ho]

/-- Helper (Coq inlines it): `Zrnd_odd x` is the floor or the ceiling. -/
theorem Zrnd_odd_DN_or_UP (x : ℝ) :
    Zrnd_odd x = Zfloor x ∨ Zrnd_odd x = Zceil x := by
  unfold Zrnd_odd
  split_ifs <;> simp

/-- Coq `Round_odd.valid_rnd_odd` (Round_odd.v:35). -/
instance valid_rnd_odd : Valid_rnd Zrnd_odd where
  Zrnd_le x y hxy := by
    have hfl : Zfloor x ≤ Zfloor y := Zfloor_le hxy
    have hy_ge : Zfloor y ≤ Zrnd_odd y := by
      rcases Zrnd_odd_DN_or_UP y with h | h <;> rw [h]
      exact Int.floor_le_ceil y
    by_cases hx : x = ((Zfloor x : Int) : ℝ)
    · rw [Zrnd_odd_int hx]
      omega
    · by_cases hxe : Zfloor x % 2 = 0
      · rw [Zrnd_odd_even hx hxe]
        have hcx : Zceil x = Zfloor x + 1 := Zceil_floor_neq (Ne.symm hx)
        by_cases hy : y = ((Zfloor y : Int) : ℝ)
        · rw [Zrnd_odd_int hy]
          apply Zceil_glb
          rw [← hy]
          exact hxy
        · by_cases hye : Zfloor y % 2 = 0
          · rw [Zrnd_odd_even hy hye]
            exact Zceil_le hxy
          · rw [Zrnd_odd_odd hy hye]
            omega
      · rw [Zrnd_odd_odd hx hxe]
        omega
  Zrnd_IZR n := by
    have h : ((n : Int) : ℝ) = ((Zfloor ((n : Int) : ℝ) : Int) : ℝ) := by
      rw [Zfloor_IZR]
    rw [Zrnd_odd_int h, Zfloor_IZR]

/-- Coq `Round_odd.Zrnd_odd_Zodd` (Round_odd.v:86): a non-integer rounds to
    an odd integer. -/
theorem Zrnd_odd_Zodd (x : ℝ) (hx : x ≠ ((Zfloor x : Int) : ℝ)) :
    Zrnd_odd x % 2 = 1 := by
  by_cases he : Zfloor x % 2 = 0
  · rw [Zrnd_odd_even hx he, Zceil_floor_neq (Ne.symm hx)]
    omega
  · rw [Zrnd_odd_odd hx he]
    omega

/-- Coq `Round_odd.Zfloor_plus` (Round_odd.v:103).  Mathlib:
    `Int.floor_intCast_add`. -/
theorem Zfloor_plus (n : Int) (y : ℝ) : Zfloor ((n : ℝ) + y) = n + Zfloor y :=
  Int.floor_intCast_add n y

/-- Coq `Round_odd.Zceil_plus` (Round_odd.v:120).  Mathlib:
    `Int.ceil_intCast_add`. -/
theorem Zceil_plus (n : Int) (y : ℝ) : Zceil ((n : ℝ) + y) = n + Zceil y :=
  Int.ceil_intCast_add n y

/-- Coq `Round_odd.Zeven_abs` (Round_odd.v:130), stated with `% 2`. -/
theorem Zeven_abs (z : Int) : |z| % 2 = z % 2 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    omega

/-- Helper (Coq inlines it in `round_odd_opp`): `Zrnd_odd` is odd. -/
theorem Zrnd_odd_opp (r : ℝ) : Zrnd_odd (-r) = -(Zrnd_odd r) := by
  have hfn : Zfloor (-r) = -(Zceil r) := Int.floor_neg
  have hcn : Zceil (-r) = -(Zfloor r) := Int.ceil_neg
  by_cases h : r = ((Zfloor r : Int) : ℝ)
  · obtain ⟨n, hn⟩ : ∃ n : Int, r = (n : ℝ) := ⟨_, h⟩
    subst hn
    have h1 : ((n : Int) : ℝ) = ((Zfloor ((n : Int) : ℝ) : Int) : ℝ) := by
      rw [Zfloor_IZR]
    have h2 : -((n : Int) : ℝ) = ((Zfloor (-((n : Int) : ℝ)) : Int) : ℝ) := by
      rw [hfn, Zceil_IZR]
      push_cast
      ring
    rw [Zrnd_odd_int h1, Zrnd_odd_int h2, hfn, Zceil_IZR, Zfloor_IZR]
  · have hc : Zceil r = Zfloor r + 1 := Zceil_floor_neq (Ne.symm h)
    have h' : -r ≠ ((Zfloor (-r) : Int) : ℝ) := by
      intro heq
      rw [hfn, hc] at heq
      push_cast at heq
      have := Zfloor_ub r
      linarith
    unfold Zrnd_odd
    rw [if_neg h, if_neg h', hfn, hcn, hc]
    by_cases he : Zfloor r % 2 = 0
    · rw [if_pos he, if_neg (by omega)]
    · rw [if_neg he, if_pos (by omega)]

/-- Coq `Round_odd.Zrnd_odd_plus` (Round_odd.v:141): adding an even integer
    commutes with rounding to odd. -/
theorem Zrnd_odd_plus (x y : ℝ) (hx : x = ((Zfloor x : Int) : ℝ))
    (he : Zfloor x % 2 = 0) :
    ((Zrnd_odd (x + y) : Int) : ℝ) = x + ((Zrnd_odd y : Int) : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n : Int, x = (n : ℝ) := ⟨_, hx⟩
  subst hn
  rw [Zfloor_IZR] at he
  have hfl : Zfloor ((n : ℝ) + y) = n + Zfloor y := Zfloor_plus n y
  by_cases hy : y = ((Zfloor y : Int) : ℝ)
  · have hxy : (n : ℝ) + y = ((Zfloor ((n : ℝ) + y) : Int) : ℝ) := by
      rw [hfl]
      push_cast
      rw [← hy]
    rw [Zrnd_odd_int hxy, Zrnd_odd_int hy, hfl]
    push_cast
    ring
  · have hxy : (n : ℝ) + y ≠ ((Zfloor ((n : ℝ) + y) : Int) : ℝ) := by
      intro heq
      apply hy
      rw [hfl] at heq
      push_cast at heq
      linarith
    by_cases hye : Zfloor y % 2 = 0
    · rw [Zrnd_odd_even hxy (by rw [hfl]; omega), Zrnd_odd_even hy hye, Zceil_plus]
      push_cast
      ring
    · rw [Zrnd_odd_odd hxy (by rw [hfl]; omega), Zrnd_odd_odd hy hye, hfl]
      push_cast
      ring

/-! ## Rounding to odd in a generic format — Round_odd.v:163–486
    (Coq section `Fcore_rnd_odd`) -/

section Fcore_rnd_odd

variable (beta : Radix) (fexp : Int → Int)

/-- Coq `Round_odd.Rnd_odd_pt` (Round_odd.v:180): `f` is `x` itself when
    representable, otherwise the DN or UP point *with an odd canonical
    mantissa*. -/
def Rnd_odd_pt (x f : ℝ) : Prop :=
  generic_format beta fexp f ∧
    (f = x ∨
      ((Rnd_DN_pt (generic_format beta fexp) x f ∨
          Rnd_UP_pt (generic_format beta fexp) x f) ∧
        ∃ g : FlocqFloat beta, f = F2R g ∧ canonical beta fexp g ∧ g.Fnum % 2 = 1))

/-- Coq `Round_odd.Rnd_odd` (Round_odd.v:185). -/
def Rnd_odd (rnd : ℝ → ℝ) : Prop := ∀ x : ℝ, Rnd_odd_pt beta fexp x (rnd x)

/-- Coq `Round_odd.Rnd_odd_pt_opp_inv` (Round_odd.v:188). -/
theorem Rnd_odd_pt_opp_inv (x f : ℝ) (h : Rnd_odd_pt beta fexp (-x) (-f)) :
    Rnd_odd_pt beta fexp x f := by
  obtain ⟨H1, H2⟩ := h
  refine ⟨by rw [← neg_neg f]; exact generic_format_opp beta fexp _ H1, ?_⟩
  rcases H2 with H | ⟨H2, ⟨gm, ge⟩, Hg1, Hg2, Hg3⟩
  · left
    linarith
  · right
    refine ⟨?_, ⟨⟨-gm, ge⟩, ?_, canonical_opp beta fexp gm ge Hg2, ?_⟩⟩
    · rcases H2 with H | H
      · right
        rw [← neg_neg f, ← neg_neg x]
        exact Rnd_UP_pt_opp _ (generic_format_opp beta fexp) _ _ H
      · left
        rw [← neg_neg f, ← neg_neg x]
        exact Rnd_DN_pt_opp _ (generic_format_opp beta fexp) _ _ H
    · rw [F2R_Zopp, ← Hg1]
      ring
    · simp only at Hg3 ⊢
      omega

/-- Coq `Round_odd.round_odd_opp` (Round_odd.v:234). -/
theorem round_odd_opp (x : ℝ) :
    round beta fexp Zrnd_odd (-x) = -(round beta fexp Zrnd_odd x) := by
  rw [round_opp]
  congr 1
  apply round_ext
  intro r
  unfold Zrnd_opp
  rw [Zrnd_odd_opp]
  ring

/-- Coq `Round_odd.round_odd_pt` (Round_odd.v:282): the executable rounding
    to odd realizes `Rnd_odd_pt`. -/
theorem round_odd_pt [Valid_exp fexp] [Exists_NE beta fexp] (x : ℝ) :
    Rnd_odd_pt beta fexp x (round beta fexp Zrnd_odd x) := by
  have Hpos : ∀ x : ℝ, 0 < x → Rnd_odd_pt beta fexp x (round beta fexp Zrnd_odd x) := by
    intro x hx
    have Ho : generic_format beta fexp (round beta fexp Zrnd_odd x) :=
      generic_format_round beta fexp Zrnd_odd x
    refine ⟨Ho, ?_⟩
    by_cases hox : round beta fexp Zrnd_odd x = x
    · exact Or.inl hox
    right
    have hsm_pos : 0 ≤ scaled_mantissa beta fexp x :=
      mul_nonneg hx.le (bpow_ge_0 beta _)
    -- the scaled mantissa is not an integer, else `x` would be representable
    have hni : scaled_mantissa beta fexp x ≠
        ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) := by
      intro T
      apply hox
      apply round_generic
      show x = F2R (⟨Ztrunc (scaled_mantissa beta fexp x), cexp beta fexp x⟩ : FlocqFloat beta)
      unfold F2R
      simp only
      rw [Ztrunc_floor hsm_pos, ← T]
      exact (scaled_mantissa_mult_bpow beta fexp x).symm
    have hfx : ¬ generic_format beta fexp x := fun hf =>
      hox (round_generic beta fexp Zrnd_odd x hf)
    have hd0 : 0 ≤ round beta fexp Zfloor x :=
      round_ge_generic beta fexp Zfloor 0 x (generic_format_0 beta fexp) hx.le
    -- a canonical float for the DN point whose mantissa is `Zfloor sm`
    obtain ⟨xd, hxd1, hxd2, hxd3⟩ : ∃ xd : FlocqFloat beta,
        canonical beta fexp xd ∧ F2R xd = round beta fexp Zfloor x ∧
          xd.Fnum = Zfloor (scaled_mantissa beta fexp x) := by
      rcases hd0.lt_or_eq with hlt | heq
      · refine ⟨⟨Zfloor (scaled_mantissa beta fexp x), cexp beta fexp x⟩, ?_, rfl, rfl⟩
        unfold canonical
        simp only
        exact (cexp_DN beta fexp x hlt).symm
      · refine ⟨⟨0, fexp (mag beta 0)⟩, canonical_0 beta fexp, ?_, ?_⟩
        · rw [F2R_0, heq]
        · simp only
          exact (eq_0_F2R beta _ _ heq.symm).symm
    by_cases he : Zfloor (scaled_mantissa beta fexp x) % 2 = 0
    · -- rounds up: the UP point has the flipped (odd) parity
      have hoU : round beta fexp Zrnd_odd x = round beta fexp Zceil x := by
        unfold round
        rw [Zrnd_odd_even hni he]
      obtain ⟨g, hg1, hg2⟩ := canonical_generic_format beta fexp _
        (generic_format_round beta fexp Zceil x)
      refine ⟨Or.inr (by rw [hoU]; exact round_UP_pt beta fexp x), g, by rw [hoU]; exact hg1, hg2, ?_⟩
      have hpar := DN_UP_parity_generic beta fexp x xd g hfx hxd1 hg2 hxd2 hg1.symm
      omega
    · -- rounds down: the DN mantissa itself is odd
      have hoD : round beta fexp Zrnd_odd x = round beta fexp Zfloor x := by
        unfold round
        rw [Zrnd_odd_odd hni he]
      refine ⟨Or.inl (by rw [hoD]; exact round_DN_pt beta fexp x), xd, by rw [hoD, hxd2], hxd1, ?_⟩
      omega
  rcases lt_trichotomy 0 x with hx | hx | hx
  · exact Hpos x hx
  · rw [← hx, round_0]
    exact ⟨generic_format_0 beta fexp, Or.inl rfl⟩
  · apply Rnd_odd_pt_opp_inv
    rw [← round_odd_opp]
    exact Hpos (-x) (by linarith)

/-- Coq `Round_odd.Rnd_odd_pt_unique` (Round_odd.v:416). -/
theorem Rnd_odd_pt_unique [Valid_exp fexp] [Exists_NE beta fexp] (x f1 f2 : ℝ)
    (h1 : Rnd_odd_pt beta fexp x f1) (h2 : Rnd_odd_pt beta fexp x f2) : f1 = f2 := by
  obtain ⟨Ff1, H1⟩ := h1
  obtain ⟨Ff2, H2⟩ := h2
  by_cases L : generic_format beta fexp x
  · have e1 : f1 = x := by
      rcases H1 with H | ⟨J, _⟩
      · exact H
      · rcases J with J | J
        · exact Rnd_DN_pt_idempotent _ x f1 J L
        · exact Rnd_UP_pt_idempotent _ x f1 J L
    have e2 : f2 = x := by
      rcases H2 with H | ⟨J, _⟩
      · exact H
      · rcases J with J | J
        · exact Rnd_DN_pt_idempotent _ x f2 J L
        · exact Rnd_UP_pt_idempotent _ x f2 J L
    rw [e1, e2]
  · rcases H1 with H1 | ⟨H1, ff, K1, K2, K3⟩
    · exact absurd (by rw [← H1]; exact Ff1) L
    rcases H2 with H2 | ⟨H2, gg, L1, L2, L3⟩
    · exact absurd (by rw [← H2]; exact Ff2) L
    rcases H1 with H1 | H1 <;> rcases H2 with H2 | H2
    · exact Rnd_DN_pt_unique _ x f1 f2 H1 H2
    · exfalso
      have hd : F2R ff = round beta fexp Zfloor x := by
        rw [← K1]
        exact Rnd_DN_pt_unique _ x f1 _ H1 (round_DN_pt beta fexp x)
      have hu : F2R gg = round beta fexp Zceil x := by
        rw [← L1]
        exact Rnd_UP_pt_unique _ x f2 _ H2 (round_UP_pt beta fexp x)
      have := DN_UP_parity_generic beta fexp x ff gg L K2 L2 hd hu
      omega
    · exfalso
      have hd : F2R gg = round beta fexp Zfloor x := by
        rw [← L1]
        exact Rnd_DN_pt_unique _ x f2 _ H2 (round_DN_pt beta fexp x)
      have hu : F2R ff = round beta fexp Zceil x := by
        rw [← K1]
        exact Rnd_UP_pt_unique _ x f1 _ H1 (round_UP_pt beta fexp x)
      have := DN_UP_parity_generic beta fexp x gg ff L L2 K2 hd hu
      omega
    · exact Rnd_UP_pt_unique _ x f1 f2 H1 H2

/-- Coq `Round_odd.Rnd_odd_pt_monotone` (Round_odd.v:472). -/
theorem Rnd_odd_pt_monotone [Valid_exp fexp] [Exists_NE beta fexp] :
    round_pred_monotone (Rnd_odd_pt beta fexp) := by
  intro x y f g H1 H2 Hxy
  rw [Rnd_odd_pt_unique beta fexp x f _ H1 (round_odd_pt beta fexp x),
      Rnd_odd_pt_unique beta fexp y g _ H2 (round_odd_pt beta fexp y)]
  exact round_le beta fexp Zrnd_odd x y Hxy

end Fcore_rnd_odd

/-! ## Double rounding: odd then nearest — Round_odd.v:488–1006
    (Coq section `Odd_prop_aux`).  Coq's section context is spelled out on
    every lemma: `Even_beta : beta.val % 2 = 0`, `fexpe_fexp : ∀ e, fexpe e ≤
    fexp e - 2`, `Hd`/`Cd`/`Hu`/`Cu` (the canonical DN/UP points of `x`) and
    `xPos : 0 < x`; the midpoint `m` is written `(F2R d + F2R u) / 2`. -/

section Odd_prop_aux

variable (beta : Radix) (fexp fexpe : Int → Int)

/-- Coq `Round_odd.generic_format_fexpe_fexp` (Round_odd.v:508). -/
theorem generic_format_fexpe_fexp (fexpe_fexp : ∀ e, fexpe e ≤ fexp e - 2) (x : ℝ)
    (hx : generic_format beta fexp x) : generic_format beta fexpe x :=
  generic_inclusion_mag beta fexp fexpe x (fun _ => by have := fexpe_fexp (mag beta x); omega) hx

/-- Coq `Round_odd.exists_even_fexp_lt` (Round_odd.v:519): a float whose
    exponent is above the canonical one can be re-normalized to a canonical
    float with an even mantissa (the radix being even). -/
theorem exists_even_fexp_lt (Even_beta : beta.val % 2 = 0) (c : Int → Int) (x : ℝ)
    (h : ∃ f : FlocqFloat beta, F2R f = x ∧ c (mag beta x) < f.Fexp) :
    ∃ f : FlocqFloat beta, F2R f = x ∧ canonical beta c f ∧ f.Fnum % 2 = 0 := by
  obtain ⟨⟨gm, ge⟩, hg1, hg2⟩ := h
  simp only at hg2
  have hF : F2R (⟨gm * Zpower beta.val (ge - c (mag beta x)), c (mag beta x)⟩ :
      FlocqFloat beta) = x := by
    rw [← F2R_change_exp beta (c (mag beta x)) gm ge hg2.le]
    exact hg1
  refine ⟨_, hF, ?_, ?_⟩
  · unfold canonical
    simp only
    rw [hF]
    rfl
  · simp only
    have hp := Zeven_Zpower beta.val (ge - c (mag beta x)) (by omega) Even_beta
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hp) _)

variable (x : ℝ) (d u : FlocqFloat beta)

/-- Coq `Round_odd.d_eq` (Round_odd.v:566). -/
theorem d_eq [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d)) :
    F2R d = round beta fexp Zfloor x :=
  Rnd_DN_pt_unique _ x _ _ Hd (round_DN_pt beta fexp x)

/-- Coq `Round_odd.u_eq` (Round_odd.v:573). -/
theorem u_eq [Valid_exp fexp] (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) :
    F2R u = round beta fexp Zceil x :=
  Rnd_UP_pt_unique _ x _ _ Hu (round_UP_pt beta fexp x)

/-- Coq `Round_odd.d_ge_0` (Round_odd.v:580). -/
theorem d_ge_0 (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d)) (xPos : 0 < x) :
    0 ≤ F2R d :=
  Hd.2.2 0 (generic_format_0 beta fexp) xPos.le

/-- Coq `Round_odd.mag_d` (Round_odd.v:589). -/
theorem mag_d [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Y : 0 < F2R d) : mag beta (F2R d) = mag beta x := by
  rw [d_eq beta fexp x d Hd]
  apply mag_DN
  rw [← d_eq beta fexp x d Hd]
  exact Y

/-- Coq `Round_odd.Fexp_d` (Round_odd.v:598). -/
theorem Fexp_d [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Cd : canonical beta fexp d) (Y : 0 < F2R d) : d.Fexp = fexp (mag beta x) := by
  rw [Cd]
  show fexp (mag beta (F2R d)) = _
  rw [mag_d beta fexp x d Hd Y]

/-- Coq `Round_odd.format_bpow_x` (Round_odd.v:606). -/
theorem format_bpow_x [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Y : 0 < F2R d) : generic_format beta fexp (bpow beta (mag beta x)) := by
  apply generic_format_bpow
  apply (Valid_exp.valid_exp (fexp := fexp) (mag beta x)).1
  rw [← mag_d beta fexp x d Hd Y]
  exact mag_generic_gt beta fexp (F2R d) Y.ne' Hd.1

/-- Coq `Round_odd.format_bpow_d` (Round_odd.v:621). -/
theorem format_bpow_d [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Y : 0 < F2R d) : generic_format beta fexp (bpow beta (mag beta (F2R d))) := by
  apply generic_format_bpow
  apply (Valid_exp.valid_exp (fexp := fexp) (mag beta (F2R d))).1
  exact mag_generic_gt beta fexp (F2R d) Y.ne' Hd.1

/-- Coq `Round_odd.d_le_m` (Round_odd.v:631). -/
theorem d_le_m (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) :
    F2R d ≤ (F2R d + F2R u) / 2 := by
  have := Hd.2.1
  have := Hu.2.1
  linarith

/-- Coq `Round_odd.m_le_u` (Round_odd.v:641). -/
theorem m_le_u (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) :
    (F2R d + F2R u) / 2 ≤ F2R u := by
  have := Hd.2.1
  have := Hu.2.1
  linarith

/-- Coq `Round_odd.mag_m` (Round_odd.v:651): the midpoint has the magnitude
    of the DN point when the latter is positive. -/
theorem mag_m [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (xPos : 0 < x)
    (Y : 0 < F2R d) : mag beta ((F2R d + F2R u) / 2) = mag beta (F2R d) := by
  apply mag_unique_pos
  constructor
  · have h1 := bpow_mag_le beta (F2R d) Y.ne'
    rw [abs_of_pos Y] at h1
    exact le_trans h1 (d_le_m beta fexp x d u Hd Hu)
  · have hB : generic_format beta fexp (bpow beta (mag beta (F2R d))) :=
      format_bpow_d beta fexp x d Hd Y
    have hu : F2R u ≤ bpow beta (mag beta (F2R d)) := by
      rw [u_eq beta fexp x u Hu]
      apply round_le_generic beta fexp Zceil x _ hB
      rw [mag_d beta fexp x d Hd Y]
      have := bpow_mag_gt beta x
      rw [abs_of_pos xPos] at this
      exact this.le
    rcases lt_or_eq_of_le (m_le_u beta fexp x d u Hd Hu) with h | h
    · exact lt_of_lt_of_le h hu
    · have hdu : F2R d = F2R u := by linarith
      rw [h, ← hdu]
      have := bpow_mag_gt beta (F2R d)
      rwa [abs_of_pos Y] at this

/-- Coq `Round_odd.mag_m_0` (Round_odd.v:700): when the DN point is zero,
    the midpoint sits one binade below the UP point. -/
theorem mag_m_0 [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (xPos : 0 < x)
    (Y : 0 = F2R d) : mag beta ((F2R d + F2R u) / 2) = mag beta (F2R u) - 1 := by
  have hx := mag_bounds_pos beta x xPos
  have he : mag beta x ≤ fexp (mag beta x) :=
    exp_small_round_0_pos beta fexp Zfloor x (mag beta x) hx
      (by rw [← d_eq beta fexp x d Hd, ← Y])
  have hu : F2R u = bpow beta (fexp (mag beta x)) := by
    rw [u_eq beta fexp x u Hu]
    exact round_UP_small_pos beta fexp x (mag beta x) hx he
  have hm : (F2R d + F2R u) / 2 = bpow beta (fexp (mag beta x)) / 2 := by
    rw [← Y, hu]
    ring
  rw [hm, hu, mag_bpow, show fexp (mag beta x) + 1 - 1 = fexp (mag beta x) by ring]
  apply mag_unique_pos
  have h1 : bpow beta (fexp (mag beta x)) =
      (beta.val : ℝ) * bpow beta (fexp (mag beta x) - 1) := by
    rw [← bpow_plus_1]
    congr 1
    ring
  have hb : (2 : ℝ) ≤ (beta.val : ℝ) := by exact_mod_cast beta.prop
  have hpos := bpow_gt_0 beta (fexp (mag beta x) - 1)
  constructor
  · rw [h1]
    nlinarith
  · exact half_lt_self (bpow_gt_0 beta _)

/-- Coq `Round_odd.u'_eq` (Round_odd.v:744): the UP point can be written
    with the exponent of the DN point. -/
theorem u'_eq [Valid_exp fexp] (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Cd : canonical beta fexp d) (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u))
    (Y : 0 < F2R d) :
    ∃ f : FlocqFloat beta, F2R f = F2R u ∧ f.Fexp = d.Fexp := by
  refine ⟨⟨Zceil (scaled_mantissa beta fexp x), cexp beta fexp x⟩, ?_, ?_⟩
  · rw [u_eq beta fexp x u Hu]
    rfl
  · simp only
    rw [Fexp_d beta fexp x d Hd Cd Y]
    rfl

/-- Coq `Round_odd.m_eq` (Round_odd.v:753): the midpoint as a float with
    exponent `fexp (mag x) - 1` (the radix being even). -/
theorem m_eq [Valid_exp fexp] (Even_beta : beta.val % 2 = 0)
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Cd : canonical beta fexp d) (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u))
    (Y : 0 < F2R d) :
    ∃ f : FlocqFloat beta, F2R f = (F2R d + F2R u) / 2 ∧ f.Fexp = fexp (mag beta x) - 1 := by
  obtain ⟨b, hb⟩ : ∃ b : Int, beta.val = 2 * b := ⟨beta.val / 2, by omega⟩
  have hE := Fexp_d beta fexp x d Hd Cd Y
  obtain ⟨⟨mu, eu⟩, hu1, hu2⟩ := u'_eq beta fexp x d u Hd Cd Hu Y
  obtain ⟨md, ed⟩ := d
  simp only at hE hu2
  refine ⟨⟨(md + mu) * b, ed - 1⟩, ?_, by simp only; rw [hE]⟩
  rw [← hu1]
  show (((md + mu) * b : Int) : ℝ) * bpow beta (ed - 1) =
    ((md : ℝ) * bpow beta ed + (mu : ℝ) * bpow beta eu) / 2
  have h1 : bpow beta ed = (beta.val : ℝ) * bpow beta (ed - 1) := by
    rw [← bpow_plus_1]
    congr 1
    ring
  rw [hu2, h1, hb]
  push_cast
  ring

/-- Coq `Round_odd.m_eq_0` (Round_odd.v:785): same when the DN point is
    zero, with exponent `fexp (mag u) - 1`. -/
theorem m_eq_0 (Even_beta : beta.val % 2 = 0) (Cu : canonical beta fexp u)
    (Y : 0 = F2R d) :
    ∃ f : FlocqFloat beta,
      F2R f = (F2R d + F2R u) / 2 ∧ f.Fexp = fexp (mag beta (F2R u)) - 1 := by
  obtain ⟨b, hb⟩ : ∃ b : Int, beta.val = 2 * b := ⟨beta.val / 2, by omega⟩
  have hE : u.Fexp = fexp (mag beta (F2R u)) := Cu
  obtain ⟨mu, eu⟩ := u
  simp only at hE
  refine ⟨⟨mu * b, eu - 1⟩, ?_, by simp only; omega⟩
  rw [← Y]
  show ((mu * b : Int) : ℝ) * bpow beta (eu - 1) = (0 + (mu : ℝ) * bpow beta eu) / 2
  have h1 : bpow beta eu = (beta.val : ℝ) * bpow beta (eu - 1) := by
    rw [← bpow_plus_1]
    congr 1
    ring
  rw [h1, hb]
  push_cast
  ring

/-- Coq `Round_odd.fexp_m_eq_0` (Round_odd.v:807). -/
theorem fexp_m_eq_0 [Valid_exp fexp] [Exists_NE beta fexp] (Even_beta : beta.val % 2 = 0)
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (xPos : 0 < x)
    (Y : 0 = F2R d) :
    fexp (mag beta (F2R u) - 1) < fexp (mag beta (F2R u)) + 1 := by
  have hx := mag_bounds_pos beta x xPos
  have he : mag beta x ≤ fexp (mag beta x) :=
    exp_small_round_0_pos beta fexp Zfloor x (mag beta x) hx
      (by rw [← d_eq beta fexp x d Hd, ← Y])
  have hu : F2R u = bpow beta (fexp (mag beta x)) := by
    rw [u_eq beta fexp x u Hu]
    exact round_UP_small_pos beta fexp x (mag beta x) hx he
  rw [hu, mag_bpow, show fexp (mag beta x) + 1 - 1 = fexp (mag beta x) by ring]
  have hv := (Valid_exp.valid_exp (fexp := fexp) (mag beta x)).2 he
  have h1 : fexp (fexp (mag beta x)) = fexp (mag beta x) := hv.2 _ le_rfl
  rcases Exists_NE.exists_NE (beta := beta) (fexp := fexp) with V | V
  · omega
  · have := (V (mag beta x)).2 he
    omega

/-- Coq `Round_odd.Fm` (Round_odd.v:834): the midpoint is representable in
    the extended format `fexpe`. -/
theorem Fm [Valid_exp fexp] [Exists_NE beta fexp] (Even_beta : beta.val % 2 = 0)
    (fexpe_fexp : ∀ e, fexpe e ≤ fexp e - 2)
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d)) (Cd : canonical beta fexp d)
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (Cu : canonical beta fexp u)
    (xPos : 0 < x) :
    generic_format beta fexpe ((F2R d + F2R u) / 2) := by
  rcases (d_ge_0 beta fexp x d Hd xPos).lt_or_eq with Y | Y
  · obtain ⟨g, Hg1, Hg2⟩ := m_eq beta fexp x d u Even_beta Hd Cd Hu Y
    apply generic_format_F2R' beta fexpe _ g Hg1
    intro _
    show fexpe (mag beta _) ≤ g.Fexp
    rw [Hg2, mag_m beta fexp x d u Hd Hu xPos Y, mag_d beta fexp x d Hd Y]
    have := fexpe_fexp (mag beta x)
    omega
  · obtain ⟨g, Hg1, Hg2⟩ := m_eq_0 beta fexp d u Even_beta Cu Y
    apply generic_format_F2R' beta fexpe _ g Hg1
    intro _
    show fexpe (mag beta _) ≤ g.Fexp
    rw [Hg2, mag_m_0 beta fexp x d u Hd Hu xPos Y]
    have := fexpe_fexp (mag beta (F2R u) - 1)
    have := fexp_m_eq_0 beta fexp x d u Even_beta Hd Hu xPos Y
    omega

/-- Coq `Round_odd.Zm` (Round_odd.v:862): the midpoint has an even canonical
    mantissa in the extended format `fexpe`. -/
theorem Zm [Valid_exp fexp] [Exists_NE beta fexp] (Even_beta : beta.val % 2 = 0)
    (fexpe_fexp : ∀ e, fexpe e ≤ fexp e - 2)
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d)) (Cd : canonical beta fexp d)
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (Cu : canonical beta fexp u)
    (xPos : 0 < x) :
    ∃ g : FlocqFloat beta, F2R g = (F2R d + F2R u) / 2 ∧ canonical beta fexpe g ∧
      g.Fnum % 2 = 0 := by
  apply exists_even_fexp_lt beta Even_beta
  rcases (d_ge_0 beta fexp x d Hd xPos).lt_or_eq with Y | Y
  · obtain ⟨g, Hg1, Hg2⟩ := m_eq beta fexp x d u Even_beta Hd Cd Hu Y
    refine ⟨g, Hg1, ?_⟩
    rw [Hg2, mag_m beta fexp x d u Hd Hu xPos Y, mag_d beta fexp x d Hd Y]
    have := fexpe_fexp (mag beta x)
    omega
  · obtain ⟨g, Hg1, Hg2⟩ := m_eq_0 beta fexp d u Even_beta Cu Y
    refine ⟨g, Hg1, ?_⟩
    rw [Hg2, mag_m_0 beta fexp x d u Hd Hu xPos Y]
    have := fexpe_fexp (mag beta (F2R u) - 1)
    have := fexp_m_eq_0 beta fexp x d u Even_beta Hd Hu xPos Y
    omega

/-- Coq `Round_odd.DN_odd_d_aux` (Round_odd.v:889): `d` is the DN point of
    everything in `[d, u)`. -/
theorem DN_odd_d_aux [Valid_exp fexp]
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u))
    (z : ℝ) (Hz : F2R d ≤ z ∧ z < F2R u) :
    Rnd_DN_pt (generic_format beta fexp) z (F2R d) := by
  have hr := round_DN_pt beta fexp z
  have heq : round beta fexp Zfloor z = F2R d := by
    rcases Rnd_DN_UP_pt_split _ x _ _ Hd Hu _ (generic_format_round beta fexp Zfloor z) with
      Yl | Yl
    · exact le_antisymm Yl (hr.2.2 _ Hd.1 Hz.1)
    · exfalso
      exact absurd (lt_of_lt_of_le Hz.2 (le_trans Yl hr.2.1)) (lt_irrefl z)
  rw [← heq]
  exact hr

/-- Coq `Round_odd.UP_odd_d_aux` (Round_odd.v:909): `u` is the UP point of
    everything in `(d, u]`. -/
theorem UP_odd_d_aux [Valid_exp fexp]
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d))
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u))
    (z : ℝ) (Hz : F2R d < z ∧ z ≤ F2R u) :
    Rnd_UP_pt (generic_format beta fexp) z (F2R u) := by
  have hr := round_UP_pt beta fexp z
  have heq : round beta fexp Zceil z = F2R u := by
    rcases Rnd_DN_UP_pt_split _ x _ _ Hd Hu _ (generic_format_round beta fexp Zceil z) with
      Yl | Yl
    · exfalso
      exact absurd (lt_of_le_of_lt (le_trans hr.2.1 Yl) Hz.1) (lt_irrefl z)
    · exact le_antisymm (hr.2.2 _ Hu.1 Hz.2) Yl
  rw [← heq]
  exact hr

/-- Coq `Round_odd.round_N_odd_pos` (Round_odd.v:929): the double-rounding
    theorem for positive `x`, given canonical DN/UP points `d`/`u`. -/
theorem round_N_odd_pos [Valid_exp fexp] [Exists_NE beta fexp]
    [Valid_exp fexpe] [Exists_NE beta fexpe] (Even_beta : beta.val % 2 = 0)
    (fexpe_fexp : ∀ e, fexpe e ≤ fexp e - 2) (choice : Int → Bool)
    (Hd : Rnd_DN_pt (generic_format beta fexp) x (F2R d)) (Cd : canonical beta fexp d)
    (Hu : Rnd_UP_pt (generic_format beta fexp) x (F2R u)) (Cu : canonical beta fexp u)
    (xPos : 0 < x) :
    round beta fexp (Znearest choice) (round beta fexpe Zrnd_odd x) =
      round beta fexp (Znearest choice) x := by
  by_cases Hx : generic_format beta fexp x
  · rw [round_generic beta fexpe Zrnd_odd x
      (generic_format_fexpe_fexp beta fexp fexpe fexpe_fexp x Hx)]
  have K1 : F2R d ≤ round beta fexpe Zrnd_odd x :=
    round_ge_generic beta fexpe Zrnd_odd _ x
      (generic_format_fexpe_fexp beta fexp fexpe fexpe_fexp _ Hd.1) Hd.2.1
  have K2 : round beta fexpe Zrnd_odd x ≤ F2R u :=
    round_le_generic beta fexpe Zrnd_odd x _
      (generic_format_fexpe_fexp beta fexp fexpe fexpe_fexp _ Hu.1) Hu.2.1
  have Hodd := round_odd_pt beta fexpe x
  -- `o` cannot be the midpoint unless `x` is
  have P : x ≠ (F2R d + F2R u) / 2 → round beta fexpe Zrnd_odd x = (F2R d + F2R u) / 2 → False := by
    intro Y1 Y2
    obtain ⟨_, H⟩ := Hodd
    rcases H with H | ⟨_, k, Hk1, Hk2, Hk3⟩
    · exact Y1 (by rw [← Y2, H])
    · obtain ⟨k', Hk'1, Hk'2, Hk'3⟩ :=
        Zm beta fexp fexpe x d u Even_beta fexpe_fexp Hd Cd Hu Cu xPos
      have hkk : k = k' :=
        canonical_unique beta fexpe k k' Hk2 Hk'2 (by rw [Hk'1, ← Y2, ← Hk1])
      rw [hkk] at Hk3
      omega
  -- `o` cannot be representable in `fexp`
  have H : generic_format beta fexp (round beta fexpe Zrnd_odd x) → False := by
    intro Y
    obtain ⟨_, H⟩ := Hodd
    rcases H with H | ⟨_, k, Hk1, Hk2, Hk3⟩
    · exact Hx (by rw [← H]; exact Y)
    · obtain ⟨k', Hk'1, Hk'2, Hk'3⟩ := exists_even_fexp_lt beta Even_beta fexpe _
        ⟨⟨Ztrunc (scaled_mantissa beta fexp (round beta fexpe Zrnd_odd x)),
            cexp beta fexp (round beta fexpe Zrnd_odd x)⟩, Y.symm, by
          show fexpe (mag beta _) < fexp (mag beta _)
          have := fexpe_fexp (mag beta (round beta fexpe Zrnd_odd x))
          omega⟩
      have hkk : k = k' :=
        canonical_unique beta fexpe k k' Hk2 Hk'2 (by rw [Hk'1, ← Hk1])
      rw [hkk] at Hk3
      omega
  rcases K1.lt_or_eq with K1 | K1
  · rcases K2.lt_or_eq with K2 | K2
    · rcases lt_trichotomy x ((F2R d + F2R u) / 2) with Y | Y | Y
      · -- below the midpoint: both round to `d`
        rw [round_N_eq_DN_pt beta fexp choice x _ _ Hd Hu Y]
        have hle : round beta fexpe Zrnd_odd x ≤ (F2R d + F2R u) / 2 :=
          round_le_generic beta fexpe Zrnd_odd x _
            (Fm beta fexp fexpe x d u Even_beta fexpe_fexp Hd Cd Hu Cu xPos) Y.le
        rcases hle.lt_or_eq with hlt | heq
        · exact round_N_eq_DN_pt beta fexp choice _ _ _
            (DN_odd_d_aux beta fexp x d u Hd Hu _ ⟨K1.le, K2⟩)
            (UP_odd_d_aux beta fexp x d u Hd Hu _ ⟨K1, K2.le⟩) hlt
        · exact (P Y.ne heq).elim
      · -- `x` is the midpoint: it is representable in `fexpe`
        rw [round_generic beta fexpe Zrnd_odd x
          (by rw [Y]; exact Fm beta fexp fexpe x d u Even_beta fexpe_fexp Hd Cd Hu Cu xPos)]
      · -- above the midpoint: both round to `u`
        rw [round_N_eq_UP_pt beta fexp choice x _ _ Hd Hu Y]
        have hge : (F2R d + F2R u) / 2 ≤ round beta fexpe Zrnd_odd x :=
          round_ge_generic beta fexpe Zrnd_odd _ x
            (Fm beta fexp fexpe x d u Even_beta fexpe_fexp Hd Cd Hu Cu xPos) Y.le
        rcases hge.lt_or_eq with hlt | heq
        · exact round_N_eq_UP_pt beta fexp choice _ _ _
            (DN_odd_d_aux beta fexp x d u Hd Hu _ ⟨K1.le, K2⟩)
            (UP_odd_d_aux beta fexp x d u Hd Hu _ ⟨K1, K2.le⟩) hlt
        · exact (P Y.ne' heq.symm).elim
    · exact (H (by rw [K2]; exact Hu.1)).elim
  · exact (H (by rw [← K1]; exact Hd.1)).elim

end Odd_prop_aux

/-! ## The double-rounding theorem — Round_odd.v:1010–1053
    (Coq section `Odd_prop`) -/

/-- Coq `Round_odd.round_N_odd` (Round_odd.v:1027): rounding to odd in a
    format with two more digits (`fexpe e ≤ fexp e - 2`), then to nearest in
    `fexp`, equals rounding to nearest in `fexp` directly. -/
theorem round_N_odd (beta : Radix) (Even_beta : beta.val % 2 = 0)
    (fexp fexpe : Int → Int) (choice : Int → Bool)
    [Valid_exp fexp] [Exists_NE beta fexp] [Valid_exp fexpe] [Exists_NE beta fexpe]
    (fexpe_fexp : ∀ e, fexpe e ≤ fexp e - 2) (x : ℝ) :
    round beta fexp (Znearest choice) (round beta fexpe Zrnd_odd x) =
      round beta fexp (Znearest choice) x := by
  rcases lt_trichotomy x 0 with H | H | H
  · rw [← neg_neg x, round_odd_opp, round_N_opp, round_N_opp beta fexp choice (-x)]
    congr 1
    obtain ⟨d, Hd1, Hd2⟩ := canonical_generic_format beta fexp (round beta fexp Zfloor (-x))
      (generic_format_round beta fexp Zfloor (-x))
    obtain ⟨u, Hu1, Hu2⟩ := canonical_generic_format beta fexp (round beta fexp Zceil (-x))
      (generic_format_round beta fexp Zceil (-x))
    exact round_N_odd_pos beta fexp fexpe (-x) d u Even_beta fexpe_fexp _
      (by rw [← Hd1]; exact round_DN_pt beta fexp (-x)) Hd2
      (by rw [← Hu1]; exact round_UP_pt beta fexp (-x)) Hu2 (by linarith)
  · rw [H, round_0, round_0]
  · obtain ⟨d, Hd1, Hd2⟩ := canonical_generic_format beta fexp (round beta fexp Zfloor x)
      (generic_format_round beta fexp Zfloor x)
    obtain ⟨u, Hu1, Hu2⟩ := canonical_generic_format beta fexp (round beta fexp Zceil x)
      (generic_format_round beta fexp Zceil x)
    exact round_N_odd_pos beta fexp fexpe x d u Even_beta fexpe_fexp choice
      (by rw [← Hd1]; exact round_DN_pt beta fexp x) Hd2
      (by rw [← Hu1]; exact round_UP_pt beta fexp x) Hu2 H

/-! ## Rounding to odd in FLT — Round_odd.v:1056–1221
    (Coq section `Odd_propbis`; hypotheses `Even_beta` and `prec_gt_1` are
    explicit arguments) -/

section Odd_propbis

variable (beta : Radix)

/-- Coq `Round_odd.Zrnd_odd_plus'` (Round_odd.v:1075): adding a multiple of
    `bpow e` (`1 ≤ e`) commutes with rounding to odd. -/
theorem Zrnd_odd_plus' (Even_beta : beta.val % 2 = 0) (x y : ℝ)
    (h : ∃ n e : Int, x = (n : ℝ) * bpow beta e ∧ 1 ≤ e) :
    ((Zrnd_odd (x + y) : Int) : ℝ) = x + ((Zrnd_odd y : Int) : ℝ) := by
  obtain ⟨n, e, H1, H2⟩ := h
  have hx : x = ((n * Zpower beta.val e : Int) : ℝ) := by
    rw [H1, ← IZR_Zpower beta (by omega : (0 : Int) ≤ e)]
    push_cast
    ring
  apply Zrnd_odd_plus
  · rw [hx, Zfloor_IZR]
  · rw [hx, Zfloor_IZR]
    have hp := Zeven_Zpower beta.val e (by omega) Even_beta
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hp) _)

/-- Coq `Round_odd.mag_round_odd` (Round_odd.v:1098): rounding to odd in
    FLT preserves the magnitude of numbers above the underflow threshold. -/
theorem mag_round_odd (Even_beta : beta.val % 2 = 0) (emin prec : Int)
    (prec_gt_1 : 1 < prec) (x : ℝ) (hx : emin < mag beta x) :
    mag beta (round beta (FLT_exp emin prec) Zrnd_odd x) = mag beta x := by
  haveI : Prec_gt_0 prec := ⟨by omega⟩
  haveI := exists_NE_FLT beta emin prec (Or.inr prec_gt_1)
  by_cases Zx : x = 0
  · rw [Zx, round_0]
  have He := bpow_mag_le beta x Zx
  have He' := bpow_mag_gt beta x
  apply mag_unique
  constructor
  · exact abs_round_ge_generic beta _ Zrnd_odd _ x
      (generic_format_FLT_bpow beta emin prec _ (by omega)) He
  · have V : |round beta (FLT_exp emin prec) Zrnd_odd x| ≤ bpow beta (mag beta x) :=
      abs_round_le_generic beta _ Zrnd_odd x _
        (generic_format_FLT_bpow beta emin prec _ (by omega)) He'.le
    rcases V.lt_or_eq with V | K
    · exact V
    exfalso
    obtain ⟨_, H0⟩ := round_odd_pt beta (FLT_exp emin prec) x
    rcases H0 with H0 | ⟨_, ⟨gm, ge⟩, Hg1, Hg2, Hg3⟩
    · rw [H0] at K
      exact absurd K He'.ne
    -- the canonical float of `bpow (mag x)` has an even mantissa
    have hlt : FLT_exp emin prec (mag beta x + 1) < mag beta x := by
      unfold FLT_exp
      omega
    have Y1 : F2R (⟨Zpower beta.val (mag beta x - FLT_exp emin prec (mag beta x + 1)),
        FLT_exp emin prec (mag beta x + 1)⟩ : FlocqFloat beta) = bpow beta (mag beta x) := by
      show ((Zpower beta.val _ : Int) : ℝ) * bpow beta _ = _
      rw [IZR_Zpower beta (by omega), ← bpow_plus]
      congr 1
      ring
    have Y2 : canonical beta (FLT_exp emin prec)
        (⟨Zpower beta.val (mag beta x - FLT_exp emin prec (mag beta x + 1)),
          FLT_exp emin prec (mag beta x + 1)⟩ : FlocqFloat beta) := by
      unfold canonical
      simp only
      rw [Y1]
      show _ = FLT_exp emin prec (mag beta (bpow beta (mag beta x)))
      rw [mag_bpow]
    have Y3 : canonical beta (FLT_exp emin prec) (⟨|gm|, ge⟩ : FlocqFloat beta) :=
      canonical_abs beta _ gm ge Hg2
    have Y4 := canonical_unique beta (FLT_exp emin prec) _ _ Y2 Y3
      (by rw [Y1, F2R_Zabs, ← Hg1, K])
    have Y5 : Zpower beta.val (mag beta x - FLT_exp emin prec (mag beta x + 1)) = |gm| := by
      have := congrArg FlocqFloat.Fnum Y4
      simpa using this
    have hev := Zeven_Zpower beta.val (mag beta x - FLT_exp emin prec (mag beta x + 1))
      (by omega) Even_beta
    rw [Y5, Zeven_abs] at hev
    simp only at Hg3
    omega

/-- Coq `Round_odd.fexp_round_odd` (Round_odd.v:1160): rounding to odd in
    FLT preserves the canonical exponent. -/
theorem fexp_round_odd (Even_beta : beta.val % 2 = 0) (emin prec : Int)
    (prec_gt_1 : 1 < prec) (x : ℝ) :
    cexp beta (FLT_exp emin prec) (round beta (FLT_exp emin prec) Zrnd_odd x) =
      cexp beta (FLT_exp emin prec) x := by
  haveI : Prec_gt_0 prec := ⟨by omega⟩
  haveI := exists_NE_FLT beta emin prec (Or.inr prec_gt_1)
  by_cases Zx : x = 0
  · rw [Zx, round_0]
  rcases le_or_gt (mag beta x) emin with H | H
  · -- underflow range: both canonical exponents are `emin`
    have He' := bpow_mag_gt beta x
    have G1 : |round beta (FLT_exp emin prec) Zrnd_odd x| ≤ bpow beta emin :=
      abs_round_le_generic beta _ Zrnd_odd x _
        (generic_format_bpow' beta _ emin (by unfold FLT_exp; omega))
        (le_trans He'.le (bpow_le beta H))
    have G3 : round beta (FLT_exp emin prec) Zrnd_odd x ≠ 0 := by
      obtain ⟨_, H0⟩ := round_odd_pt beta (FLT_exp emin prec) x
      rcases H0 with H0 | ⟨_, ⟨gm, ge⟩, Hg1, _, Hg3⟩
      · rw [H0]
        exact Zx
      · rw [Hg1]
        intro K
        have := eq_0_F2R beta gm ge K
        simp only at Hg3
        omega
    have G2 : bpow beta emin ≤ |round beta (FLT_exp emin prec) Zrnd_odd x| := by
      have hs := succ_le_lt beta (FLT_exp emin prec) 0 _
        (generic_format_0 beta _)
        (generic_format_abs beta _ _ (generic_format_round beta _ Zrnd_odd x))
        (abs_pos.mpr G3)
      rwa [succ_0, ulp_FLT_0] at hs
    have G : |round beta (FLT_exp emin prec) Zrnd_odd x| = bpow beta emin :=
      le_antisymm G1 G2
    unfold cexp
    rw [← mag_abs beta (round _ _ _ _), G, mag_bpow]
    unfold FLT_exp
    omega
  · unfold cexp
    rw [mag_round_odd beta Even_beta emin prec prec_gt_1 x H]

end Odd_propbis

end

end LCC.Flocq
