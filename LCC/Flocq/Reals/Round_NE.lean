/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Round_NE.v` (Flocq 4.2.2): rounding to nearest, ties to
  even — `NE_prop`, `Rnd_NE_pt`, the DN/UP mantissa-parity machinery,
  `round_NE_pt` (the executable `ZnearestE` realizes `Rnd_NE_pt`), and the
  `Exists_NE` side conditions for FIX/FLX/FLT.

  Source of truth: /home/degen2/lcc/flocq/Core/Round_NE.v

  Conventions (see docs/progress/Flocq-Reals-substrate.md):
  - `ZnearestE` is an `abbrev` for `Znearest (fun m => !(m % 2 == 0))` so it
    is reducible: `Valid_rnd` instance search sees `valid_rnd_N`, and the
    choice function matches the computable kernel's `mode_NE` case
    (`cond_incr (round_N (!(mx % 2 == 0)) lx) mx` in LCC/Flocq/Round.lean).
  - Coq `Z.even m = true` is rendered arithmetically as `m % 2 = 0` (Lean
    `Int.emod`, which agrees with Coq `Z.even` on all signs), and the parity
    flip `Z.even mu = negb (Z.even md)` as `mu % 2 = (md + 1) % 2` — both
    `omega`-native.
  - The `Rnd_NG` half of Coq `Round_pred.v` (deliberately dropped in wave 1)
    is ported HERE rather than in Round_pred.lean, to keep this task's file
    footprint contained; each such lemma is doc-tagged with its true Coq home.
    `satisfies_any_imp_NG` is NOT ported: Coq uses it only for
    `Rnd_NE_pt_total`, which we get directly from `round_NE_pt` (the witness
    is the executable rounding).
-/

import LCC.Flocq.Reals.Ulp

namespace LCC.Flocq

noncomputable section

/-! ## Parity helpers — Coq `Zaux` (`Even_Odd` section) -/

/-- Coq `Zaux.Zeven_Zpower_odd` (stated with `% 2`): an odd base has odd
    powers. -/
theorem Zeven_Zpower_odd (b e : Int) (he : 0 ≤ e) (hb : b % 2 = 1) :
    Zpower b e % 2 = 1 := by
  rw [Zpower_of_nonneg b he]
  exact Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr hb))

/-- Coq `Z.even_pow` (stated with `% 2`): an even base has even positive
    powers. -/
theorem Zeven_Zpower (b e : Int) (he : 0 < e) (hb : b % 2 = 0) :
    Zpower b e % 2 = 0 := by
  rw [Zpower_of_nonneg b he.le]
  exact Int.even_iff.mp (Int.even_pow.mpr ⟨Int.even_iff.mpr hb, by omega⟩)

/-! ## The `Rnd_NG` half of Coq `Round_pred.v` (deferred from wave 1) -/

/-- Coq `Round_pred.Rnd_NG_pt_unique_prop`. -/
def Rnd_NG_pt_unique_prop (F : ℝ → Prop) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ x d u : ℝ,
    Rnd_DN_pt F x d → Rnd_N_pt F x d →
    Rnd_UP_pt F x u → Rnd_N_pt F x u →
    P x u → P x d → d = u

/-- Coq `Round_pred.Rnd_NG_pt_unique`. -/
theorem Rnd_NG_pt_unique (F : ℝ → Prop) (P : ℝ → ℝ → Prop)
    (hP : Rnd_NG_pt_unique_prop F P) (x f1 f2 : ℝ)
    (h1 : Rnd_NG_pt F P x f1) (h2 : Rnd_NG_pt F P x f2) : f1 = f2 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases h1b with h1b | h1b
  · rcases h2b with h2b | h2b
    · rcases Rnd_N_pt_DN_or_UP F x f1 h1a with h1c | h1c <;>
        rcases Rnd_N_pt_DN_or_UP F x f2 h2a with h2c | h2c
      · exact Rnd_DN_pt_unique F x f1 f2 h1c h2c
      · exact hP x f1 f2 h1c h1a h2c h2a h2b h1b
      · exact (hP x f2 f1 h2c h2a h1c h1a h1b h2b).symm
      · exact Rnd_UP_pt_unique F x f1 f2 h1c h2c
    · exact h2b f1 h1a
  · exact (h1b f2 h2a).symm

/-- Coq `Round_pred.Rnd_NG_unique` (Round_pred.v:778; lives here, not in
    Round_pred.lean, because it needs `Rnd_NG_pt_unique` above). -/
theorem Rnd_NG_unique (F : ℝ → Prop) (P : ℝ → ℝ → Prop)
    (hP : Rnd_NG_pt_unique_prop F P) (rnd1 rnd2 : ℝ → ℝ)
    (h1 : Rnd_NG F P rnd1) (h2 : Rnd_NG F P rnd2) (x : ℝ) : rnd1 x = rnd2 x :=
  Rnd_NG_pt_unique F P hP x _ _ (h1 x) (h2 x)

/-- Coq `Round_pred.Rnd_NG_pt_monotone`. -/
theorem Rnd_NG_pt_monotone (F : ℝ → Prop) (P : ℝ → ℝ → Prop)
    (hP : Rnd_NG_pt_unique_prop F P) :
    round_pred_monotone (Rnd_NG_pt F P) := by
  intro x y f g hf hg hxy
  rcases hxy.lt_or_eq with hxy | hxy
  · exact Rnd_N_pt_monotone F x y f g hf.1 hg.1 hxy
  · subst hxy
    exact le_of_eq (Rnd_NG_pt_unique F P hP x f g hf hg)

/-- Coq `Round_pred.Rnd_NG_pt_refl`. -/
theorem Rnd_NG_pt_refl (F : ℝ → Prop) (P : ℝ → ℝ → Prop) (x : ℝ)
    (hx : F x) : Rnd_NG_pt F P x x :=
  ⟨Rnd_N_pt_refl F x hx,
   Or.inr fun f2 hf2 => Rnd_N_pt_idempotent F x f2 hf2 hx⟩

/-- Coq `Round_pred.Rnd_NG_pt_opp_inv`. -/
theorem Rnd_NG_pt_opp_inv (F : ℝ → Prop) (P : ℝ → ℝ → Prop)
    (hF : ∀ x, F x → F (-x)) (hP : ∀ x f, P x f → P (-x) (-f)) (x f : ℝ)
    (h : Rnd_NG_pt F P (-x) (-f)) : Rnd_NG_pt F P x f := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Rnd_N_pt_opp_inv F hF x f h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    have hPf := hP (-x) (-f) h2
    rwa [neg_neg, neg_neg] at hPf
  · right
    intro f2 hf2
    have hxf2 : Rnd_N_pt F (-x) (-f2) := by
      apply Rnd_N_pt_opp_inv F hF
      rwa [neg_neg, neg_neg]
    have := h2 (-f2) hxf2
    linarith

/-! ## Round to nearest, ties to even — Coq `Round_NE` -/

/-- Coq `Round_NE.ZnearestE` (a notation there): round to nearest with
    ties broken to the even mantissa.  The choice function is exactly the
    computable kernel's `mode_NE` tie-break. -/
abbrev ZnearestE : ℝ → Int := Znearest (fun m => !(m % 2 == 0))

section Fcore_rnd_NE

variable (beta : Radix) (fexp : Int → Int)

/-- Coq `Round_NE.NE_prop`: the value has a canonical representation with an
    even mantissa. -/
def NE_prop (_x f : ℝ) : Prop :=
  ∃ g : FlocqFloat beta, f = F2R g ∧ canonical beta fexp g ∧ g.Fnum % 2 = 0

/-- Coq `Round_NE.Rnd_NE_pt`. -/
def Rnd_NE_pt (x f : ℝ) : Prop :=
  Rnd_NG_pt (generic_format beta fexp) (NE_prop beta fexp) x f

/-- Coq `Round_NE.DN_UP_parity_pos_prop` (parity flip stated as
    `mu % 2 = (md + 1) % 2`). -/
def DN_UP_parity_pos_prop : Prop :=
  ∀ (x : ℝ) (xd xu : FlocqFloat beta),
    0 < x →
    ¬ generic_format beta fexp x →
    canonical beta fexp xd →
    canonical beta fexp xu →
    F2R xd = round beta fexp Zfloor x →
    F2R xu = round beta fexp Zceil x →
    xu.Fnum % 2 = (xd.Fnum + 1) % 2

/-- Coq `Round_NE.DN_UP_parity_prop`. -/
def DN_UP_parity_prop : Prop :=
  ∀ (x : ℝ) (xd xu : FlocqFloat beta),
    ¬ generic_format beta fexp x →
    canonical beta fexp xd →
    canonical beta fexp xu →
    F2R xd = round beta fexp Zfloor x →
    F2R xu = round beta fexp Zceil x →
    xu.Fnum % 2 = (xd.Fnum + 1) % 2

/-- Coq `Round_NE.DN_UP_parity_aux`. -/
theorem DN_UP_parity_aux (h : DN_UP_parity_pos_prop beta fexp) :
    DN_UP_parity_prop beta fexp := by
  intro x xd xu Hfx Hd Hu Hxd Hxu
  rcases lt_trichotomy 0 x with Hx | Hx | Hx
  · exact h x xd xu Hx Hfx Hd Hu Hxd Hxu
  · exact absurd (show generic_format beta fexp x by
      rw [← Hx]; exact generic_format_0 beta fexp) Hfx
  · obtain ⟨md, ed⟩ := xd
    obtain ⟨mu, eu⟩ := xu
    have Hx' : (0:ℝ) < -x := by linarith
    have key := h (-x) ⟨-mu, eu⟩ ⟨-md, ed⟩ Hx'
      (fun HF => Hfx (by
        rw [show x = -(-x) by ring]
        exact generic_format_opp beta fexp _ HF))
      (canonical_opp beta fexp mu eu Hu)
      (canonical_opp beta fexp md ed Hd)
      (by rw [round_DN_opp beta fexp x, F2R_Zopp, Hxu])
      (by rw [round_UP_opp beta fexp x, F2R_Zopp, Hxd])
    have key' : (-md) % 2 = (-mu + 1) % 2 := key
    show mu % 2 = (md + 1) % 2
    omega

/-- Coq `Round_NE.Exists_NE`: the format admits round-to-nearest-even —
    either the radix is odd, or the exponent function never "jumps over"
    the parity flip (`Z.even beta = false` is rendered `beta.val % 2 = 1`). -/
class Exists_NE : Prop where
  exists_NE : beta.val % 2 = 1 ∨ ∀ e : Int,
    (fexp e < e → fexp (e + 1) < e) ∧ (e ≤ fexp e → fexp (fexp e + 1) = fexp e)

/-- Coq `Round_NE.DN_UP_parity_generic_pos`. -/
theorem DN_UP_parity_generic_pos [Valid_exp fexp] [Exists_NE beta fexp] :
    DN_UP_parity_pos_prop beta fexp := by
  intro x xd xu H0x Hfx Hd Hu Hxd Hxu
  set e := mag beta x with he
  obtain ⟨Hex1, Hex2⟩ := mag_bounds_pos beta x H0x
  rcases le_or_gt e (fexp e) with Hxe | Hxe
  · -- small x: `xd = 0`, `xu = bpow (fexp e)`
    have Hd0 : F2R xd = 0 := by
      rw [Hxd]
      exact round_DN_small_pos beta fexp x e ⟨Hex1, Hex2⟩ Hxe
    have Hd3 : xd.Fnum = 0 := eq_0_F2R beta xd.Fnum xd.Fexp Hd0
    have Hu0 : F2R xu = bpow beta (fexp e) := by
      rw [Hxu]
      exact round_UP_small_pos beta fexp x e ⟨Hex1, Hex2⟩ Hxe
    have hce : fexp (fexp e + 1) ≤ fexp e :=
      ((Valid_exp.valid_exp (fexp := fexp) e).2 Hxe).1
    have hval : F2R (⟨Zpower beta.val (fexp e - fexp (fexp e + 1)),
        fexp (fexp e + 1)⟩ : FlocqFloat beta) = bpow beta (fexp e) := by
      show ((Zpower beta.val (fexp e - fexp (fexp e + 1)) : Int) : ℝ) *
          bpow beta (fexp (fexp e + 1)) = bpow beta (fexp e)
      rw [IZR_Zpower beta (by omega), ← bpow_plus]
      congr 1
      omega
    have hcan : canonical beta fexp
        (⟨Zpower beta.val (fexp e - fexp (fexp e + 1)),
          fexp (fexp e + 1)⟩ : FlocqFloat beta) := by
      show fexp (fexp e + 1) = cexp beta fexp (F2R _)
      rw [hval]
      unfold cexp
      rw [mag_bpow]
    have Hu3 : xu = ⟨Zpower beta.val (fexp e - fexp (fexp e + 1)),
        fexp (fexp e + 1)⟩ :=
      canonical_unique beta fexp xu _ Hu hcan (by rw [Hu0, hval])
    have hmu : xu.Fnum = Zpower beta.val (fexp e - fexp (fexp e + 1)) := by
      rw [Hu3]
    rw [hmu, Hd3]
    rcases Exists_NE.exists_NE (beta := beta) (fexp := fexp) with H | H
    · have := Zeven_Zpower_odd beta.val (fexp e - fexp (fexp e + 1))
        (by omega) H
      omega
    · have hk : fexp (fexp e + 1) = fexp e := (H e).2 Hxe
      have h1 : Zpower beta.val (fexp e - fexp (fexp e + 1)) = 1 := by
        rw [hk, sub_self]
        unfold Zpower
        norm_num
      omega
  · -- large x
    have Hxe2 : fexp (e + 1) ≤ e := (Valid_exp.valid_exp (fexp := fexp) e).1 Hxe
    have hfmt_lo : generic_format beta fexp (bpow beta (e - 1)) := by
      apply generic_format_bpow
      rw [show e - 1 + 1 = e by ring]
      omega
    have Hd4 : bpow beta (e - 1) ≤ F2R xd ∧ F2R xd < bpow beta e := by
      constructor
      · rw [Hxd]
        exact (round_DN_pt beta fexp x).2.2 _ hfmt_lo Hex1
      · rw [Hxd]
        exact lt_of_le_of_lt (round_DN_pt beta fexp x).2.1 Hex2
    have hd_pos : 0 < F2R xd := lt_of_lt_of_le (bpow_gt_0 beta (e - 1)) Hd4.1
    have hmagd : mag beta (F2R xd) = e := mag_unique_pos beta _ _ Hd4
    have hulp : ulp beta fexp x = bpow beta (fexp e) := by
      rw [ulp_neq_0 beta fexp x H0x.ne', cexp_fexp_pos beta fexp x e ⟨Hex1, Hex2⟩]
    have Hud : F2R xu = F2R xd + ulp beta fexp x := by
      rw [Hxu, Hxd]
      exact round_UP_DN_ulp beta fexp x Hfx
    rcases lt_trichotomy (bpow beta e) (F2R xu) with Hu2 | Hu2 | Hu2
    · -- impossible: rounding up stays ≤ bpow e
      exfalso
      have := (round_bounded_large_pos beta fexp Zceil x e Hxe ⟨Hex1, Hex2⟩).2
      rw [← Hxu] at this
      linarith
    · -- xu = bpow e: the parity of both mantissas is that of a positive
      -- power of the radix
      have hwitu : F2R (⟨Zpower beta.val (e - fexp (e + 1)),
          fexp (e + 1)⟩ : FlocqFloat beta) = bpow beta e := by
        show ((Zpower beta.val (e - fexp (e + 1)) : Int) : ℝ) *
            bpow beta (fexp (e + 1)) = bpow beta e
        rw [IZR_Zpower beta (by omega), ← bpow_plus]
        congr 1
        omega
      have hcanu : canonical beta fexp
          (⟨Zpower beta.val (e - fexp (e + 1)), fexp (e + 1)⟩ :
            FlocqFloat beta) := by
        show fexp (e + 1) = cexp beta fexp (F2R _)
        rw [hwitu]
        unfold cexp
        rw [mag_bpow]
      have Hu3 : xu = ⟨Zpower beta.val (e - fexp (e + 1)), fexp (e + 1)⟩ :=
        canonical_unique beta fexp xu _ Hu hcanu (by rw [← Hu2, hwitu])
      have HdF : F2R xd = ((Zpower beta.val (e - fexp e) - 1 : Int) : ℝ) *
          bpow beta (fexp e) := by
        have hv : F2R xd = bpow beta e - bpow beta (fexp e) := by
          have h := Hud
          rw [← Hu2, hulp] at h
          linarith
        rw [hv]
        push_cast
        rw [IZR_Zpower beta (by omega : (0:Int) ≤ e - fexp e), sub_mul,
            ← bpow_plus, show e - fexp e + fexp e = e by ring]
        ring
      have hwitd : F2R (⟨Zpower beta.val (e - fexp e) - 1, fexp e⟩ :
          FlocqFloat beta) = F2R xd := by
        show ((Zpower beta.val (e - fexp e) - 1 : Int) : ℝ) *
            bpow beta (fexp e) = F2R xd
        rw [HdF]
      have hcand : canonical beta fexp
          (⟨Zpower beta.val (e - fexp e) - 1, fexp e⟩ : FlocqFloat beta) := by
        show fexp e = cexp beta fexp (F2R _)
        rw [hwitd]
        unfold cexp
        rw [hmagd]
      have Hd3 : xd = ⟨Zpower beta.val (e - fexp e) - 1, fexp e⟩ :=
        canonical_unique beta fexp xd _ Hd hcand hwitd.symm
      have hmu : xu.Fnum = Zpower beta.val (e - fexp (e + 1)) := by rw [Hu3]
      have hmd : xd.Fnum = Zpower beta.val (e - fexp e) - 1 := by rw [Hd3]
      rw [hmu, hmd]
      rcases Exists_NE.exists_NE (beta := beta) (fexp := fexp) with H | H
      · have h1 := Zeven_Zpower_odd beta.val (e - fexp (e + 1)) (by omega) H
        have h2 := Zeven_Zpower_odd beta.val (e - fexp e) (by omega) H
        omega
      · have hlt2 : fexp (e + 1) < e := (H e).1 Hxe
        by_cases hb : beta.val % 2 = 0
        · have h1 := Zeven_Zpower beta.val (e - fexp (e + 1)) (by omega) hb
          have h2 := Zeven_Zpower beta.val (e - fexp e) (by omega) hb
          omega
        · have hb1 : beta.val % 2 = 1 := by
            have := beta.prop
            omega
          have h1 := Zeven_Zpower_odd beta.val (e - fexp (e + 1)) (by omega) hb1
          have h2 := Zeven_Zpower_odd beta.val (e - fexp e) (by omega) hb1
          omega
    · -- xu < bpow e: both mantissas live at exponent `fexp e` and differ by 1
      have hxu_pos : 0 < F2R xu :=
        lt_of_lt_of_le H0x (by rw [Hxu]; exact (round_UP_pt beta fexp x).2.1)
      have hmagu : mag beta (F2R xu) = e :=
        mag_unique_pos beta _ _
          ⟨le_trans Hex1 (by rw [Hxu]; exact (round_UP_pt beta fexp x).2.1), Hu2⟩
      have heu : xu.Fexp = fexp e := by
        rw [Hu]
        unfold cexp
        rw [hmagu]
      have hed : xd.Fexp = fexp e := by
        rw [Hd]
        unfold cexp
        rw [hmagd]
      have hkey : ((xu.Fnum : Int) : ℝ) * bpow beta (fexp e)
          = ((xd.Fnum : Int) : ℝ) * bpow beta (fexp e) + bpow beta (fexp e) := by
        have h1 : F2R xu = ((xu.Fnum : Int) : ℝ) * bpow beta (fexp e) := by
          rw [← heu]
          rfl
        have h2 : F2R xd = ((xd.Fnum : Int) : ℝ) * bpow beta (fexp e) := by
          rw [← hed]
          rfl
        rw [← h1, ← h2, Hud, hulp]
      have hmn : xu.Fnum = xd.Fnum + 1 := by
        have hcast : ((xu.Fnum : Int) : ℝ) = ((xd.Fnum + 1 : Int) : ℝ) := by
          apply mul_right_cancel₀ (bpow_gt_0 beta (fexp e)).ne'
          rw [hkey]
          push_cast
          ring
        exact_mod_cast hcast
      rw [hmn]

/-- Coq `Round_NE.DN_UP_parity_generic`. -/
theorem DN_UP_parity_generic [Valid_exp fexp] [Exists_NE beta fexp] :
    DN_UP_parity_prop beta fexp :=
  DN_UP_parity_aux beta fexp (DN_UP_parity_generic_pos beta fexp)

/-- Helper (Coq inlines it in `Rnd_NE_pt_monotone`): the NE tie-break
    property satisfies `Rnd_NG_pt_unique_prop`, by the parity theorem. -/
theorem Rnd_NE_pt_unique_prop [Valid_exp fexp] [Exists_NE beta fexp] :
    Rnd_NG_pt_unique_prop (generic_format beta fexp) (NE_prop beta fexp) := by
  intro x d u Hd _Hdn Hu _Hun hPu hPd
  obtain ⟨cu, Hu1, Hu2, Hu3⟩ := hPu
  obtain ⟨cd, Hd1, Hd2, Hd3⟩ := hPd
  by_cases Hx : x = d
  · rw [← Hx]
    exact (Rnd_UP_pt_idempotent _ x u Hu
      (show generic_format beta fexp x by rw [Hx]; exact Hd.1)).symm
  · exfalso
    have hfx : ¬ generic_format beta fexp x := fun hf =>
      Hx (Rnd_DN_pt_idempotent _ x d Hd hf).symm
    have hd_eq : F2R cd = round beta fexp Zfloor x := by
      rw [← Hd1]
      exact Rnd_DN_pt_unique _ x d _ Hd (round_DN_pt beta fexp x)
    have hu_eq : F2R cu = round beta fexp Zceil x := by
      rw [← Hu1]
      exact Rnd_UP_pt_unique _ x u _ Hu (round_UP_pt beta fexp x)
    have hpar := DN_UP_parity_generic beta fexp x cd cu hfx Hd2 Hu2 hd_eq hu_eq
    omega

/-- Coq `Round_NE.Rnd_NE_pt_monotone`. -/
theorem Rnd_NE_pt_monotone [Valid_exp fexp] [Exists_NE beta fexp] :
    round_pred_monotone (Rnd_NE_pt beta fexp) :=
  Rnd_NG_pt_monotone _ _ (Rnd_NE_pt_unique_prop beta fexp)

/-- Coq `Round_NE.round_NE_pt_pos`. -/
theorem round_NE_pt_pos [Valid_exp fexp] [Exists_NE beta fexp] (x : ℝ)
    (hx : 0 < x) : Rnd_NE_pt beta fexp x (round beta fexp ZnearestE x) := by
  constructor
  · exact round_N_pt beta fexp _ x
  · by_cases fx : generic_format beta fexp x
    · right
      intro f2 hf2
      rw [round_generic beta fexp _ x fx]
      exact Rnd_N_pt_idempotent _ x f2 hf2 fx
    · by_cases Hm : x - round beta fexp Zfloor x = round beta fexp Zceil x - x
      · -- midpoint: the rounded value has an even canonical mantissa
        left
        have hmx_ne : ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) ≠
            scaled_mantissa beta fexp x := by
          intro heq
          apply fx
          have hdx : round beta fexp Zfloor x = x := by
            show ((Zfloor (scaled_mantissa beta fexp x) : Int) : ℝ) *
                bpow beta (cexp beta fexp x) = x
            rw [heq]
            exact scaled_mantissa_mult_bpow beta fexp x
          rw [← hdx]
          exact generic_format_round beta fexp Zfloor x
        have hmid := round_N_middle beta fexp (fun m => !(m % 2 == 0)) x Hm
        have hfmt_xr : generic_format beta fexp (round beta fexp ZnearestE x) :=
          generic_format_round beta fexp _ x
        refine ⟨⟨Ztrunc (scaled_mantissa beta fexp (round beta fexp ZnearestE x)),
            cexp beta fexp (round beta fexp ZnearestE x)⟩, hfmt_xr, ?_, ?_⟩
        · show cexp beta fexp (round beta fexp ZnearestE x)
            = cexp beta fexp (F2R (⟨Ztrunc (scaled_mantissa beta fexp
                (round beta fexp ZnearestE x)),
              cexp beta fexp (round beta fexp ZnearestE x)⟩ : FlocqFloat beta))
          rw [← hfmt_xr]
        · -- parity of the canonical mantissa of the rounded value
          show Ztrunc (scaled_mantissa beta fexp
            (round beta fexp ZnearestE x)) % 2 = 0
          by_cases hpar : Zfloor (scaled_mantissa beta fexp x) % 2 = 0
          · -- even floor: `ZnearestE` picks the DN value
            have hxr_eq : round beta fexp ZnearestE x
                = round beta fexp Zfloor x := by
              rw [hmid, if_neg (by simp [hpar])]
            rw [hxr_eq]
            rcases (round_ge_0 beta fexp Zfloor x hx.le).lt_or_eq with hr | hr
            · rw [scaled_mantissa_DN beta fexp x hr, Ztrunc_IZR]
              exact hpar
            · rw [← hr, scaled_mantissa_0,
                  show (0:ℝ) = ((0 : Int) : ℝ) by norm_num, Ztrunc_IZR]
              decide
          · -- odd floor: `ZnearestE` picks the UP value
            have hpar1 : Zfloor (scaled_mantissa beta fexp x) % 2 = 1 := by
              omega
            have hxr_eq : round beta fexp ZnearestE x
                = round beta fexp Zceil x := by
              rw [hmid, if_pos (by simp [hpar1])]
            rw [hxr_eq]
            obtain ⟨Hex1, Hex2⟩ := mag_bounds_pos beta x hx
            have hcx : cexp beta fexp x = fexp (mag beta x) :=
              cexp_fexp_pos beta fexp x (mag beta x) ⟨Hex1, Hex2⟩
            have hfc : Zceil (scaled_mantissa beta fexp x)
                = Zfloor (scaled_mantissa beta fexp x) + 1 :=
              Zceil_floor_neq hmx_ne
            rcases lt_or_ge (fexp (mag beta x)) (mag beta x) with He | He
            · -- large regime
              have Hu := round_bounded_large_pos beta fexp Zceil x
                (mag beta x) He ⟨Hex1, Hex2⟩
              rcases lt_or_eq_of_le Hu.2 with Hu' | Hu'
              · -- round up does not reach `bpow (mag x)`
                have hcu : cexp beta fexp (round beta fexp Zceil x)
                    = fexp (mag beta x) :=
                  cexp_fexp_pos beta fexp _ (mag beta x) ⟨Hu.1, Hu'⟩
                have h1 : round beta fexp Zceil x
                    = ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ) *
                        bpow beta (fexp (mag beta x)) := by
                  show ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ) *
                      bpow beta (cexp beta fexp x) = _
                  rw [hcx]
                have hval : scaled_mantissa beta fexp (round beta fexp Zceil x)
                    = ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ) := by
                  show round beta fexp Zceil x *
                      bpow beta (-(cexp beta fexp (round beta fexp Zceil x)))
                    = ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ)
                  rw [hcu, h1, mul_assoc, ← bpow_plus,
                      show fexp (mag beta x) + -(fexp (mag beta x)) = 0 by ring,
                      show bpow beta 0 = 1 from zpow_zero _, mul_one]
                rw [hval, Ztrunc_IZR]
                omega
              · -- round up hits `bpow (mag x)` exactly
                have hcu : cexp beta fexp (round beta fexp Zceil x)
                    = fexp (mag beta x + 1) := by
                  rw [Hu']
                  unfold cexp
                  rw [mag_bpow]
                have hxe2 : fexp (mag beta x + 1) ≤ mag beta x :=
                  (Valid_exp.valid_exp (fexp := fexp) (mag beta x)).1 He
                have hsm : scaled_mantissa beta fexp (round beta fexp Zceil x)
                    = ((Zpower beta.val (mag beta x - fexp (mag beta x + 1)) :
                        Int) : ℝ) := by
                  show round beta fexp Zceil x *
                      bpow beta (-(cexp beta fexp (round beta fexp Zceil x)))
                    = ((Zpower beta.val (mag beta x - fexp (mag beta x + 1)) :
                        Int) : ℝ)
                  rw [hcu, Hu', ← bpow_plus, IZR_Zpower beta (by omega)]
                  congr 1
                rw [hsm, Ztrunc_IZR]
                -- the ceiling mantissa is `beta ^ (mag x - fexp (mag x))`
                have hclval : ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ) *
                    bpow beta (fexp (mag beta x)) = bpow beta (mag beta x) := by
                  have : round beta fexp Zceil x = bpow beta (mag beta x) := Hu'
                  rw [← this]
                  show _ = ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ) *
                      bpow beta (cexp beta fexp x)
                  rw [hcx]
                have hcl_int : Zceil (scaled_mantissa beta fexp x)
                    = Zpower beta.val (mag beta x - fexp (mag beta x)) := by
                  have hcast : ((Zceil (scaled_mantissa beta fexp x) : Int) : ℝ)
                      = ((Zpower beta.val (mag beta x - fexp (mag beta x)) :
                          Int) : ℝ) := by
                    apply mul_right_cancel₀
                      (bpow_gt_0 beta (fexp (mag beta x))).ne'
                    rw [hclval, IZR_Zpower beta (by omega), ← bpow_plus]
                    congr 1
                    omega
                  exact_mod_cast hcast
                by_cases hb : beta.val % 2 = 1
                · -- odd radix: the ceiling mantissa is odd, so the floor
                  -- mantissa is even — contradicting the odd-floor case
                  exfalso
                  have hodd := Zeven_Zpower_odd beta.val
                    (mag beta x - fexp (mag beta x)) (by omega) hb
                  omega
                · have hb0 : beta.val % 2 = 0 := by
                    have := beta.prop
                    omega
                  rcases Exists_NE.exists_NE (beta := beta) (fexp := fexp)
                    with H | H
                  · omega
                  · exact Zeven_Zpower beta.val _
                      (by have := (H (mag beta x)).1 He; omega) hb0
            · -- small regime: the floor mantissa is 0, contradicting oddness
              exfalso
              have hsm0 : scaled_mantissa beta fexp x
                  = x * bpow beta (-(fexp (mag beta x))) := by
                unfold scaled_mantissa
                rw [hcx]
              have h0 := mantissa_DN_small_pos beta fexp x (mag beta x)
                ⟨Hex1, Hex2⟩ He
              rw [← hsm0] at h0
              omega
      · -- not a midpoint: the nearest point is unique
        right
        intro f2 hf2
        exact Rnd_N_pt_unique (generic_format beta fexp) x
          (round beta fexp Zfloor x) (round beta fexp Zceil x) f2
          (round beta fexp ZnearestE x)
          (round_DN_pt beta fexp x) (round_UP_pt beta fexp x) Hm hf2
          (round_N_pt beta fexp _ x)

/-- Coq `Round_NE.round_NE_opp`. -/
theorem round_NE_opp (x : ℝ) :
    round beta fexp ZnearestE (-x) = -(round beta fexp ZnearestE x) := by
  rw [round_N_opp beta fexp _ x]
  congr 1
  apply round_ext
  intro y
  apply Znearest_ext
  intro t
  simp only [Bool.not_not]
  by_cases h : t % 2 = 0
  · have h2 : (-(t + 1)) % 2 = 1 := by omega
    rw [h, h2]
    decide
  · have h1 : t % 2 = 1 := by omega
    have h2 : (-(t + 1)) % 2 = 0 := by omega
    rw [h1, h2]
    decide

/-- Coq `Round_NE.round_NE_abs`. -/
theorem round_NE_abs [Valid_exp fexp] (x : ℝ) :
    round beta fexp ZnearestE |x| = |round beta fexp ZnearestE x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (round_ge_0 beta fexp _ x hx)]
  · rw [abs_of_nonpos hx.le, abs_of_nonpos (round_le_0 beta fexp _ x hx.le),
        round_NE_opp]

/-- Coq `Round_NE.round_NE_pt`: the executable round-to-nearest-even
    realizes the `Rnd_NE_pt` predicate. -/
theorem round_NE_pt [Valid_exp fexp] [Exists_NE beta fexp] (x : ℝ) :
    Rnd_NE_pt beta fexp x (round beta fexp ZnearestE x) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · apply Rnd_NG_pt_opp_inv (generic_format beta fexp) (NE_prop beta fexp)
      (generic_format_opp beta fexp)
    · intro y f hyf
      obtain ⟨⟨gm, ge⟩, hg1, hg2, hg3⟩ := hyf
      exact ⟨⟨-gm, ge⟩, by rw [hg1, F2R_Zopp],
        canonical_opp beta fexp gm ge hg2, by
          have hg3' : gm % 2 = 0 := hg3
          show (-gm) % 2 = 0
          omega⟩
    · rw [← round_NE_opp beta fexp x]
      exact round_NE_pt_pos beta fexp (-x) (by linarith)
  · rw [hx, round_0 beta fexp _]
    exact Rnd_NG_pt_refl _ _ 0 (generic_format_0 beta fexp)
  · exact round_NE_pt_pos beta fexp x hx

/-- Coq `Round_NE.Rnd_NE_pt_total` (Coq goes through
    `satisfies_any_imp_NG`; the executable rounding is a direct witness). -/
theorem Rnd_NE_pt_total [Valid_exp fexp] [Exists_NE beta fexp] :
    round_pred_total (Rnd_NE_pt beta fexp) :=
  fun x => ⟨round beta fexp ZnearestE x, round_NE_pt beta fexp x⟩

/-- Coq `Round_NE.Rnd_NE_pt_round`. -/
theorem Rnd_NE_pt_round [Valid_exp fexp] [Exists_NE beta fexp] :
    round_pred (Rnd_NE_pt beta fexp) :=
  ⟨Rnd_NE_pt_total beta fexp, Rnd_NE_pt_monotone beta fexp⟩

end Fcore_rnd_NE

/-! ## `Exists_NE` for the concrete formats — Coq `FIX.v`/`FLX.v`/`FLT.v` -/

/-- Coq `FIX.exists_NE_FIX`. -/
instance exists_NE_FIX (beta : Radix) (emin : Int) :
    Exists_NE beta (FIX_exp emin) := by
  constructor
  right
  intro e
  unfold FIX_exp
  exact ⟨fun h => h, fun _ => rfl⟩

/-- Coq `FLX.exists_NE_FLX` (the section hypothesis `NE_prop` becomes an
    explicit argument). -/
theorem exists_NE_FLX (beta : Radix) (prec : Int)
    (hp : beta.val % 2 = 1 ∨ 1 < prec) : Exists_NE beta (FLX_exp prec) := by
  constructor
  rcases hp with h | h
  · exact Or.inl h
  · right
    intro e
    unfold FLX_exp
    exact ⟨fun _ => by omega, fun he => by omega⟩

/-- Coq `FLT.exists_NE_FLT` (the hypothesis is an explicit argument, as in
    Coq). -/
theorem exists_NE_FLT (beta : Radix) (emin prec : Int)
    (hp : beta.val % 2 = 1 ∨ 1 < prec) : Exists_NE beta (FLT_exp emin prec) := by
  constructor
  rcases hp with h | h
  · exact Or.inl h
  · right
    intro e
    unfold FLT_exp
    exact ⟨fun h1 => by omega, fun h2 => by omega⟩

end

end LCC.Flocq
