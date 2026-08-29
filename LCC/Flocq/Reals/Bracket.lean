/-
  LCC — Lean C Compiler
  Port of Flocq `Calc/Bracket.v` (Flocq 4.2.2): locations — where a real
  number sits relative to its rounded-down value — plus the `inbetween`
  bracketing predicate and the `new_location` interval-splitting machinery
  that the Calc-layer division/square-root/truncation cores feed on.

  Source of truth: /home/degen2/lcc/flocq/Calc/Bracket.v

  Conventions (on top of docs/progress/Flocq-Reals-substrate.md):
  - Coq's `location` is the computable kernel's `Location`
    (LCC/Flocq/Round.lean, = Coq stdlib `SpecFloat.location`), with
    `comparison` as `Ordering`.  Bracket.v itself says
    `Notation location := SpecFloat.location` — same sharing.
  - Everything lives in namespace `LCC.Flocq.Bracket` (mirroring the Coq
    module): the 3-argument `new_location`/`new_location_even`/
    `new_location_odd` would otherwise collide with the kernel's 2-argument
    SpecFloat versions in `LCC.Flocq`.  The bridge
    `Bracket.new_location_of_loc_Exact` states the SpecFloat one is the
    Bracket one at `loc_Exact` (the `replace` step of Binary.v's
    `Bdiv_correct_aux`).
  - Coq section variables (`d u x`, `Hdu`; `start step nb_steps`, `Hstep`,
    `Hnb_steps`; `beta`) are explicit arguments.  Following Coq's section
    mechanism, hypotheses (`Hdu` etc.) appear only in the statements whose
    proofs use them.
  - Prelude (outside `Bracket`): the three `Zdigits`-flavoured Float_prop.v
    theorems (`Zdigits_mag`, `mag_F2R_Zdigits`, `mag_F2R_bounds_Zdigits`)
    that wave 1 parked on the Digits port; they live here because
    Float_prop.lean is frozen and predates Digits.lean (Coq home is cited on
    each).  `float_distribution_pos` (Float_prop.v) stays unported: nothing
    in Flocq 4.2.2 uses it (its old client was a pre-2.0 Bracket.v).
-/

import LCC.Flocq.Reals.Float_prop
import LCC.Flocq.Reals.Digits

namespace LCC.Flocq

noncomputable section

/-! ## Prelude: `Zdigits` vs `mag` — Coq `Core/Float_prop.v` -/

variable (beta : Radix)

/-- Coq `Float_prop.Zdigits_mag`: for `n ≠ 0`, the digit count of `n` is the
    magnitude of `n` as a real. -/
theorem Zdigits_mag (n : Int) (hn : n ≠ 0) : Zdigits beta n = mag beta (n : ℝ) := by
  have h1 := mag_le_Zpower beta n (Zdigits beta n) hn (Zdigits_correct beta n).2
  have h2 := mag_gt_Zpower beta n (Zdigits beta n - 1) hn (Zdigits_correct beta n).1
  omega

/-- Coq `Float_prop.mag_F2R_Zdigits`:
    `mag (F2R ⟨m, e⟩) = Zdigits m + e` for `m ≠ 0`. -/
theorem mag_F2R_Zdigits (m e : Int) (hm : m ≠ 0) :
    mag beta (F2R (⟨m, e⟩ : FlocqFloat beta)) = Zdigits beta m + e := by
  rw [mag_F2R beta m e hm, Zdigits_mag beta m hm]

/-- Coq `Float_prop.mag_F2R_bounds_Zdigits`: a real bracketed by the floats
    `⟨m, e⟩` and `⟨m + 1, e⟩` (with `0 < m`) has magnitude `Zdigits m + e`. -/
theorem mag_F2R_bounds_Zdigits (x : ℝ) (m e : Int) (hm : 0 < m)
    (hx : F2R (⟨m, e⟩ : FlocqFloat beta) ≤ x ∧
          x < F2R (⟨m + 1, e⟩ : FlocqFloat beta)) :
    mag beta x = Zdigits beta m + e := by
  rw [mag_F2R_bounds beta x m e hm hx]
  exact mag_F2R_Zdigits beta m e (by omega)

/-! ## `Zcompare` inversions (Lean-only helpers; Coq uses `Zcompare_spec`) -/

/-- Helper (Coq `Zcompare_spec`, Lt case): `Zcompare x y = .lt ↔ x < y`. -/
theorem Zcompare_eq_lt {x y : Int} : Zcompare x y = .lt ↔ x < y := by
  unfold Zcompare; split_ifs with h1 h2 <;> simp <;> omega

/-- Helper (Coq `Zcompare_spec`, Eq case): `Zcompare x y = .eq ↔ x = y`. -/
theorem Zcompare_eq_eq {x y : Int} : Zcompare x y = .eq ↔ x = y := by
  unfold Zcompare; split_ifs with h1 h2 <;> simp <;> omega

/-- Helper (Coq `Zcompare_spec`, Gt case): `Zcompare x y = .gt ↔ y < x`. -/
theorem Zcompare_eq_gt {x y : Int} : Zcompare x y = .gt ↔ y < x := by
  unfold Zcompare; split_ifs with h1 h2 <;> simp <;> omega

namespace Bracket

/-! ## Bracketing a real between two bounds — Coq section `Fcalc_bracket`
    (`d u x` and `Hdu : d < u` are the section's variables). -/

/-- Coq `Bracket.inbetween_loc`: the location of `x` in `[d, u)`, computed
    from comparisons. -/
def inbetween_loc (d u x : ℝ) : Location :=
  match Rcompare x d with
  | .gt => .loc_Inexact (Rcompare x ((d + u) / 2))
  | _ => .loc_Exact

/-- Coq `Bracket.inbetween`: `x` sits in `[d, u)` as described by the
    location — exactly on `d`, or strictly inside with the ordering giving
    its position relative to the midpoint. -/
inductive inbetween (d u x : ℝ) : Location → Prop where
  | inbetween_Exact : x = d → inbetween d u x .loc_Exact
  | inbetween_Inexact (l : Ordering) :
      d < x ∧ x < u → Rcompare x ((d + u) / 2) = l → inbetween d u x (.loc_Inexact l)

/-- Coq `Bracket.inbetween_spec`: `d ≤ x < u` puts `x` at `inbetween_loc`. -/
theorem inbetween_spec (d u x : ℝ) (Hx : d ≤ x ∧ x < u) :
    inbetween d u x (inbetween_loc d u x) := by
  unfold inbetween_loc
  cases hc : Rcompare x d with
  | lt => exact absurd (Rcompare_Lt_inv hc) (not_lt.mpr Hx.1)
  | eq => exact .inbetween_Exact (Rcompare_Eq_inv hc)
  | gt => exact .inbetween_Inexact _ ⟨Rcompare_Gt_inv hc, Hx.2⟩ rfl

/-- Coq `Bracket.inbetween_unique`. -/
theorem inbetween_unique (d u x : ℝ) (l l' : Location)
    (Hl : inbetween d u x l) (Hl' : inbetween d u x l') : l = l' := by
  cases Hl with
  | inbetween_Exact h =>
    cases Hl' with
    | inbetween_Exact h' => rfl
    | inbetween_Inexact l' h' hc' => rw [h] at h'; exact absurd h'.1 (lt_irrefl d)
  | inbetween_Inexact c h hc =>
    cases Hl' with
    | inbetween_Exact h' => rw [h'] at h; exact absurd h.1 (lt_irrefl d)
    | inbetween_Inexact c' h' hc' => rw [← hc, ← hc']

/-- Coq `Bracket.inbetween_bounds` (section `Fcalc_bracket_any`; uses the
    section hypothesis `Hdu`). -/
theorem inbetween_bounds (d u : ℝ) (Hdu : d < u) (x : ℝ) (l : Location)
    (h : inbetween d u x l) : d ≤ x ∧ x < u := by
  cases h with
  | inbetween_Exact h => exact ⟨h.ge, h ▸ Hdu⟩
  | inbetween_Inexact c h _ => exact ⟨h.1.le, h.2⟩

/-- Coq `Bracket.inbetween_bounds_not_Eq` (no `Hdu` needed). -/
theorem inbetween_bounds_not_Eq (d u x : ℝ) (l : Location)
    (h : inbetween d u x l) (hl : l ≠ .loc_Exact) : d < x ∧ x < u := by
  cases h with
  | inbetween_Exact h => exact absurd rfl hl
  | inbetween_Inexact c h _ => exact h

/-- Coq `Bracket.inbetween_distance_inexact`: an inexact location is the
    comparison of the two distances to the bounds. -/
theorem inbetween_distance_inexact (d u x : ℝ) (l : Ordering)
    (h : inbetween d u x (.loc_Inexact l)) : Rcompare (x - d) (u - x) = l := by
  cases h with
  | inbetween_Inexact c _ hc => rw [Rcompare_middle]; exact hc

/-- Coq `Bracket.inbetween_distance_inexact_abs` (its `Hdu` use is replaced
    by the constructor's own bounds). -/
theorem inbetween_distance_inexact_abs (d u x : ℝ) (l : Ordering)
    (h : inbetween d u x (.loc_Inexact l)) :
    Rcompare |d - x| |u - x| = l := by
  have hb := inbetween_bounds_not_Eq d u x _ h (by simp)
  rw [abs_of_nonpos (by linarith : d - x ≤ 0),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ u - x), neg_sub]
  exact inbetween_distance_inexact d u x l h

/-- Coq `Bracket.inbetween_ex`: every location is inhabited when `d < u`.
    (The Lean proof picks the explicit witnesses `d + c/4 * (u - d)`,
    `c ∈ {1,2,3}`, like Coq, but checks them by `linarith`.) -/
theorem inbetween_ex (d u : ℝ) (l : Location) (Hdu : d < u) :
    ∃ x, inbetween d u x l := by
  cases l with
  | loc_Exact => exact ⟨d, .inbetween_Exact rfl⟩
  | loc_Inexact c =>
    cases c with
    | lt =>
      refine ⟨d + 1 / 4 * (u - d), .inbetween_Inexact _ ⟨by linarith, by linarith⟩ ?_⟩
      exact Rcompare_Lt (by linarith)
    | eq =>
      refine ⟨d + 2 / 4 * (u - d), .inbetween_Inexact _ ⟨by linarith, by linarith⟩ ?_⟩
      exact Rcompare_Eq (by linarith)
    | gt =>
      refine ⟨d + 3 / 4 * (u - d), .inbetween_Inexact _ ⟨by linarith, by linarith⟩ ?_⟩
      exact Rcompare_Gt (by linarith)

/-! ## Splitting an interval into `nb_steps` pieces — Coq section
    `Fcalc_bracket_step` (`start step nb_steps`, `Hstep : 0 < step`,
    `Hnb_steps : 1 < nb_steps` are the section's variables). -/

/-- Coq `Bracket.ordered_steps`. -/
theorem ordered_steps (start step : ℝ) (Hstep : 0 < step) (k : Int) :
    start + (k : ℝ) * step < start + ((k + 1 : Int) : ℝ) * step := by
  push_cast
  nlinarith

/-- Coq `Bracket.middle_range`:
    `(start + (start + k * step)) / 2 = start + (k / 2 * step)`. -/
theorem middle_range (start step : ℝ) (k : Int) :
    (start + (start + (k : ℝ) * step)) / 2 = start + ((k : ℝ) / 2 * step) := by
  ring

/-- Coq `Bracket.inbetween_step_not_Eq` (a `Lemma` in Coq). -/
theorem inbetween_step_not_Eq (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (x : ℝ) (k : Int) (l : Location) (l' : Ordering)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l)
    (Hk : 0 < k ∧ k < nb_steps)
    (Hl' : Rcompare x (start + ((nb_steps : ℝ) / 2 * step)) = l') :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact l') := by
  have Hx' := inbetween_bounds _ _ (ordered_steps start step Hstep k) _ _ Hx
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Hk.1
  have hk2 : ((k + 1 : Int) : ℝ) ≤ (nb_steps : ℝ) := by exact_mod_cast Hk.2
  refine .inbetween_Inexact l' ⟨?_, ?_⟩ ?_
  · nlinarith [Hx'.1]
  · push_cast at hk2 Hx'
    nlinarith [Hx'.2]
  · rw [middle_range]
    exact Hl'

/-- Coq `Bracket.inbetween_step_Lo`. -/
theorem inbetween_step_Lo (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (x : ℝ) (k : Int) (l : Location)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l)
    (Hk1 : 0 < k) (Hk2 : 2 * k + 1 < nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .lt) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k l .lt Hx ⟨Hk1, by omega⟩ ?_
  apply Rcompare_Lt
  have Hx' := inbetween_bounds _ _ (ordered_steps start step Hstep k) _ _ Hx
  have h2 : ((2 * (k + 1) : Int) : ℝ) ≤ (nb_steps : ℝ) := by exact_mod_cast (by omega : 2 * (k + 1) ≤ nb_steps)
  push_cast at h2 Hx'
  nlinarith [Hx'.2]

/-- Coq `Bracket.inbetween_step_Hi`. -/
theorem inbetween_step_Hi (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (x : ℝ) (k : Int) (l : Location)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l)
    (Hk1 : nb_steps < 2 * k) (Hk2 : k < nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .gt) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k l .gt Hx ⟨by omega, Hk2⟩ ?_
  apply Rcompare_Gt
  have Hx' := inbetween_bounds _ _ (ordered_steps start step Hstep k) _ _ Hx
  have h2 : ((nb_steps + 1 : Int) : ℝ) ≤ ((2 * k : Int) : ℝ) := by
    exact_mod_cast (by omega : nb_steps + 1 ≤ 2 * k)
  push_cast at h2 Hx'
  have hks : (nb_steps : ℝ) / 2 * step < (k : ℝ) * step :=
    mul_lt_mul_of_pos_right (by linarith) Hstep
  linarith [Hx'.1]

/-- Coq `Bracket.inbetween_step_Lo_not_Eq`. -/
theorem inbetween_step_Lo_not_Eq (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (x : ℝ) (l : Location)
    (Hx : inbetween start (start + step) x l) (Hl : l ≠ .loc_Exact) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .lt) := by
  have Hx' := inbetween_bounds_not_Eq _ _ _ _ Hx Hl
  have h2 : ((2 : Int) : ℝ) ≤ (nb_steps : ℝ) := by exact_mod_cast (by omega : (2:Int) ≤ nb_steps)
  push_cast at h2
  refine .inbetween_Inexact .lt ⟨Hx'.1, ?_⟩ ?_
  · nlinarith [Hx'.2]
  · apply Rcompare_Lt
    nlinarith [Hx'.2]

/-- Coq `Bracket.middle_odd` (a `Lemma` in Coq). -/
theorem middle_odd (start step : ℝ) (nb_steps : Int) (k : Int)
    (Hk : 2 * k + 1 = nb_steps) :
    ((start + (k : ℝ) * step) + (start + ((k + 1 : Int) : ℝ) * step)) / 2 =
      start + (nb_steps : ℝ) / 2 * step := by
  subst Hk
  push_cast
  ring

/-- Coq `Bracket.inbetween_step_any_Mi_odd`. -/
theorem inbetween_step_any_Mi_odd (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (x : ℝ) (k : Int) (l : Ordering)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x
        (.loc_Inexact l))
    (Hk : 2 * k + 1 = nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact l) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k _ l Hx ⟨by omega, by omega⟩ ?_
  cases Hx with
  | inbetween_Inexact c _ hc =>
    rwa [middle_odd start step nb_steps k Hk] at hc

/-- Coq `Bracket.inbetween_step_Lo_Mi_Eq_odd`. -/
theorem inbetween_step_Lo_Mi_Eq_odd (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (x : ℝ) (k : Int)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x
        .loc_Exact)
    (Hk : 2 * k + 1 = nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .lt) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k _ .lt Hx ⟨by omega, by omega⟩ ?_
  cases Hx with
  | inbetween_Exact hx =>
    apply Rcompare_Lt
    rw [hx]
    have h2 : ((2 * k : Int) : ℝ) < (nb_steps : ℝ) := by exact_mod_cast (by omega : 2 * k < nb_steps)
    push_cast at h2
    nlinarith

/-- Coq `Bracket.inbetween_step_Hi_Mi_even`. -/
theorem inbetween_step_Hi_Mi_even (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (x : ℝ) (k : Int) (l : Location)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l)
    (Hl : l ≠ .loc_Exact) (Hk : 2 * k = nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .gt) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k _ .gt Hx ⟨by omega, by omega⟩ ?_
  apply Rcompare_Gt
  have Hx' := inbetween_bounds_not_Eq _ _ _ _ Hx Hl
  have h2 : ((2 * k : Int) : ℝ) = (nb_steps : ℝ) := by rw [Hk]
  push_cast at h2
  nlinarith [Hx'.1]

/-- Coq `Bracket.inbetween_step_Mi_Mi_even`. -/
theorem inbetween_step_Mi_Mi_even (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (x : ℝ) (k : Int)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x
        .loc_Exact)
    (Hk : 2 * k = nb_steps) :
    inbetween start (start + (nb_steps : ℝ) * step) x (.loc_Inexact .eq) := by
  refine inbetween_step_not_Eq start step nb_steps Hstep x k _ .eq Hx ⟨by omega, by omega⟩ ?_
  cases Hx with
  | inbetween_Exact hx =>
    apply Rcompare_Eq
    rw [hx]
    have h2 : ((2 * k : Int) : ℝ) = (nb_steps : ℝ) := by rw [Hk]
    push_cast at h2
    nlinarith

/-- Coq `Bracket.new_location_even`: new location when an interval split into
    an *even* number `nb_steps` of subintervals contains the real in its
    `k`-th piece at location `l`.  (The kernel's 2-argument
    `LCC.Flocq.new_location_even` is this at `l = loc_Exact`.) -/
def new_location_even (nb_steps k : Int) (l : Location) : Location :=
  if k = 0 then
    match l with
    | .loc_Exact => l
    | _ => .loc_Inexact .lt
  else
    .loc_Inexact
      (match Zcompare (2 * k) nb_steps with
       | .lt => .lt
       | .eq => match l with
                | .loc_Exact => .eq
                | _ => .gt
       | .gt => .gt)

/-- Coq `Bracket.new_location_even_correct` (`Z.even nb_steps = true` is the
    arithmetic `nb_steps % 2 = 0`, per the Round_NE-wave convention). -/
theorem new_location_even_correct (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (He : nb_steps % 2 = 0)
    (x : ℝ) (k : Int) (l : Location) (Hk : 0 ≤ k ∧ k < nb_steps)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l) :
    inbetween start (start + (nb_steps : ℝ) * step) x (new_location_even nb_steps k l) := by
  unfold new_location_even
  by_cases Hk0 : k = 0
  · subst Hk0
    rw [if_pos rfl]
    have h0 : start + ((0 : Int) : ℝ) * step = start := by push_cast; ring
    have h1 : start + (((0 : Int) + 1 : Int) : ℝ) * step = start + step := by push_cast; ring
    rw [h0, h1] at Hx
    cases l with
    | loc_Exact =>
      cases Hx with
      | inbetween_Exact hx => exact .inbetween_Exact hx
    | loc_Inexact c =>
      exact inbetween_step_Lo_not_Eq start step nb_steps Hstep Hnb_steps x _ Hx (by simp)
  · rw [if_neg Hk0]
    cases hc : Zcompare (2 * k) nb_steps with
    | lt =>
      have h2 : 2 * k < nb_steps := Zcompare_eq_lt.mp hc
      exact inbetween_step_Lo start step nb_steps Hstep x k l Hx (by omega) (by omega)
    | eq =>
      have h2 : 2 * k = nb_steps := Zcompare_eq_eq.mp hc
      cases l with
      | loc_Exact => exact inbetween_step_Mi_Mi_even start step nb_steps Hstep Hnb_steps x k Hx h2
      | loc_Inexact c' =>
        exact inbetween_step_Hi_Mi_even start step nb_steps Hstep Hnb_steps x k _ Hx (by simp) h2
    | gt =>
      have h2 : nb_steps < 2 * k := Zcompare_eq_gt.mp hc
      exact inbetween_step_Hi start step nb_steps Hstep x k l Hx h2 Hk.2

/-- Coq `Bracket.new_location_odd`: as `new_location_even`, for an *odd*
    number of subintervals. -/
def new_location_odd (nb_steps k : Int) (l : Location) : Location :=
  if k = 0 then
    match l with
    | .loc_Exact => l
    | _ => .loc_Inexact .lt
  else
    .loc_Inexact
      (match Zcompare (2 * k + 1) nb_steps with
       | .lt => .lt
       | .eq => match l with
                | .loc_Inexact l => l
                | .loc_Exact => .lt
       | .gt => .gt)

/-- Coq `Bracket.new_location_odd_correct` (`Z.even nb_steps = false` is
    `nb_steps % 2 = 1`). -/
theorem new_location_odd_correct (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps) (Ho : nb_steps % 2 = 1)
    (x : ℝ) (k : Int) (l : Location) (Hk : 0 ≤ k ∧ k < nb_steps)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l) :
    inbetween start (start + (nb_steps : ℝ) * step) x (new_location_odd nb_steps k l) := by
  unfold new_location_odd
  by_cases Hk0 : k = 0
  · subst Hk0
    rw [if_pos rfl]
    have h0 : start + ((0 : Int) : ℝ) * step = start := by push_cast; ring
    have h1 : start + (((0 : Int) + 1 : Int) : ℝ) * step = start + step := by push_cast; ring
    rw [h0, h1] at Hx
    cases l with
    | loc_Exact =>
      cases Hx with
      | inbetween_Exact hx => exact .inbetween_Exact hx
    | loc_Inexact c =>
      exact inbetween_step_Lo_not_Eq start step nb_steps Hstep Hnb_steps x _ Hx (by simp)
  · rw [if_neg Hk0]
    cases hc : Zcompare (2 * k + 1) nb_steps with
    | lt =>
      have h2 : 2 * k + 1 < nb_steps := Zcompare_eq_lt.mp hc
      exact inbetween_step_Lo start step nb_steps Hstep x k l Hx (by omega) h2
    | eq =>
      have h2 : 2 * k + 1 = nb_steps := Zcompare_eq_eq.mp hc
      cases l with
      | loc_Exact => exact inbetween_step_Lo_Mi_Eq_odd start step nb_steps Hstep Hnb_steps x k Hx h2
      | loc_Inexact c' =>
        exact inbetween_step_any_Mi_odd start step nb_steps Hstep Hnb_steps x k c' Hx h2
    | gt =>
      have h2 : nb_steps < 2 * k + 1 := Zcompare_eq_gt.mp hc
      exact inbetween_step_Hi start step nb_steps Hstep x k l Hx (by omega) Hk.2

/-- Coq `Bracket.new_location`: dispatch on the parity of `nb_steps`
    (`Z.even nb_steps` is `nb_steps % 2 = 0`). -/
def new_location (nb_steps k : Int) (l : Location) : Location :=
  if nb_steps % 2 = 0 then new_location_even nb_steps k l
  else new_location_odd nb_steps k l

/-- Coq `Bracket.new_location_correct`. -/
theorem new_location_correct (start step : ℝ) (nb_steps : Int)
    (Hstep : 0 < step) (Hnb_steps : 1 < nb_steps)
    (x : ℝ) (k : Int) (l : Location) (Hk : 0 ≤ k ∧ k < nb_steps)
    (Hx : inbetween (start + (k : ℝ) * step) (start + ((k + 1 : Int) : ℝ) * step) x l) :
    inbetween start (start + (nb_steps : ℝ) * step) x (new_location nb_steps k l) := by
  unfold new_location
  by_cases He : nb_steps % 2 = 0
  · rw [if_pos He]
    exact new_location_even_correct start step nb_steps Hstep Hnb_steps He x k l Hk Hx
  · rw [if_neg He]
    exact new_location_odd_correct start step nb_steps Hstep Hnb_steps (by omega) x k l Hk Hx

/-- Lean-only bridge (the inline `replace … SpecFloat.new_location` step of
    Coq `Binary.v`, `Bdiv_correct_aux`/`Bsqrt_correct_aux`): the computable
    kernel's 2-argument `new_location` (LCC/Flocq/Round.lean, = Coq stdlib
    `SpecFloat.new_location`) is Bracket's at inner location `loc_Exact`. -/
theorem new_location_of_loc_Exact (nb_steps k : Int) :
    LCC.Flocq.new_location nb_steps k = new_location nb_steps k .loc_Exact := by
  unfold LCC.Flocq.new_location new_location
      LCC.Flocq.new_location_even new_location_even
      LCC.Flocq.new_location_odd new_location_odd
  by_cases He : nb_steps % 2 = 0 <;>
    by_cases Hk : k = 0 <;>
      simp [He, Hk] <;>
        rcases hc : Zcompare (2 * k) nb_steps <;>
          rcases hc' : Zcompare (2 * k + 1) nb_steps <;> simp_all

/-! ## Compatibility with translation — Coq section `Bracket_plus` -/

/-- Coq `Bracket.inbetween_plus_compat`. -/
theorem inbetween_plus_compat (d u x : ℝ) (l : Location) (t : ℝ)
    (h : inbetween d u x l) : inbetween (d + t) (u + t) (x + t) l := by
  cases h with
  | inbetween_Exact hx => exact .inbetween_Exact (by rw [hx])
  | inbetween_Inexact c hb hc =>
    refine .inbetween_Inexact c ⟨by linarith [hb.1], by linarith [hb.2]⟩ ?_
    rw [show (d + t + (u + t)) / 2 = (d + u) / 2 + t by ring, Rcompare_plus_r]
    exact hc

/-- Coq `Bracket.inbetween_plus_reg`. -/
theorem inbetween_plus_reg (d u x : ℝ) (l : Location) (t : ℝ)
    (h : inbetween (d + t) (u + t) (x + t) l) : inbetween d u x l := by
  have h' := inbetween_plus_compat _ _ _ _ (-t) h
  have K : ∀ y : ℝ, y + t + -t = y := fun y => by ring
  rwa [K, K, K] at h'

/-! ## Compatibility with scaling — Coq section `Fcalc_bracket_scale` -/

/-- Coq `Bracket.inbetween_mult_compat`. -/
theorem inbetween_mult_compat (d u x : ℝ) (l : Location) (s : ℝ) (Hs : 0 < s)
    (h : inbetween d u x l) : inbetween (d * s) (u * s) (x * s) l := by
  cases h with
  | inbetween_Exact hx => exact .inbetween_Exact (by rw [hx])
  | inbetween_Inexact c hb hc =>
    refine .inbetween_Inexact c
      ⟨mul_lt_mul_of_pos_right hb.1 Hs, mul_lt_mul_of_pos_right hb.2 Hs⟩ ?_
    rw [show (d * s + u * s) / 2 = (d + u) / 2 * s by ring, Rcompare_mult_r Hs]
    exact hc

/-- Coq `Bracket.inbetween_mult_reg`. -/
theorem inbetween_mult_reg (d u x : ℝ) (l : Location) (s : ℝ) (Hs : 0 < s)
    (h : inbetween (d * s) (u * s) (x * s) l) : inbetween d u x l := by
  have h' := inbetween_mult_compat _ _ _ _ _ (inv_pos.mpr Hs) h
  have K : ∀ y : ℝ, y * s * s⁻¹ = y := fun y => by field_simp
  rwa [K, K, K] at h'

/-! ## Bracketing between consecutive floats — Coq section
    `Fcalc_bracket_generic` (`beta` is the section's variable). -/

variable (beta : Radix)

/-- Coq `Bracket.inbetween_float`: `x` sits between the consecutive floats
    `⟨m, e⟩` and `⟨m + 1, e⟩` as described by `l`. -/
def inbetween_float (m e : Int) (x : ℝ) (l : Location) : Prop :=
  inbetween (F2R (⟨m, e⟩ : FlocqFloat beta)) (F2R (⟨m + 1, e⟩ : FlocqFloat beta)) x l

/-- Coq `Bracket.inbetween_float_bounds`. -/
theorem inbetween_float_bounds (x : ℝ) (m e : Int) (l : Location)
    (h : inbetween_float beta m e x l) :
    F2R (⟨m, e⟩ : FlocqFloat beta) ≤ x ∧ x < F2R (⟨m + 1, e⟩ : FlocqFloat beta) :=
  inbetween_bounds _ _ (F2R_lt beta e m (m + 1) (by omega)) x l h

/-- Coq `Bracket.inbetween_int`: `x` sits between the consecutive integers
    `m` and `m + 1` as described by `l`. -/
def inbetween_int (m : Int) (x : ℝ) (l : Location) : Prop :=
  inbetween (m : ℝ) ((m + 1 : Int) : ℝ) x l

/-- Coq `Bracket.inbetween_float_new_location`: dividing the mantissa by
    `beta^k` (raising the exponent by `k`) relocates via `new_location`.
    (Coq `Z.div`/`Z.modulo` are Lean `/`/`%` = `ediv`/`emod`; they agree
    since the divisor `beta^k` is positive.) -/
theorem inbetween_float_new_location (x : ℝ) (m e : Int) (l : Location) (k : Int)
    (Hk : 0 < k) (Hx : inbetween_float beta m e x l) :
    inbetween_float beta (m / Zpower beta.val k) (e + k) x
      (new_location (Zpower beta.val k) (m % Zpower beta.val k) l) := by
  set p := Zpower beta.val k with hp_def
  have hp0 : 0 < p := Zpower_gt_0 beta k Hk.le
  have hp1 : 1 < p := Zpower_gt_1 beta k Hk
  -- `F2R ⟨m', e + k⟩ = F2R ⟨m' * p, e⟩`
  have Hr : ∀ m' : Int, F2R (⟨m', e + k⟩ : FlocqFloat beta) =
      F2R (⟨m' * p, e⟩ : FlocqFloat beta) := by
    intro m'
    rw [F2R_change_exp beta e m' (e + k) (by omega), show e + k - e = k by ring]
  -- the split of `⟨m, e⟩` along the division
  have hdm : (m / p) * p + m % p = m := by
    rw [Int.mul_comm]
    exact Int.mul_ediv_add_emod m p
  have hR : ((m / p : Int) : ℝ) * (p : ℝ) + ((m % p : Int) : ℝ) = (m : ℝ) := by
    exact_mod_cast hdm
  have e1 : F2R (⟨m, e⟩ : FlocqFloat beta) =
      F2R (⟨m / p * p, e⟩ : FlocqFloat beta) + ((m % p : Int) : ℝ) * bpow beta e := by
    unfold F2R
    simp only
    push_cast
    rw [← hR]
    ring
  have e2 : F2R (⟨m + 1, e⟩ : FlocqFloat beta) =
      F2R (⟨m / p * p, e⟩ : FlocqFloat beta) + ((m % p + 1 : Int) : ℝ) * bpow beta e := by
    unfold F2R
    simp only
    push_cast
    rw [← hR]
    ring
  have e3 : F2R (⟨m / p + 1, e + k⟩ : FlocqFloat beta) =
      F2R (⟨m / p * p, e⟩ : FlocqFloat beta) + (p : ℝ) * bpow beta e := by
    rw [Hr]
    unfold F2R
    simp only
    push_cast
    ring
  unfold inbetween_float at Hx ⊢
  rw [e1, e2] at Hx
  rw [Hr, e3]
  exact new_location_correct (F2R (⟨m / p * p, e⟩ : FlocqFloat beta)) (bpow beta e) p
    (bpow_gt_0 beta e) hp1 x (m % p) l
    ⟨Int.emod_nonneg m (by omega), Int.emod_lt_of_pos m hp0⟩ Hx

/-- Coq `Bracket.inbetween_float_new_location_single`: the `k = 1` case. -/
theorem inbetween_float_new_location_single (x : ℝ) (m e : Int) (l : Location)
    (Hx : inbetween_float beta m e x l) :
    inbetween_float beta (m / beta.val) (e + 1) x
      (new_location beta.val (m % beta.val) l) := by
  have h := inbetween_float_new_location beta x m e l 1 (by omega) Hx
  rwa [Zpower_1 beta] at h

/-- Coq `Bracket.inbetween_float_ex`. -/
theorem inbetween_float_ex (m e : Int) (l : Location) :
    ∃ x, inbetween_float beta m e x l :=
  inbetween_ex _ _ l (F2R_lt beta e m (m + 1) (by omega))

/-- Coq `Bracket.inbetween_float_unique`. -/
theorem inbetween_float_unique (x : ℝ) (e m : Int) (l : Location) (m' : Int)
    (l' : Location) (H : inbetween_float beta m e x l)
    (H' : inbetween_float beta m' e x l') : m = m' ∧ l = l' := by
  have h1 := inbetween_float_bounds beta x m e l H
  have h2 := inbetween_float_bounds beta x m' e l' H'
  have hm : m = m' := by
    have hlt1 : m < m' + 1 :=
      lt_F2R beta e m (m' + 1) (lt_of_le_of_lt h1.1 h2.2)
    have hlt2 : m' < m + 1 :=
      lt_F2R beta e m' (m + 1) (lt_of_le_of_lt h2.1 h1.2)
    omega
  subst hm
  exact ⟨rfl, inbetween_unique _ _ x l l' H H'⟩

end Bracket

end

end LCC.Flocq
