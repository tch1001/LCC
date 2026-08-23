/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Defs.v` (Flocq 4.2.2): float pairs, `F2R`, and the
  abstract rounding predicates. Complete port (every declaration of Defs.v).

  Source of truth: /home/degen2/lcc/flocq/Core/Defs.v

  Conventions:
  - Coq `float beta` (record `{ Fnum : Z ; Fexp : Z }`) is `FlocqFloat beta`
    (`Float` clashes with core Lean's builtin float type); the projection
    names `Fnum`/`Fexp` are kept.
  - Coq's `F2R` unfolds to `IZR (Fnum f) * bpow beta (Fexp f)`; ours is the
    same via `bpow` from LCC/Flocq/Reals/Raux.lean.
-/

import LCC.Flocq.Reals.Raux

namespace LCC.Flocq

noncomputable section

/-! ## Floating-point pairs — Coq `Defs` section `Def` -/

/-- Coq `Defs.float`: an unbounded floating-point number `Fnum * beta ^ Fexp`.
    (`beta` is a phantom type parameter, exactly as in Coq.) -/
structure FlocqFloat (beta : Radix) where
  Fnum : Int
  Fexp : Int

/-- Coq `Defs.F2R`: the real value of a float pair. -/
def F2R {beta : Radix} (f : FlocqFloat beta) : ℝ :=
  (f.Fnum : ℝ) * bpow beta f.Fexp

/-! ## Requirements on a rounding mode — Coq `Defs` section `Def` -/

/-- Coq `Defs.round_pred_total`. -/
def round_pred_total (P : ℝ → ℝ → Prop) : Prop :=
  ∀ x, ∃ f, P x f

/-- Coq `Defs.round_pred_monotone`. -/
def round_pred_monotone (P : ℝ → ℝ → Prop) : Prop :=
  ∀ x y f g, P x f → P y g → x ≤ y → f ≤ g

/-- Coq `Defs.round_pred`. -/
def round_pred (P : ℝ → ℝ → Prop) : Prop :=
  round_pred_total P ∧ round_pred_monotone P

/-! ## Rounding predicates — Coq `Defs` section `RND` -/

/-- Coq `Defs.Rnd_DN_pt`: `f` is the round toward `-∞` of `x` in format `F`. -/
def Rnd_DN_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  F f ∧ f ≤ x ∧ ∀ g : ℝ, F g → g ≤ x → g ≤ f

/-- Coq `Defs.Rnd_UP_pt`: round toward `+∞`. -/
def Rnd_UP_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  F f ∧ x ≤ f ∧ ∀ g : ℝ, F g → x ≤ g → f ≤ g

/-- Coq `Defs.Rnd_ZR_pt`: round toward zero. -/
def Rnd_ZR_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  (0 ≤ x → Rnd_DN_pt F x f) ∧ (x ≤ 0 → Rnd_UP_pt F x f)

/-- Coq `Defs.Rnd_N_pt`: round to nearest. -/
def Rnd_N_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  F f ∧ ∀ g : ℝ, F g → |f - x| ≤ |g - x|

/-- Coq `Defs.Rnd_NG_pt`: round to nearest with generic tie-break relation `P`. -/
def Rnd_NG_pt (F : ℝ → Prop) (P : ℝ → ℝ → Prop) (x f : ℝ) : Prop :=
  Rnd_N_pt F x f ∧ (P x f ∨ ∀ f2 : ℝ, Rnd_N_pt F x f2 → f2 = f)

/-- Coq `Defs.Rnd_NA_pt`: round to nearest, ties away from zero. -/
def Rnd_NA_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  Rnd_N_pt F x f ∧ ∀ f2 : ℝ, Rnd_N_pt F x f2 → |f2| ≤ |f|

/-- Coq `Defs.Rnd_N0_pt`: round to nearest, ties toward zero. -/
def Rnd_N0_pt (F : ℝ → Prop) (x f : ℝ) : Prop :=
  Rnd_N_pt F x f ∧ ∀ f2 : ℝ, Rnd_N_pt F x f2 → |f| ≤ |f2|

end

end LCC.Flocq
