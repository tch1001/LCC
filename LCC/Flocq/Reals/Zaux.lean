/-
  LCC — Lean C Compiler
  Port of Flocq `Core/Zaux.v` (Flocq 4.2.2): integer auxiliary layer for the
  REAL-NUMBER side of Flocq (docs/flocq-strategy.md; first `flocq-reals` wave).

  Source of truth: /home/degen2/lcc/flocq/Core/Zaux.v

  Scope notes (overlap audit, 2026-08-23):
  - `cond_Zopp` already exists in the computable kernel (LCC/Flocq/Round.lean);
    we import and reuse it, adding only the lemmas about it that the reals side
    needs (`cond_Zopp_negb`, `abs_cond_Zopp`, `cond_Zopp_Zlt_bool`).
  - LCC/Lib/Zbits.lean has no overlap with this file (it covers `eqmod`,
    `testbit`, `Zsize` — none of which Zaux provides).
  - Dropped sections (not needed by the reals substrate this wave; see
    docs/progress/Flocq-Reals-substrate.md):
    `Zmissing` (`omega` covers it), `Proof_Irrelevance` (built into Lean),
    `Even_Odd` (Round_NE wave), `Div_Mod`/`Same_sign` (Calc wave),
    `Zeq_bool`/`Zle_bool`/`Zlt_bool`/`Zcompare` (Lean uses `decide` /
    `LCC.Flocq.Zcompare` from Binary.lean), `fast_pow_pos`/`faster_div`/`Iter`
    (computable-kernel concerns, kernel already has its own).

  Conventions: Coq `Z` is Lean `Int`; `Zpower` keeps Coq's semantics
  (`0` on negative exponents).
-/

import LCC.Flocq.Round
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LCC.Flocq

/-! ## Radix — Coq `Zaux.radix` -/

/-- Coq `Zaux.radix`: an integer radix, at least 2.
    Coq stores the boolean equation `Zle_bool 2 radix_val = true`; in Lean the
    `Prop` field enjoys definitional proof irrelevance, so `radix_val_inj` is
    immediate. -/
structure Radix where
  val : Int
  prop : 2 ≤ val

/-- Coq `Zaux.radix_val_inj`. -/
theorem radix_val_inj : ∀ {r1 r2 : Radix}, r1.val = r2.val → r1 = r2
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Coq `Zaux.radix2`: the only radix CompCert uses. -/
def radix2 : Radix := ⟨2, by norm_num⟩

variable (r : Radix)

/-- Coq `Zaux.radix_gt_0`. -/
theorem radix_gt_0 : 0 < r.val := lt_of_lt_of_le (by norm_num) r.prop

/-- Coq `Zaux.radix_gt_1`. -/
theorem radix_gt_1 : 1 < r.val := lt_of_lt_of_le (by norm_num) r.prop

/-! ## Integer powers — Coq `Zaux` section `Zpower`

    Coq's `Zpower : Z → Z → Z` returns `0` on negative exponents; Lean's `Int`
    only has `Monoid.npow`, so we define the Coq function explicitly. -/

/-- Coq `Z.pow` (`Zpower`), with Coq's convention `Zpower n e = 0` for `e < 0`. -/
def Zpower (n e : Int) : Int := if 0 ≤ e then n ^ e.toNat else 0

@[simp] theorem Zpower_of_nonneg {e : Int} (n : Int) (he : 0 ≤ e) :
    Zpower n e = n ^ e.toNat := if_pos he

@[simp] theorem Zpower_of_neg {e : Int} (n : Int) (he : e < 0) :
    Zpower n e = 0 := if_neg (not_le.mpr he)

/-- Coq `Zaux.Zpower_plus`: `0 ≤ k1 → 0 ≤ k2 → n^(k1+k2) = n^k1 * n^k2`. -/
theorem Zpower_plus (n k1 k2 : Int) (h1 : 0 ≤ k1) (h2 : 0 ≤ k2) :
    Zpower n (k1 + k2) = Zpower n k1 * Zpower n k2 := by
  rw [Zpower_of_nonneg n h1, Zpower_of_nonneg n h2,
      Zpower_of_nonneg n (by omega : (0:Int) ≤ k1 + k2),
      Int.toNat_add h1 h2, pow_add]

/-- Coq `Zaux.Zpower_gt_1`: `0 < p → 1 < r^p`. -/
theorem Zpower_gt_1 (p : Int) (hp : 0 < p) : 1 < Zpower r.val p := by
  rw [Zpower_of_nonneg _ hp.le]
  calc (1 : Int) < 2 ^ p.toNat := by
        have : 1 ≤ p.toNat := by omega
        calc (1:Int) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p.toNat := pow_le_pow_right₀ (by norm_num) this
  _ ≤ r.val ^ p.toNat := pow_le_pow_left₀ (by norm_num) r.prop _

/-- Coq `Zaux.Zpower_gt_0`: `0 ≤ p → 0 < r^p`. -/
theorem Zpower_gt_0 (p : Int) (hp : 0 ≤ p) : 0 < Zpower r.val p := by
  rw [Zpower_of_nonneg _ hp]
  exact pow_pos (radix_gt_0 r) _

/-- Coq `Zaux.Zpower_ge_0`: `0 ≤ r^e` (also for negative `e`, where it is `0`). -/
theorem Zpower_ge_0 (e : Int) : 0 ≤ Zpower r.val e := by
  unfold Zpower
  split
  · exact pow_nonneg (radix_gt_0 r).le _
  · exact le_refl 0

/-- Coq `Zaux.Zpower_le`: `e1 ≤ e2 → r^e1 ≤ r^e2`. -/
theorem Zpower_le (e1 e2 : Int) (h : e1 ≤ e2) :
    Zpower r.val e1 ≤ Zpower r.val e2 := by
  by_cases h1 : 0 ≤ e1
  · rw [Zpower_of_nonneg _ h1, Zpower_of_nonneg _ (h1.trans h)]
    exact pow_le_pow_right₀ (radix_gt_1 r).le (by omega)
  · rw [Zpower_of_neg _ (by omega : e1 < 0)]
    exact Zpower_ge_0 r e2

/-- Coq `Zaux.Zpower_lt`: `0 ≤ e2 → e1 < e2 → r^e1 < r^e2`. -/
theorem Zpower_lt (e1 e2 : Int) (h2 : 0 ≤ e2) (h : e1 < e2) :
    Zpower r.val e1 < Zpower r.val e2 := by
  by_cases h1 : 0 ≤ e1
  · rw [Zpower_of_nonneg _ h1, Zpower_of_nonneg _ h2]
    exact pow_lt_pow_right₀ (radix_gt_1 r) (by omega)
  · rw [Zpower_of_neg _ (by omega : e1 < 0)]
    exact Zpower_gt_0 r e2 h2

/-- Coq `Zaux.Zpower_lt_Zpower`: `r^(e1-1) < r^e2 → e1 ≤ e2`. -/
theorem Zpower_lt_Zpower (e1 e2 : Int)
    (h : Zpower r.val (e1 - 1) < Zpower r.val e2) : e1 ≤ e2 := by
  by_contra hlt
  exact absurd (Zpower_le r e2 (e1 - 1) (by omega)) (not_le.mpr h)

/-- Coq `Zaux.Zpower_gt_id`: `n < r^n`. -/
theorem Zpower_gt_id (n : Int) : n < Zpower r.val n := by
  by_cases h : 0 ≤ n
  · rw [Zpower_of_nonneg _ h]
    calc n = (n.toNat : Int) := by omega
    _ < 2 ^ n.toNat := by exact_mod_cast Nat.lt_two_pow_self
    _ ≤ r.val ^ n.toNat := pow_le_pow_left₀ (by norm_num) r.prop _
  · rw [Zpower_of_neg _ (by omega : n < 0)]; omega

/-! ## `cond_Zopp` lemmas — Coq `Zaux` section `cond_Zopp`
    (`cond_Zopp` itself lives in the kernel, LCC/Flocq/Round.lean). -/

/-- Coq `Zaux.cond_Zopp_0`. -/
theorem cond_Zopp_0 (sx : Bool) : cond_Zopp sx 0 = 0 := by
  cases sx <;> simp [cond_Zopp]

/-- Coq `Zaux.cond_Zopp_negb`: `cond_Zopp (!x) y = - cond_Zopp x y`. -/
theorem cond_Zopp_negb (x : Bool) (y : Int) :
    cond_Zopp (!x) y = -cond_Zopp x y := by
  cases x <;> simp [cond_Zopp]

/-- Coq `Zaux.abs_cond_Zopp`: `|cond_Zopp b m| = |m|`. -/
theorem abs_cond_Zopp (b : Bool) (m : Int) :
    |cond_Zopp b m| = |m| := by
  cases b <;> simp [cond_Zopp]

/-- Coq `Zaux.cond_Zopp_Zlt_bool`: `cond_Zopp (m <? 0) m = |m|`. -/
theorem cond_Zopp_Zlt_bool (m : Int) :
    cond_Zopp (decide (m < 0)) m = |m| := by
  by_cases h : m < 0
  · simp [cond_Zopp, h, abs_of_neg h]
  · simp [cond_Zopp, h, abs_of_nonneg (not_lt.mp h)]

end LCC.Flocq

