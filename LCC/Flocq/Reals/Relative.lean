/-
  LCC — Lean C Compiler
  Port of the FLT relative-error conversion theorem from Flocq
  `Prop/Relative.v`.

  The proof is factored through the existing real-valued APIs:
  `error_lt_ulp` supplies the rounding error, while `ulp_FLT_le` supplies
  the FLT ulp bound above the gradual-underflow threshold.
-/

import LCC.Flocq.Reals.FLT_ulp

namespace LCC.Flocq

noncomputable section

/-! ## Relative-error conversion -/

private theorem relative_error_lt_conversion
    (beta : Radix) (fexp : Int → Int) [Valid_exp fexp]
    (rnd : ℝ → Int) [Valid_rnd rnd] (x b : ℝ) (hb : 0 < b)
    (herror : x ≠ 0 →
      |round beta fexp rnd x - x| < b * |x|) :
    ∃ eps, |eps| < b ∧ round beta fexp rnd x = x * (1 + eps) := by
  by_cases hx : x = 0
  · refine ⟨0, ?_, ?_⟩
    · simpa using hb
    · rw [hx, round_0]
      ring
  · let eps : ℝ := (round beta fexp rnd x - x) / x
    refine ⟨eps, ?_, ?_⟩
    · dsimp [eps]
      rw [abs_div]
      exact (div_lt_iff₀ (abs_pos.mpr hx)).2 (herror hx)
    · dsimp [eps]
      field_simp [hx]
      ring

/-! ## FLT -/

/-- Coq `Relative.relative_error_FLT_ex`.

Above `bpow (emin + prec - 1)`, every valid rounding function in the FLT
format has a relative-error witness bounded by `bpow (-prec + 1)`. -/
theorem relative_error_FLT_ex
    (beta : Radix) (emin prec : Int) [Prec_gt_0 prec]
    (rnd : ℝ → Int) [Valid_rnd rnd] (x : ℝ)
    (hx : bpow beta (emin + prec - 1) ≤ |x|) :
    ∃ eps, |eps| < bpow beta (-prec + 1) ∧
      round beta (FLT_exp emin prec) rnd x = x * (1 + eps) := by
  apply relative_error_lt_conversion beta (FLT_exp emin prec) rnd x
    (bpow beta (-prec + 1)) (bpow_gt_0 beta _)
  intro hx0
  have herr := error_lt_ulp beta (FLT_exp emin prec) rnd x hx0
  have hulp := ulp_FLT_le beta emin prec x hx
  calc
    |round beta (FLT_exp emin prec) rnd x - x| <
        |x| * bpow beta (1 - prec) := herr.trans_le hulp
    _ = bpow beta (-prec + 1) * |x| := by
      rw [show (1 - prec : Int) = -prec + 1 by ring]
      ring

end

end LCC.Flocq
