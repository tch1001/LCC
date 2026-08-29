/-
  LCC — Lean C Compiler
  Port of Flocq `Calc/Operations.v` (Flocq 4.2.2): exact arithmetic on
  unbounded float pairs — alignment, negation, absolute value, addition,
  subtraction, multiplication — and their `F2R` correctness lemmas.
  Complete port (every declaration of Operations.v).

  Source of truth: /home/degen2/lcc/flocq/Calc/Operations.v

  Conventions (on top of docs/progress/Flocq-Reals-substrate.md):
  - Everything lives in namespace `LCC.Flocq.Operations` (mirroring the Coq
    module): the computable kernel (LCC/Flocq/Round.lean) already defines
    radix-2 `Fplus`/`Fmult`/`Falign` on `Int × Int` in `LCC.Flocq`.
  - Coq's triple `(m1, m2, e)` (left-nested pairs) is Lean's right-nested
    `Int × Int × Int`; `Falign_spec`/`Falign_spec_exp` are stated with
    projections (`.1`, `.2.1`, `.2.2`) instead of `let '(...) := ...`
    destructuring (Coq's `snd` of the left-nested triple is our `.2.2`).
-/

import LCC.Flocq.Reals.Float_prop

namespace LCC.Flocq.Operations

noncomputable section

variable (beta : Radix)

/-- Coq `Operations.Falign`: bring two floats to their common (minimal)
    exponent, scaling the mantissa of the other one. -/
def Falign (f1 f2 : FlocqFloat beta) : Int × Int × Int :=
  if f1.Fexp ≤ f2.Fexp
  then (f1.Fnum, f2.Fnum * Zpower beta.val (f2.Fexp - f1.Fexp), f1.Fexp)
  else (f1.Fnum * Zpower beta.val (f1.Fexp - f2.Fexp), f2.Fnum, f2.Fexp)

/-- Coq `Operations.Falign_spec`: both aligned floats have the original
    values. -/
theorem Falign_spec (f1 f2 : FlocqFloat beta) :
    F2R f1 = F2R (⟨(Falign beta f1 f2).1, (Falign beta f1 f2).2.2⟩ : FlocqFloat beta) ∧
    F2R f2 = F2R (⟨(Falign beta f1 f2).2.1, (Falign beta f1 f2).2.2⟩ : FlocqFloat beta) := by
  obtain ⟨m1, e1⟩ := f1
  obtain ⟨m2, e2⟩ := f2
  unfold Falign
  by_cases he : e1 ≤ e2
  · rw [if_pos he]
    exact ⟨rfl, F2R_change_exp beta e1 m2 e2 he⟩
  · rw [if_neg he]
    exact ⟨F2R_change_exp beta e2 m1 e1 (by omega), rfl⟩

/-- Coq `Operations.Falign_spec_exp`: the common exponent is the minimum. -/
theorem Falign_spec_exp (f1 f2 : FlocqFloat beta) :
    (Falign beta f1 f2).2.2 = min f1.Fexp f2.Fexp := by
  obtain ⟨m1, e1⟩ := f1
  obtain ⟨m2, e2⟩ := f2
  unfold Falign
  by_cases he : e1 ≤ e2
  · rw [if_pos he]; simp only; omega
  · rw [if_neg he]; simp only; omega

/-- Coq `Operations.Fopp`. -/
def Fopp (f1 : FlocqFloat beta) : FlocqFloat beta :=
  ⟨-f1.Fnum, f1.Fexp⟩

/-- Coq `Operations.F2R_opp`: `F2R (Fopp f1) = -F2R f1`. -/
theorem F2R_opp (f1 : FlocqFloat beta) : F2R (Fopp beta f1) = -F2R f1 := by
  obtain ⟨m1, e1⟩ := f1
  exact F2R_Zopp beta m1 e1

/-- Coq `Operations.Fabs`. -/
def Fabs (f1 : FlocqFloat beta) : FlocqFloat beta :=
  ⟨|f1.Fnum|, f1.Fexp⟩

/-- Coq `Operations.F2R_abs`: `F2R (Fabs f1) = |F2R f1|`. -/
theorem F2R_abs (f1 : FlocqFloat beta) : F2R (Fabs beta f1) = |F2R f1| := by
  obtain ⟨m1, e1⟩ := f1
  exact F2R_Zabs beta m1 e1

/-- Coq `Operations.Fplus`: exact sum after alignment. -/
def Fplus (f1 f2 : FlocqFloat beta) : FlocqFloat beta :=
  let x := Falign beta f1 f2
  ⟨x.1 + x.2.1, x.2.2⟩

/-- Coq `Operations.F2R_plus`: `F2R (Fplus f1 f2) = F2R f1 + F2R f2`. -/
theorem F2R_plus (f1 f2 : FlocqFloat beta) :
    F2R (Fplus beta f1 f2) = F2R f1 + F2R f2 := by
  have h := Falign_spec beta f1 f2
  rw [h.1, h.2]
  unfold Fplus F2R
  simp only
  push_cast
  ring

/-- Coq `Operations.Fplus_same_exp`: adding two floats with the same
    exponent adds the mantissas. -/
theorem Fplus_same_exp (m1 m2 e : Int) :
    Fplus beta ⟨m1, e⟩ ⟨m2, e⟩ = (⟨m1 + m2, e⟩ : FlocqFloat beta) := by
  unfold Fplus Falign
  simp only [le_refl, if_pos, sub_self]
  rw [Zpower_of_nonneg _ le_rfl]
  simp

/-- Coq `Operations.Fexp_Fplus`: the exponent of the sum is the minimal
    exponent. -/
theorem Fexp_Fplus (f1 f2 : FlocqFloat beta) :
    (Fplus beta f1 f2).Fexp = min f1.Fexp f2.Fexp :=
  Falign_spec_exp beta f1 f2

/-- Coq `Operations.Fminus`. -/
def Fminus (f1 f2 : FlocqFloat beta) : FlocqFloat beta :=
  Fplus beta f1 (Fopp beta f2)

/-- Coq `Operations.F2R_minus`: `F2R (Fminus f1 f2) = F2R f1 - F2R f2`. -/
theorem F2R_minus (f1 f2 : FlocqFloat beta) :
    F2R (Fminus beta f1 f2) = F2R f1 - F2R f2 := by
  unfold Fminus
  rw [F2R_plus, F2R_opp]
  ring

/-- Coq `Operations.Fminus_same_exp`. -/
theorem Fminus_same_exp (m1 m2 e : Int) :
    Fminus beta ⟨m1, e⟩ ⟨m2, e⟩ = (⟨m1 - m2, e⟩ : FlocqFloat beta) := by
  unfold Fminus Fopp
  simp only
  rw [Fplus_same_exp]
  rfl

/-- Coq `Operations.Fmult`: exact product. -/
def Fmult (f1 f2 : FlocqFloat beta) : FlocqFloat beta :=
  ⟨f1.Fnum * f2.Fnum, f1.Fexp + f2.Fexp⟩

/-- Coq `Operations.F2R_mult`: `F2R (Fmult f1 f2) = F2R f1 * F2R f2`. -/
theorem F2R_mult (f1 f2 : FlocqFloat beta) :
    F2R (Fmult beta f1 f2) = F2R f1 * F2R f2 := by
  obtain ⟨m1, e1⟩ := f1
  obtain ⟨m2, e2⟩ := f2
  unfold Fmult F2R
  simp only
  rw [bpow_plus]
  push_cast
  ring

end

end LCC.Flocq.Operations
