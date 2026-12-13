/-
  Correctness of the AArch64 load-immediate sequences. The bit-level proof
  handles arbitrary widths divisible by 16. The executable result uses the
  complete instruction prefix and arbitrary destination, initial registers
  and continuation.
-/
import LCC.AArch64.Immediate
import LCC.AArch64.AsmMove

namespace LCC.AArch64.Asmgen
open Asm
variable {w : Nat}

private theorem insert16_bit (x : BitVec w) (f : BitVec 16) (p i : Nat) (hi : i < w) :
    (insert16 x f p).getLsbD i =
      if p ≤ i ∧ i < p + 16 then f.getLsbD (i - p) else x.getLsbD i := by
  simp only [insert16, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    decide_eq_true hi, Bool.true_and]
  by_cases h : i < p
  · simp [h, Nat.not_le.mpr h]
  have hp : p ≤ i := by omega
  have hsub : i - p < w := by omega
  by_cases h' : i < p + 16
  · simp [h, hp, h', hsub, show i - p < 16 by omega]
  have hf : f.getLsbD (i - p) = false := by
    have h0 := BitVec.getLsbD_setWidth 16 f (i - p)
    simpa [show ¬i - p < 16 by omega] using h0
  simp [h, hp, h', hsub, hf, show ¬i - p < 16 by omega]

private theorem insert16_invert (neg : Bool) (x : BitVec w) (f : BitVec 16) (p : Nat) :
    insert16 (invert neg x) (invert neg f) p = invert neg (insert16 x f p) := by
  cases neg
  · rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [invert, if_true, BitVec.getLsbD_not, insert16_bit _ _ _ _ hi]
  split
  · simp [hi, show i - p < 16 by omega]
  · simp [hi]

private theorem insert16_empty (f : BitVec 16) (p : Nat) :
    insert16 (0 : BitVec w) f p = (f.setWidth w <<< p) := by
  simp [insert16]

private def patch (x : BitVec w) : List Fragment → BitVec w
  | [] => x
  | (f, p) :: fs => patch (insert16 x f p) fs

private theorem patch_bit (x : BitVec w) (i : Nat) (hi : i < w) (n p : Nat)
    (x0 : BitVec w) (hend : i < p + 16 * n)
    (hzero : p ≤ i → x0.getLsbD i = false) :
    (patch x0 (decompose_int x n p)).getLsbD i =
      if i < p then x0.getLsbD i else x.getLsbD i := by
  induction n generalizing p x0 with
  | zero => simp [decompose_int, patch, show i < p by omega]
  | succ n ih =>
      have hend' : i < p + 16 + 16 * n := by omega
      simp only [decompose_int]
      split
      next hz =>
        rw [ih (p + 16) x0 hend' (fun h => hzero (by omega))]
        by_cases h : i < p
        · simp [h, show i < p + 16 by omega]
        by_cases h' : i < p + 16
        · have hf := congrArg (fun v : BitVec 16 => v.getLsbD (i - p)) hz
          simp only [BitVec.getLsbD_extractLsb', show i - p < 16 by omega,
            show p + (i - p) = i by omega, decide_true, Bool.true_and] at hf
          simp [h, h', hzero (by omega), hf]
        · simp [h, h']
      next =>
        simp only [patch]
        rw [ih (p + 16) _ hend' (by
          intro h
          rw [insert16_bit _ _ _ _ hi, if_neg (by omega)]
          exact hzero (by omega))]
        rw [insert16_bit _ _ _ _ hi]
        by_cases h : i < p
        · simp [h, Nat.not_le.mpr h, show i < p + 16 by omega]
        by_cases h' : i < p + 16
        · simp [h, h', show p ≤ i by omega,
            show i - p < 16 by omega, show p + (i - p) = i by omega]
        · simp [h, h']

private theorem patch_correct (x : BitVec w) (hw : 16 ∣ w) :
    patch 0 (decompose_int x (w / 16) 0) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [patch_bit x i hi _ _ _ (by omega) (by simp)]
  simp

private theorem insert_value (sz : Isize) (x : BitVec sz.width) (f : BitVec 16) (p : Nat) :
    insert_in_reg sz (sz.value x) f p = sz.value (insert16 x f p) := by cases sz <;> rfl

private theorem loadimm_k_correct (sz : Isize) (rd : Ireg) (neg : Bool)
    (fs : List Fragment) (k : Code) (rs : Regset) (x : BitVec sz.width)
    (h : rs (.IR rd) = sz.value (invert neg x)) :
    ∃ rs', Executes exec_move (loadimm_k sz rd neg fs k) rs k rs' ∧
      Effect rs rd (sz.value (invert neg (patch x fs))) rs' := by
  induction fs generalizing rs x with
  | nil => exact ⟨rs, .done _ _, h, fun _ _ _ => rfl⟩
  | cons a fs ih =>
      obtain ⟨f, p⟩ := a
      have e := write_effect rs rd (sz.value (invert neg (insert16 x f p)))
      obtain ⟨rs', run, result⟩ := ih _ _ e.result
      refine ⟨rs', .step ?_ run, e.trans result⟩
      simp only [exec_move, h, insert_value, insert16_invert]

private theorem loadimm_plan_correct (sz : Isize) (rd : Ireg) (neg : Bool)
    (fs : List Fragment) (k : Code) (rs : Regset) :
    ∃ rs', Executes exec_move (loadimm_plan sz rd neg fs k) rs k rs' ∧
      Effect rs rd (sz.value (invert neg (patch 0 fs))) rs' := by
  cases fs with
  | nil =>
      refine ⟨_, .step ?_ (.done _ _), write_effect rs rd _⟩
      cases neg <;> simp [loadimm_first, exec_move, patch, invert]
  | cons a fs =>
      obtain ⟨f, p⟩ := a
      have e := write_effect rs rd (sz.value (invert neg (insert16 0 f p)))
      obtain ⟨rs', run, result⟩ := loadimm_k_correct sz rd neg fs k _ _ e.result
      refine ⟨rs', .step ?_ run, e.trans result⟩
      rw [insert16_empty]
      cases neg <;> rfl

theorem loadimm_correct (sz : Isize) (rd : Ireg) (n : BitVec sz.width)
    (k : Code) (rs : Regset) :
    ∃ rs', Executes exec_move (loadimm sz rd n k) rs k rs' ∧ Effect rs rd (sz.value n) rs' := by
  have hw : 16 ∣ sz.width := by cases sz <;> decide
  simp only [loadimm]
  split
  · simpa only [patch_correct n hw, invert, Bool.false_eq_true, if_false] using
      loadimm_plan_correct sz rd false (decompose_int n (sz.width / 16) 0) k rs
  · simpa only [patch_correct (~~~n) hw, invert, if_true, BitVec.not_not] using
      loadimm_plan_correct sz rd true (decompose_int (~~~n) (sz.width / 16) 0) k rs

theorem loadimm32_correct (rd : Ireg) (n : Int32) (k : Code) (rs : Regset) :
    ∃ rs', Executes exec_move (loadimm32 rd n k) rs k rs' ∧ Effect rs rd (.Vint n) rs' := by
  unfold loadimm32
  split
  · refine ⟨_, .step ?_ (.done _ _), write_effect rs rd _⟩
    simp only [exec_move, ir0w, Val.or, I32.repr_unsigned]
    simp [I32.or, I32.zero, I32.repr]
  · exact loadimm_correct .W rd n k rs

theorem loadimm64_correct (rd : Ireg) (n : Int64) (k : Code) (rs : Regset) :
    ∃ rs', Executes exec_move (loadimm64 rd n k) rs k rs' ∧ Effect rs rd (.Vlong n) rs' := by
  unfold loadimm64
  split
  · refine ⟨_, .step ?_ (.done _ _), write_effect rs rd _⟩
    simp only [exec_move, ir0x, Val.orl, I64.repr_unsigned]
    simp [I64.or, I64.zero, I64.repr]
  · exact loadimm_correct .X rd n k rs

end LCC.AArch64.Asmgen
