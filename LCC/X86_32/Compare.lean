/-
  LCC — Lean C Compiler
  Compare concrete integer words using the CompCert x86 flags. Only
  non-pointer inputs are used, so memory and pointer width do not affect
  either comparison.
-/
import LCC.X86.Asmgen

namespace LCC.X86_32

def intFlags (x y : Int32) : Asm.regset :=
  Asm.compare_ints (.Vint x) (.Vint y) (fun _ => .Vundef) Mem.empty

def flag (b : Bool) : Int32 := if b then I32.one else I32.zero

private theorem zeroFlag (x y : Int32) :
    intFlags x y (.CR .ZF) = .Vint (flag (I32.eq x y)) := by
  change Val.of_optbool (some (I32.eq x y)) = _
  cases I32.eq x y <;> rfl

private theorem carryFlag (x y : Int32) :
    intFlags x y (.CR .CF) = .Vint (flag (I32.ltu x y)) := by
  change Val.of_optbool (some (I32.ltu x y)) = _
  cases I32.ltu x y <;> rfl

private theorem signFlag (x y : Int32) :
    intFlags x y (.CR .SF) = .Vint (I32.negative (I32.sub x y)) := rfl

private theorem overflowFlag (x y : Int32) :
    intFlags x y (.CR .OF) = .Vint (I32.sub_overflow x y I32.zero) := rfl

private theorem flag_one (b : Bool) : I32.eq (flag b) I32.one = b := by cases b <;> decide
private theorem flag_zero (b : Bool) : I32.eq (flag b) I32.zero = !b := by cases b <;> decide

private theorem signedLE (x y : Int32) :
    (I32.lt x y || I32.eq x y) = !I32.lt y x := by
  unfold I32.lt I32.eq
  rw [← BitVec.sle_eq_slt_or_eq, BitVec.sle_eq_not_slt]

private theorem unsignedLE (x y : Int32) :
    (I32.ltu x y || I32.eq x y) = !I32.ltu y x := by
  have h : I32.eq x y = decide (x.toNat = y.toNat) := by
    by_cases he : x.toNat = y.toNat
    · simp [BitVec.eq_of_toNat_eq he, I32.eq_true]
    · have hne : x ≠ y := fun e => he (congrArg BitVec.toNat e)
      simp [I32.eq, he, hne]
  apply Bool.eq_iff_iff.mpr
  simp only [I32.ltu, h, BitVec.ult_eq_decide, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem signed_flags (c : Comparison) (x y : Int32) :
    Asm.eval_testcond (Asmgen.testcond_for_signed_comparison c) (intFlags x y) =
      some (I32.cmp c x y) := by
  have hlt : I32.xor (I32.sub_overflow x y I32.zero) (I32.negative (I32.sub x y)) =
      flag (I32.lt x y) := I32.lt_sub_overflow x y
  cases c <;> simp [Asm.eval_testcond, Asmgen.testcond_for_signed_comparison, I32.cmp,
    signFlag, overflowFlag, hlt, zeroFlag, flag_one, flag_zero, signedLE]
  rw [← Bool.not_or, signedLE, Bool.not_not]

theorem unsigned_flags (c : Comparison) (x y : Int32) :
    Asm.eval_testcond (Asmgen.testcond_for_unsigned_comparison c) (intFlags x y) =
      some (I32.cmpu c x y) := by
  cases c <;> simp [Asm.eval_testcond, Asmgen.testcond_for_unsigned_comparison, I32.cmpu,
    carryFlag, zeroFlag, flag_one, flag_zero, unsignedLE]
  rw [← Bool.not_or, unsignedLE, Bool.not_not]

end LCC.X86_32
