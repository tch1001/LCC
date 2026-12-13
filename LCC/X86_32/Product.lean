/-
  LCC — Lean C Compiler
  IA32 multiplication using one unsigned widening product and two
  truncated cross products, expressed directly in register order.
-/
import LCC.Lib.Integers

namespace LCC.X86_32

private def low (x : Int32) : Int64 := I64.repr (I32.unsigned x)
private def high (x : Int32) : Int64 := I64.repr (I32.unsigned x * 2^32)

private theorem split (x y : Int32) : I64.ofwords x y = high x + low y := by
  rw [I64.ofwords_add]
  exact BitVec.ofInt_add ..

private theorem high_repr (z : Int) : high (I32.repr z) = I64.repr (z * 2^32) := by
  have hu : I32.unsigned (I32.repr z) = z % 2^32 := by
    simp [I32.unsigned, I32.repr, BitVec.toNat_ofInt]
    omega
  unfold high
  rw [hu]
  apply BitVec.eq_of_toInt_eq
  simp only [I64.repr, BitVec.toInt_ofInt]
  have h : z % 2^32 * 2^32 = z * 2^32 - z / 2^32 * (2^64 : Nat) := by omega
  rw [h, Int.sub_mul_bmod_self_right]

private theorem high_mul (x y : Int32) : high (I32.mul x y) = high x * low y := by
  have h : I32.mul x y = I32.repr (I32.unsigned x * I32.unsigned y) := by
    rw [show I32.repr (I32.unsigned x * I32.unsigned y) =
      I32.repr (I32.unsigned x) * I32.repr (I32.unsigned y) from BitVec.ofInt_mul ..,
      I32.repr_unsigned, I32.repr_unsigned]
    rfl
  rw [h, high_repr, Int.mul_right_comm]
  exact BitVec.ofInt_mul ..

private theorem high_add (x y : Int32) : high (I32.add x y) = high x + high y := by
  have h : I32.add x y = I32.repr (I32.unsigned x + I32.unsigned y) := by
    rw [show I32.repr (I32.unsigned x + I32.unsigned y) =
      I32.repr (I32.unsigned x) + I32.repr (I32.unsigned y) from BitVec.ofInt_add ..,
      I32.repr_unsigned, I32.repr_unsigned]
    rfl
  rw [h, high_repr, Int.add_mul]
  exact BitVec.ofInt_add ..

private theorem high_high (x y : Int32) : high x * high y = (0#64) := by
  unfold high I64.repr
  have reorder (a b : Int) : a * 2^32 * (b * 2^32) = (a*b) * (2^32 * 2^32) := by ac_rfl
  rw [← BitVec.ofInt_mul, reorder, BitVec.ofInt_mul]
  have hz : BitVec.ofInt 64 (2^32 * 2^32) = (0#64) := by decide
  rw [hz, BitVec.mul_zero]

private theorem low_low (x y : Int32) :
    low x * low y = high (I32.mulhu x y) + low (I32.mul x y) := by
  rw [← split, ← I64.mul'_mulhu]
  exact (BitVec.ofInt_mul ..).symm

/-- The EDX:EAX output of the unsigned MUL plus the two low halves of
    IMUL is exactly the low 64 bits of the full product. -/
theorem decompose_product (xh xl yh yl : Int32) :
    I64.mul (I64.ofwords xh xl) (I64.ofwords yh yl) =
      I64.ofwords (I32.add (I32.mulhu xl yl) (I32.add (I32.mul xh yl) (I32.mul yh xl)))
        (I32.mul xl yl) := by
  unfold I64.mul
  rw [split, split, split, BitVec.add_mul, BitVec.mul_add, BitVec.mul_add,
    high_high, BitVec.zero_add, BitVec.mul_comm (low xl) (high yh),
    ← high_mul, ← high_mul, low_low, high_add, high_add]
  ac_rfl

end LCC.X86_32
