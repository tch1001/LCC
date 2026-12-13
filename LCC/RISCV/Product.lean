/- The RV32 long product uses the high half of the unsigned low-word
   product and the low halves of the two cross products. -/
import LCC.Lib.Integers

namespace LCC.RISCV.SplitLong

private theorem wordNat (h l : Int32) :
    (I64.ofwords h l).toNat = h.toNat * 2^32 + l.toNat := by
  have eq := I64.ofwords_add' l h
  simp only [I64.unsigned, I32.unsigned] at eq
  exact_mod_cast eq

private theorem productNat (x y : Int32) :
    (x.toNat * y.toNat) % 2^64 =
      (I32.mulhu x y).toNat * 2^32 + (I32.mul x y).toNat := by
  have eq := congrArg BitVec.toNat (I64.mul'_mulhu x y)
  simp only [I64.mul', I64.repr, I32.unsigned, wordNat, BitVec.toNat_ofInt] at eq
  norm_cast at eq

private theorem expand (a b c d : Nat) :
    (a * 2^32 + b) * (c * 2^32 + d) =
    (a * c) * 2^64 + (a * d) * 2^32 + ((c * b) * 2^32 + b * d) := by
  simp only [Nat.add_mul, Nat.mul_add, show (2:Nat)^64 = 2^32 * 2^32 by decide]
  ac_rfl

theorem decompose_mul (xh xl yh yl : Int32) :
    I64.mul (I64.ofwords xh xl) (I64.ofwords yh yl) =
      I64.ofwords
        (I32.add (I32.add (I32.mul xh yl) (I32.mul yh xl)) (I32.mulhu xl yl))
        (I32.mul xl yl) := by
  apply BitVec.eq_of_toNat_eq
  have h := productNat xl yl
  have := (I32.mulhu xl yl).isLt
  have := (I32.mul xl yl).isLt
  simp only [I64.mul, I32.add, I32.mul, BitVec.toNat_mul, BitVec.toNat_add, wordNat, expand] at h ⊢
  omega

end LCC.RISCV.SplitLong
