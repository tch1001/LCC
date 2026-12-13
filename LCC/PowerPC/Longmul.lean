/-
  Architecture-independent identities for the two-word product, adapted
  from the private arithmetic proofs in LCC/X86/SplitLongproof.lean. Only
  LCC.Lib.Integers is required. There is no pointer-width hypothesis.
-/
import LCC.Lib.Integers

namespace LCC.PowerPC.Long

private def low64 (x : Int32) : Int64 := x.setWidth 64

private def high64 (x : Int32) : Int64 := x.setWidth 64 <<< 32

private theorem mul'_eq_low64 (x y : Int32) :
    I64.mul' x y = low64 x * low64 y := by
  unfold I64.mul' I64.repr I32.unsigned low64
  rw [BitVec.ofInt_mul]
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp

/-- Unsigned value of the zero-extended low half. -/
private theorem toNat_low64 (x : Int32) : (low64 x).toNat = x.toNat := by
  simp only [low64, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

/-- Unsigned value of a word placed in the high half: no wraparound occurs. -/
private theorem toNat_high64 (x : Int32) : (high64 x).toNat = x.toNat * 2 ^ 32 := by
  simp only [high64, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq]
  have hx : x.toNat % 2 ^ 64 = x.toNat :=
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
  rw [hx]
  refine Nat.mod_eq_of_lt ?_
  have hlt := x.isLt
  calc x.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
        (Nat.mul_lt_mul_right (by decide)).mpr hlt
    _ = 2 ^ 64 := by decide

private theorem high64_mul_high64 (x y : Int32) :
    high64 x * high64 y = (0#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_high64, toNat_high64, Nat.mul_mul_mul_comm]
  show (x.toNat * y.toNat) * (2 ^ 32 * 2 ^ 32) % 2 ^ 64 = 0
  rw [show (2:Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by decide, Nat.mul_mod_left]

private theorem high64_mul_low64 (x y : Int32) :
    high64 x * low64 y = high64 (I32.mul x y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, toNat_high64, toNat_low64, toNat_high64]
  show x.toNat * 2 ^ 32 * y.toNat % 2 ^ 64 = (x * y).toNat * 2 ^ 32
  rw [BitVec.toNat_mul, Nat.mul_right_comm x.toNat (2 ^ 32) y.toNat,
    show (2:Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right]

private theorem low64_mul_high64 (x y : Int32) :
    low64 x * high64 y = high64 (I32.mul x y) := by
  rw [BitVec.mul_comm, high64_mul_low64]
  show high64 (y * x) = high64 (x * y)
  rw [BitVec.mul_comm]

private theorem ofwords_sum (hi lo : Int32) :
    I64.ofwords hi lo = high64 hi + low64 lo := by
  apply BitVec.eq_of_toNat_eq
  have hlo : lo.toNat < 2 ^ 32 := lo.isLt
  have hhi : hi.toNat < 2 ^ 32 := hi.isLt
  have hsum : hi.toNat * 2 ^ 32 + lo.toNat < 2 ^ 64 := by
    have hle : hi.toNat * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : ((2:Nat) ^ 32 - 1) * 2 ^ 32 = 2 ^ 64 - 2 ^ 32 := by decide
    omega
  have hz : ((I64.ofwords hi lo).toNat : Int)
      = (hi.toNat : Int) * 2 ^ 32 + (lo.toNat : Int) := I64.ofwords_add' lo hi
  have hnat : (I64.ofwords hi lo).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
    omega
  rw [BitVec.toNat_add, toNat_high64, toNat_low64, hnat]
  exact (Nat.mod_eq_of_lt hsum).symm

/-- Placing a word in the high half is additive. -/
private theorem high64_add (a b : Int32) :
    high64 (I32.add a b) = high64 a + high64 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_high64, toNat_high64, toNat_high64]
  show (a + b).toNat * 2 ^ 32 = _
  rw [BitVec.toNat_add, ← Nat.add_mul,
    show (2:Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right]

private theorem add_shuffle (a b c d : Int64) : a + b + c + d = a + d + b + c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [BitVec.add_comm d (b + c), BitVec.add_assoc]

private theorem add_high_words (p : Int64) (c d : Int32) :
    I64.ofwords (I32.add (I32.add (I64.hiword p) c) d)
        (I64.loword p) = p + high64 c + high64 d := by
  have hp : high64 (I64.hiword p) + low64 (I64.loword p) = p := by
    rw [← ofwords_sum]
    exact I64.ofwords_recompose p
  rw [ofwords_sum, high64_add, high64_add, add_shuffle, hp]

private theorem add_reorder (a b p : Int64) :
    a + (b + p) = p + b + a := by
  rw [← BitVec.add_assoc, BitVec.add_comm (a + b) p,
    BitVec.add_comm a b, ← BitVec.add_assoc]

private theorem decompose_mul (hi₁ lo₁ hi₂ lo₂ : Int32) :
    I64.mul (I64.ofwords hi₁ lo₁) (I64.ofwords hi₂ lo₂) =
      I64.ofwords
        (I32.add
          (I32.add (I64.hiword (I64.mul' lo₁ lo₂)) (I32.mul lo₁ hi₂))
          (I32.mul hi₁ lo₂))
        (I64.loword (I64.mul' lo₁ lo₂)) := by
  unfold I64.mul
  rw [ofwords_sum hi₁ lo₁, ofwords_sum hi₂ lo₂]
  rw [BitVec.add_mul, BitVec.mul_add, BitVec.mul_add]
  rw [high64_mul_high64, high64_mul_low64, low64_mul_high64,
    ← mul'_eq_low64]
  rw [add_high_words]
  simp only [BitVec.zero_add]
  exact add_reorder _ _ _

theorem mul_words (xh xl yh yl : Int32) :
    I64.mul (I64.ofwords xh xl) (I64.ofwords yh yl) =
      I64.ofwords (I32.add (I32.add (I32.mulhu xl yl) (I32.mul xl yh)) (I32.mul xh yl))
        (I32.mul xl yl) := by
  rw [decompose_mul, I64.mul'_mulhu, I64.hi_ofwords, I64.lo_ofwords]

end LCC.PowerPC.Long
