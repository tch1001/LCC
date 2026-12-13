/- RV64 constant materialization. Consume four balanced 12-bit digits
   from the low end. The remaining prefix fits a nonnegative LUI and
   every signed ADDI immediate fits its physical field. -/
import LCC.RISCV.Asm

namespace LCC.RISCV.LargeConstant

inductive Step where
  | lui (hi : BitVec 20)
  | addi (lo : BitVec 12)
  | slli12
  deriving DecidableEq, Repr

def step (dst : Int64) : Step → Int64
  | .lui hi => (upper hi).signExtend 64
  | .addi lo => dst + lo.signExtend 64
  | .slli12 => dst <<< 12

def emit (dst : String) : Step → String
  | .lui hi => s!"\tlui\t{dst}, {hi.toNat}\n"
  | .addi lo => s!"\taddi\t{dst}, {dst}, {lo.toInt}\n"
  | .slli12 => s!"\tslli\t{dst}, {dst}, 12\n"

def high (n : Int64) := (n - (n.setWidth 12).signExtend 64) >>> 12

def expand (n : Int64) : List Step :=
  let a := high n
  let b := high a
  let c := high b
  [.lui ((high c).setWidth 20), .addi (c.setWidth 12),
   .slli12, .addi (b.setWidth 12), .slli12, .addi (a.setWidth 12), .slli12, .addi (n.setWidth 12)]

theorem compose (n : Int64) :
    (high n <<< 12) + (n.setWidth 12).signExtend 64 = n := by
  apply BitVec.eq_of_toNat_eq
  simp only [high, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_signExtend,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := n.isLt
  split <;> omega

private theorem high_bound (n : Int64) :
    (high n).toNat ≤ (n.toNat + 2048) / 4096 := by
  simp only [high, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_signExtend,
    BitVec.toNat_setWidth, BitVec.msb_eq_decide, decide_eq_true_eq, Nat.shiftRight_eq_div_pow]
  have := n.isLt
  split <;> omega

theorem high_four (n : Int64) :
    (high (high (high (high n)))).toNat < 2^19 := by
  have := n.isLt
  have h₁ := high_bound n
  have h₂ := high_bound (high n)
  have h₃ := high_bound (high (high n))
  have h₄ := high_bound (high (high (high n)))
  omega

private theorem lui (n : Int64) (h : n.toNat < 2^19) :
    (upper (n.setWidth 20)).signExtend 64 = n <<< 12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [upper, BitVec.toNat_signExtend, BitVec.msb_eq_decide, decide_eq_true_eq,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  split <;> omega

theorem expand_correct (n init : Int64) : (expand n).foldl step init = n := by
  have small := high_four n
  unfold expand
  generalize ha : high n = a at *
  generalize hb : high a = b at *
  generalize hc : high b = c at *
  simp only [List.foldl_cons, List.foldl_nil, step]
  rw [hb, hc, lui (high c) small, compose c, ← hc, compose b, ← hb, compose a, ← ha, compose n]

end LCC.RISCV.LargeConstant
