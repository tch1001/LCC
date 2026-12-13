/-
  LCC — riscV/Asmgen.v, make_immed32/64 and loadimm32/64.
  The immediate fields are bounded by their physical width.
-/
import LCC.RISCV.Asm

namespace LCC.RISCV

def hi32 (n : Int32) : BitVec 20 :=
  ((n - (n.setWidth 12).signExtend 32) >>> 12).setWidth 20

def hi64 (n : Int64) : BitVec 20 :=
  ((n - (n.setWidth 12).signExtend 64) >>> 12).setWidth 20

def loadPair (d : Reg) (width : Width) (hi : BitVec 20) (lo : BitVec 12) : Code :=
  ⟨d, .lui width hi⟩ :: if lo = 0 then [] else [⟨d, .addi width lo⟩]

def loadimm32 (d : Reg) (n : Int32) : Code :=
  let lo := n.setWidth 12
  if n = lo.signExtend 32 then [⟨d, .load .w lo⟩]
  else loadPair d .w (hi32 n) lo

def loadimm64 (d : Reg) (n : Int64) : Code :=
  let lo := n.setWidth 12
  let hi := hi64 n
  if n = lo.signExtend 64 then [⟨d, .load .l lo⟩]
  else if n = (upper hi).signExtend 64 + lo.signExtend 64 then loadPair d .l hi lo
  else [⟨d, .li64 n⟩]

theorem make_immed32_sound (n : Int32) :
    upper (hi32 n) + (n.setWidth 12).signExtend 32 = n := by
  apply BitVec.eq_of_toNat_eq
  simp only [upper, hi32, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_signExtend,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := n.isLt
  split <;> omega

private theorem run_pair32 (d : Reg) (rs : Regs) (hi : BitVec 20) (lo : BitVec 12) :
    run (loadPair d .w hi lo) rs =
      rs.set d (.word (upper hi + lo.signExtend 32)) := by
  by_cases h : lo = 0
  · subst lo
    simp [loadPair, run, Rhs.eval]
  · simp only [loadPair, if_neg h, run, Rhs.eval, Regs.same, Regs.overwrite]
    rfl

private theorem run_pair64 (d : Reg) (rs : Regs) (hi : BitVec 20) (lo : BitVec 12) :
    run (loadPair d .l hi lo) rs =
      rs.set d (.long ((upper hi).signExtend 64 + lo.signExtend 64)) := by
  by_cases h : lo = 0
  · subst lo
    simp [loadPair, run, Rhs.eval]
  · simp only [loadPair, if_neg h, run, Rhs.eval, Regs.same, Regs.overwrite]
    rfl

@[simp] theorem loadimm32_correct (d : Reg) (rs : Regs) (n : Int32) :
    run (loadimm32 d n) rs = rs.set d (.word n) := by
  unfold loadimm32
  dsimp only
  split
  · rename_i h
    simp only [run, Rhs.eval, ← h]
  · rw [run_pair32, make_immed32_sound]

@[simp] theorem loadimm64_correct (d : Reg) (rs : Regs) (n : Int64) :
    run (loadimm64 d n) rs = rs.set d (.long n) := by
  unfold loadimm64
  dsimp only
  split
  · rename_i h
    simp only [run, Rhs.eval, ← h]
  · split
    · rename_i h
      rw [run_pair64, ← h]
    · rfl

end LCC.RISCV
