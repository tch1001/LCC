/-
  RISC-V I/M integer instructions over XLEN bits. The hardware defines
  division by zero and masks variable shift counts. CompCert may instead
  leave a value undefined on those inputs.
-/
import LCC.RISCV.TargetPrinter

namespace LCC.RISCV.Physical

def arithmetic {n : Nat} (x y : BitVec n) : Alu → BitVec n
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => if y == 0 then -1 else x.sdiv y
  | .divu => if y == 0 then -1 else x / y
  | .rem => x.srem y
  | .remu => x % y
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .sll => x <<< (y.toNat % n)
  | .sra => x.sshiftRight (y.toNat % n)
  | .srl => x >>> (y.toNat % n)

def alu (t : Model) (width : Width) (op : Alu) (x y : Bits t) : Bits t :=
  if t.ptr64 && width == .w && op.widthSensitive then
    (arithmetic (x.setWidth 32) (y.setWidth 32) op).signExtend t.xlen
  else arithmetic x y op

private theorem word_alu (t : Model) (op : Alu) (x y : Int32) :
    alu t .w op (x.signExtend t.xlen) (y.signExtend t.xlen) =
      (arithmetic x y op).signExtend t.xlen := by
  cases t with
  | rv32 =>
    change arithmetic (x.signExtend 32) (y.signExtend 32) op = (arithmetic x y op).signExtend 32
    simp
  | rv64 =>
    have lo (v : Int32) : (v.signExtend Model.rv64.xlen).setWidth 32 = v := by
      change (v.signExtend 64).setWidth 32 = v
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
      have := v.isLt
      split <;> omega
    cases op <;> simp only [alu, Alu.widthSensitive,
      show Model.rv64.ptr64 = true from rfl,
      beq_self_eq_true, Bool.and_true, Bool.and_false, if_true, Bool.false_eq_true, if_false,
      lo, arithmetic, BitVec.signExtend_and, BitVec.signExtend_or, BitVec.signExtend_xor]

private theorem shift32 (x : Int32) (h : I32.ltu x I32.iwordsize = true) :
    x.toNat % 32 = x.toNat := Nat.mod_eq_of_lt (BitVec.ult_iff_toNat_lt.mp h)

private theorem alu32 (t : Model) (x y : Int32) (op : Alu) :
    Represents t (alu t .w op (x.signExtend t.xlen) (y.signExtend t.xlen))
      (aluValue .w op (.word x) (.word y)) := by
  rw [word_alu]
  cases op <;> try rfl
  all_goals
    simp only [aluValue, Datum.toVal, Val.divs, Val.divu, Val.mods, Val.modu, Val.shl, Val.shr,
      Val.shru]
    split
    all_goals first | exact True.intro | rfl | skip
    all_goals
      first
      | rename_i h
        rw [arithmetic, shift32 _ h]
        rfl
      | rename_i h
        try simp only [Bool.or_eq_true, not_or] at h
        have hz : ¬ (y == 0) = true := by first | exact h.1 | exact h
        rw [arithmetic, if_neg hz]
        rfl

private theorem alu64 (x y : Int64) (op : Alu) :
    Represents .rv64 (arithmetic (n := 64) x y op) (aluValue .l op (.long x) (.long y)) := by
  cases op <;> try exact True.intro
  all_goals try exact ⟨rfl, rfl⟩
  all_goals
    simp only [aluValue, Datum.toVal, Val.divls, Val.divlu, Val.modls, Val.modlu]
    split
    all_goals first | exact True.intro | exact ⟨rfl, rfl⟩ | skip
    all_goals
      rename_i h
      try simp only [Bool.or_eq_true, not_or] at h
      have hz : ¬ (y == 0) = true := by first | exact h.1 | exact h
      rw [arithmetic, if_neg hz]
      exact ⟨rfl, rfl⟩

private theorem alu64_shift (x : Int64) (y : Int32) (op : Alu) :
    Represents .rv64 (arithmetic (n := 64) x (y.signExtend 64) op) (aluValue .l op (.long x) (.word y)) := by
  have count (h : I32.ltu y I64.iwordsize' = true) :
      (y.signExtend 64).toNat % 64 = (I64.repr (I32.unsigned y)).toNat := by
    have lt : y.toNat < 64 := BitVec.ult_iff_toNat_lt.mp h
    simp only [I64.repr, I32.unsigned, BitVec.toNat_signExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofInt, BitVec.msb_eq_decide, decide_eq_true_eq]
    split <;> omega
  cases op <;> try exact True.intro
  all_goals
    simp only [aluValue, Datum.toVal, Val.shll, Val.shrl, Val.shrlu]
    split
    · rename_i h
      rw [arithmetic, count h]
      exact ⟨rfl, rfl⟩
    · exact True.intro

theorem alu_correct {t : Model} {x y : Bits t} {a b : Datum}
    (hx : Represents t x a) (hy : Represents t y b) (width : Width) (op : Alu) :
    Represents t (alu t width op x y) (aluValue width op a b) := by
  cases width with
  | w =>
    cases a <;> cases b <;> try (cases op <;> exact True.intro)
    simp only [Represents] at hx hy
    subst x
    subst y
    exact alu32 t _ _ op
  | l =>
    cases a <;> cases b <;> try (cases op <;> exact True.intro)
    · cases t with
      | rv32 => exact (Bool.false_ne_true hx.1).elim
      | rv64 =>
        obtain ⟨_, rfl⟩ := hx
        simp only [Represents] at hy
        subst y
        exact alu64_shift _ _ op
    · cases t with
      | rv32 => exact (Bool.false_ne_true hx.1).elim
      | rv64 =>
        obtain ⟨_, rfl⟩ := hx
        obtain ⟨_, rfl⟩ := hy
        exact alu64 _ _ op

end LCC.RISCV.Physical
