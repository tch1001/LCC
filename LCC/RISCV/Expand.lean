/- Width-indexed machine-register representation and comparison expansion.
   On RV64 both signed and unsigned 32-bit values arrive sign-extended. -/
import LCC.RISCV.Asm

namespace LCC.RISCV.Physical

abbrev Bits (t : Model) := BitVec t.xlen

def Represents (t : Model) (bits : Bits t) : Datum → Prop
  | .undef => True
  | .word n => bits = n.signExtend t.xlen
  | .long n => t.ptr64 = true ∧ bits = n.setWidth t.xlen

inductive First where
  | xor | slt | sltu
  deriving DecidableEq, Repr

inductive Last where
  | sltiuOne | sltuZero
  deriving DecidableEq, Repr

structure Comparison where
  first : First
  last : Option Last
  deriving DecidableEq, Repr

def expand : Test → Comparison
  | .seq => ⟨.xor, some .sltiuOne⟩
  | .sne => ⟨.xor, some .sltuZero⟩
  | .slt => ⟨.slt, none⟩
  | .sltu => ⟨.sltu, none⟩

def truth {n : Nat} (b : Bool) : BitVec n := if b then 1 else 0

def First.eval {n : Nat} (x y : BitVec n) : First → BitVec n
  | .xor => x ^^^ y
  | .slt => truth (x.slt y)
  | .sltu => truth (x.ult y)

def Last.eval {n : Nat} (x : BitVec n) : Last → BitVec n
  | .sltiuOne => truth (x.ult 1)
  | .sltuZero => truth ((0 : BitVec n).ult x)

def Comparison.eval {n : Nat} (c : Comparison) (x y : BitVec n) : BitVec n :=
  let dst := c.first.eval x y
  match c.last with
  | none => dst
  | some step => step.eval dst

def Comparison.emit (c : Comparison) (dst x y : String) : String :=
  let op := match c.first with | .xor => "xor" | .slt => "slt" | .sltu => "sltu"
  let first := s!"\t{op}\t{dst}, {x}, {y}\n"
  match c.last with
  | none => first
  | some .sltiuOne => first ++ s!"\tsltiu\t{dst}, {dst}, 1\n"
  | some .sltuZero => first ++ s!"\tsltu\t{dst}, x0, {dst}\n"

private theorem xor_seq {n : Nat} (hn : 0 < n) (x y : BitVec n) :
    (x ^^^ y).ult 1 = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, beq_iff_eq, ← BitVec.xor_eq_zero_iff (x := x) (y := y)]
  change (x ^^^ y).toNat < (1#n).toNat ↔ _
  rw [BitVec.toNat_one hn, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod]
  omega

private theorem xor_sne {n : Nat} (x y : BitVec n) :
    (0 : BitVec n).ult (x ^^^ y) = !(x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, Bool.not_eq_true', beq_eq_false_iff_ne]
  change (0#n).toNat < (x ^^^ y).toNat ↔ ¬x = y
  rw [← BitVec.xor_eq_zero_iff (x := x) (y := y), ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

private theorem sext_eq (x y : Int32) :
    (x.signExtend 64 == y.signExtend 64) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have eq := congrArg BitVec.toInt h
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)] at eq
    exact BitVec.eq_of_toInt_eq eq
  · intro h
    rw [h]

private theorem sext_slt (x y : Int32) :
    (x.signExtend 64).slt (y.signExtend 64) = x.slt y := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.slt_iff_toInt_lt,
      BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]

theorem sext_ult (x y : Int32) :
    (x.signExtend 64).ult (y.signExtend 64) = x.ult y := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, BitVec.ult_iff_toNat_lt]
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide, decide_eq_true_eq]
  split <;> split <;> omega

private theorem represents_truth (t : Model) (b : Bool) :
    Represents t (truth b) (boolWord b) := by
  cases t <;> cases b <;> rfl

def test {n : Nat} (x y : BitVec n) : Test → Bool
  | .seq => x == y
  | .sne => !(x == y)
  | .slt => x.slt y
  | .sltu => x.ult y

theorem expand_test {n : Nat} (hn : 0 < n) (x y : BitVec n) (op : Test) :
    (expand op).eval x y = truth (test x y op) := by
  cases op <;> simp only [expand, Comparison.eval, First.eval, Last.eval, test, xor_seq hn, xor_sne]

private theorem test_word (t : Model) (x y : Int32) (op : Test) :
    test (x.signExtend t.xlen) (y.signExtend t.xlen) op = test x y op := by
  cases t with
  | rv32 =>
    change test (x.signExtend 32) (y.signExtend 32) op = _
    rw [BitVec.signExtend_eq, BitVec.signExtend_eq]
  | rv64 =>
    change test (x.signExtend 64) (y.signExtend 64) op = _
    cases op <;> simp [test, sext_eq, sext_slt, sext_ult]

theorem expand_correct {t : Model} {x y : Bits t} {a b : Datum}
    (hx : Represents t x a) (hy : Represents t y b) (width : Width) (op : Test) :
    Represents t ((expand op).eval x y) (testValue width op a b) := by
  rw [expand_test (show 0 < t.xlen from by cases t <;> decide)]
  cases width <;> cases a <;> cases b <;> try exact True.intro
  · simp only [Represents] at hx hy
    subst x
    subst y
    rw [test_word]
    cases op <;> apply represents_truth
  · cases t with
    | rv32 => exact Bool.false_ne_true hx.1 |>.elim
    | rv64 =>
      obtain ⟨_, rfl⟩ := hx
      obtain ⟨_, rfl⟩ := hy
      cases op <;> apply represents_truth

end LCC.RISCV.Physical
