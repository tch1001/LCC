/- LCC — correctness of the selected register operations and lowering.
   Assumes only integer/undefined arguments, expressed by the Datum type. -/
import LCC.RISCV.Op

namespace LCC.RISCV

private theorem bool_toVal (b : Bool) : (boolWord b).toVal = Val.of_optbool (some b) := by
  cases b <;> rfl

private theorem bool_toVal' (b : Bool) : (boolWord b).toVal = Val.of_bool b := by
  cases b <;> rfl

private theorem invertBool (b : Bool) :
    aluValue .w .xor (boolWord b) (.word 1) = boolWord (!b) := by
  cases b <;> rfl

theorem run_binaryCode (op : Binary) (d r : Reg) (rs : Regs) :
    run (binaryCode d r op) rs = rs.set d (op.eval (rs d) (rs r)) := by
  cases op with
  | alu => rfl
  | cmp width u c =>
    cases c <;> simp only [binaryCode, run, Rhs.eval, Regs.same, Regs.overwrite, Binary.eval]
    all_goals
      congr 1
      cases width <;> cases u <;> cases rs d <;> cases rs r <;>
        first | rfl | exact invertBool _

private theorem zeroExtend32 (x : Int32) :
    I64.shru' (I64.shl' (I64.repr (I32.signed x)) 32) 32 = I64.repr (I32.unsigned x) := by
  change ((x.signExtend 64 <<< (32 : Nat)) >>> (32 : Nat)) = BitVec.ofInt 64 x.toNat
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_signExtend,
    BitVec.toNat_setWidth, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split <;> omega

theorem run_unaryCode (op : Unary) (d : Reg) (rs : Regs) :
    run (unaryCode d op) rs = rs.set d (op.eval (rs d)) := by
  cases op <;> (try cases ‹Width›) <;>
    simp only [unaryCode, run, Rhs.eval, Regs.same, Regs.overwrite] <;>
    apply congrArg (rs.set d) <;> cases rs d
  case cast8s.word n =>
    exact congrArg Datum.word (I32.sign_ext_shr_shl 8 n (by decide) (by decide)).symm
  case cast8u.word n =>
    exact congrArg Datum.word (I32.zero_ext_shru_shl 8 n (by decide) (by decide)).symm
  case cast16s.word n =>
    exact congrArg Datum.word (I32.sign_ext_shr_shl 16 n (by decide) (by decide)).symm
  case cast16u.word n =>
    exact congrArg Datum.word (I32.zero_ext_shru_shl 16 n (by decide) (by decide)).symm
  case neg.w.word n => exact congrArg Datum.word (I32.sub_zero_r n)
  case neg.l.long n => exact congrArg Datum.long (I64.sub_zero_r n)
  case unsigned.word n => exact congrArg Datum.long (zeroExtend32 n)
  all_goals rfl

theorem selectUnary_correct {op : Cminor.UnaryOperation} {u : Unary}
    (sel : selectUnary op = some u) (x : Datum) :
    Cminor.eval_unop op x.toVal = some (u.eval x).toVal := by
  cases op <;> simp [selectUnary] at sel <;> subst u <;> cases x <;> rfl

set_option maxHeartbeats 1000000 in
theorem selectBinary_correct {op : Cminor.BinaryOperation} {b : Binary}
    (sel : selectBinary op = some b) (x y : Datum) (m : Mem) :
    Val.maketotal (Cminor.eval_binop op x.toVal y.toVal m) = (b.eval x y).toVal := by
  cases op <;> simp [selectBinary] at sel <;> subst b <;>
    cases x <;> cases y <;> first | rfl | exact (bool_toVal _).symm | exact (bool_toVal' _).symm | skip
  all_goals
    simp only [Cminor.eval_binop, Datum.toVal, Binary.eval, aluValue,
      Val.divs, Val.divu, Val.mods, Val.modu, Val.shl, Val.shr, Val.shru,
      Val.divls, Val.divlu, Val.modls, Val.modlu, Val.shll, Val.shrl, Val.shrlu]
    split <;> rfl

end LCC.RISCV
