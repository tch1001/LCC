/-
  LCC — register-only integer fragment of CompCert riscV/Asm.v.
  There is no stack, memory, PC or control transfer in a straight-line block.
  Registers hold the logical pre-expansion values. In particular, a Vint
  in RV64 denotes a sign-extended word, distinct from a Vlong.
-/
import LCC.RISCV.Conventions1
import LCC.Common.Values

namespace LCC.RISCV

/-- Integer locations available to the leaf compiler. Scratch temporaries
    and incoming arguments cannot alias by construction. -/
inductive Reg where
  | arg (n : Fin 8)
  | tmp (n : Fin 6)
  deriving DecidableEq, Repr

def Reg.mreg : Reg → MReg
  | .arg i => .int ⟨5 + i.val, by omega⟩
  | .tmp i => .int ⟨if i.val < 3 then i.val else i.val + 20, by split <;> omega⟩

theorem Reg.mreg_inj {r s : Reg} (h : r.mreg = s.mreg) : r = s := by
  cases r <;> cases s <;> simp [mreg, Fin.ext_iff] at * <;> (repeat' split at h) <;> omega

theorem Reg.callerSave (r : Reg) : r.mreg.isCalleeSave = false := by
  cases r with
  | arg i => exact (by decide : ∀ i, (Reg.arg i).mreg.isCalleeSave = false) i
  | tmp i => exact (by decide : ∀ i, (Reg.tmp i).mreg.isCalleeSave = false) i

/-- No constructor for addresses. The shared Val primitives below only
    see integers and Vundef, even when the target has 32-bit pointers. -/
inductive Datum where
  | undef
  | word (n : Int32)
  | long (n : Int64)
  deriving DecidableEq, Repr

def Datum.toVal : Datum → Val
  | .undef => .Vundef
  | .word n => .Vint n
  | .long n => .Vlong n

def Datum.project : Val → Datum
  | .Vint n => .word n
  | .Vlong n => .long n
  | _ => .undef

inductive Width where
  | w | l
  deriving DecidableEq, Repr

inductive Alu where
  | add | sub | mul | div | divu | rem | remu | and | or | xor | sll | sra | srl
  deriving DecidableEq, Repr

inductive Test where
  | seq | sne | slt | sltu
  deriving DecidableEq, Repr

/-- Right hand sides for the generated subset. When a source is the
    destination itself it is implicit. x0 sources are implicit in li and
    neg. The li64 pseudo-op can clobber x31 outside the modeled banks. -/
inductive Rhs where
  | mov (src : Reg)
  | load (width : Width) (lo : BitVec 12)
  | lui (width : Width) (hi : BitVec 20)
  | addi (width : Width) (lo : BitVec 12)
  | li64 (n : Int64)
  | mulhu32 (src : Reg)
  | alu (width : Width) (op : Alu) (src : Reg)
  | test (width : Width) (op : Test) (src : Reg) (swap : Bool)
  | xori (width : Width) (imm : BitVec 12)
  | neg (width : Width)
  | slliw (bits : Fin 32)
  | srliw (bits : Fin 32)
  | sraiw (bits : Fin 32)
  | cvtl2w | cvtw2l
  | sllil32 | srlil32
  deriving DecidableEq, Repr

def aluValue (width : Width) (op : Alu) (x y : Datum) : Datum :=
  let a := x.toVal
  let b := y.toVal
  Datum.project (match width, op with
    | .w, .add => Val.add a b
    | .w, .sub => Val.sub a b
    | .w, .mul => Val.mul a b
    | .w, .div => Val.maketotal (Val.divs a b)
    | .w, .divu => Val.maketotal (Val.divu a b)
    | .w, .rem => Val.maketotal (Val.mods a b)
    | .w, .remu => Val.maketotal (Val.modu a b)
    | .w, .and => Val.and a b
    | .w, .or => Val.or a b
    | .w, .xor => Val.xor a b
    | .w, .sll => Val.shl a b
    | .w, .sra => Val.shr a b
    | .w, .srl => Val.shru a b
    | .l, .add => Val.addl a b
    | .l, .sub => Val.subl a b
    | .l, .mul => Val.mull a b
    | .l, .div => Val.maketotal (Val.divls a b)
    | .l, .divu => Val.maketotal (Val.divlu a b)
    | .l, .rem => Val.maketotal (Val.modls a b)
    | .l, .remu => Val.maketotal (Val.modlu a b)
    | .l, .and => Val.andl a b
    | .l, .or => Val.orl a b
    | .l, .xor => Val.xorl a b
    | .l, .sll => Val.shll a b
    | .l, .sra => Val.shrl a b
    | .l, .srl => Val.shrlu a b)

def boolWord (b : Bool) := Datum.word (if b then I32.one else I32.zero)

def testValue (width : Width) (op : Test) (a b : Datum) : Datum :=
  match width, a, b with
  | .w, .word x, .word y => boolWord (match op with
      | .seq => I32.eq x y | .sne => !I32.eq x y
      | .slt => I32.lt x y | .sltu => I32.ltu x y)
  | .l, .long x, .long y => boolWord (match op with
      | .seq => I64.eq x y | .sne => !I64.eq x y
      | .slt => I64.lt x y | .sltu => I64.ltu x y)
  | _, _, _ => .undef

abbrev Regs := Reg → Datum

def Regs.set (rs : Regs) (d : Reg) (v : Datum) : Regs :=
  fun r => if r = d then v else rs r

@[simp] theorem Regs.same (rs : Regs) (r : Reg) (v : Datum) : rs.set r v r = v := by
  simp [Regs.set]

@[simp] theorem Regs.other (rs : Regs) (r d : Reg) (v : Datum) (h : r ≠ d) :
    rs.set d v r = rs r := by simp [Regs.set, h]

@[simp] theorem Regs.overwrite (rs : Regs) (d : Reg) (x y : Datum) :
    (rs.set d x).set d y = rs.set d y := by
  funext i; by_cases h : i = d <;> simp [Regs.set, h]

def upper (hi : BitVec 20) : Int32 := hi.setWidth 32 <<< 12

def Rhs.eval (rs : Regs) (d : Reg) : Rhs → Datum
  | .mov r => rs r
  | .load .w lo => .word (lo.signExtend 32)
  | .load .l lo => .long (lo.signExtend 64)
  | .lui .w hi => .word (upper hi)
  | .lui .l hi => .long ((upper hi).signExtend 64)
  | .addi .w lo => aluValue .w .add (rs d) (.word (lo.signExtend 32))
  | .addi .l lo => aluValue .l .add (rs d) (.long (lo.signExtend 64))
  | .li64 n => .long n
  | .mulhu32 r => Datum.project (Val.mulhu (rs d).toVal (rs r).toVal)
  | .alu width op r => aluValue width op (rs d) (rs r)
  | .test width op r swap =>
    if swap then testValue width op (rs r) (rs d) else testValue width op (rs d) (rs r)
  | .xori .w imm => aluValue .w .xor (rs d) (.word (imm.signExtend 32))
  | .xori .l imm => aluValue .l .xor (rs d) (.long (imm.signExtend 64))
  | .neg .w => aluValue .w .sub (.word 0) (rs d)
  | .neg .l => aluValue .l .sub (.long 0) (rs d)
  | .slliw n => aluValue .w .sll (rs d) (.word (BitVec.ofNat 32 n.val))
  | .srliw n => aluValue .w .srl (rs d) (.word (BitVec.ofNat 32 n.val))
  | .sraiw n => aluValue .w .sra (rs d) (.word (BitVec.ofNat 32 n.val))
  | .cvtl2w => Datum.project (Val.loword (rs d).toVal)
  | .cvtw2l => Datum.project (Val.longofint (rs d).toVal)
  | .sllil32 => aluValue .l .sll (rs d) (.word 32)
  | .srlil32 => aluValue .l .srl (rs d) (.word 32)

structure Instruction where
  dst : Reg
  rhs : Rhs
  deriving DecidableEq, Repr

abbrev Code := List Instruction

def run : Code → Regs → Regs
  | [], rs => rs
  | i :: k, rs => run k (rs.set i.dst (i.rhs.eval rs i.dst))

@[simp] theorem run_append (c k : Code) (rs : Regs) :
    run (c ++ k) rs = run k (run c rs) := by
  induction c generalizing rs with
  | nil => rfl
  | cons i c ih => simp only [List.cons_append, run, ih]

end LCC.RISCV
