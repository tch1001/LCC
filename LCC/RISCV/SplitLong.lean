/-
  RV32 paired-register arithmetic following riscV/Asmexpand.ml.
  x5/x6 hold the low/high result. x7/x28 hold the second operand.
  x29 is a caller-save carry temporary, so the return address is safe.
-/
import LCC.RISCV.TargetPrinter

namespace LCC.RISCV.SplitLong

abbrev Arg := Fin 4

def lo (i : Arg) := Reg.arg ⟨2 * i.val, by omega⟩
def hi (i : Arg) := Reg.arg ⟨2 * i.val + 1, by omega⟩

theorem abi (i : Arg) :
    (loc_arguments .rv32 ⟨List.replicate 4 .Xlong, .Xlong, cc_default⟩)[i.val]? =
    some (.Twolong (.reg (hi i).mreg) (.reg (lo i).mreg)) := by
  revert i
  decide +kernel

def holds (rs : Regs) (low high : Reg) (x : Int64) : Prop :=
  rs low = .word (I64.loword x) ∧ rs high = .word (I64.hiword x)

inductive Atom where
  | arg (i : Arg)
  | const (value : Int64)
  deriving Repr

inductive Op where
  | add | sub | and | or | xor | mul
  deriving Repr

def Op.eval : Op → Int64 → Int64 → Int64
  | .add => I64.add
  | .sub => I64.sub
  | .and => I64.and
  | .or => I64.or
  | .xor => I64.xor
  | .mul => I64.mul

inductive Shift where
  | left | logical | arithmetic
  deriving Repr

def Shift.eval : Shift → Int64 → Int32 → Int64
  | .left => I64.shl'
  | .logical => I64.shru'
  | .arithmetic => I64.shr'

def shift (op : Shift) (count : Fin 64) : Code :=
  if z : count.val = 0 then [] else
  if h : count.val < 32 then
    let k : Fin 32 := ⟨count.val, h⟩
    let cross : Fin 32 := ⟨32 - count.val, by omega⟩
    match op with
    | .left =>
      [⟨.tmp 4, .mov (.tmp 0)⟩, ⟨.tmp 4, .srliw cross⟩,
       ⟨.tmp 1, .slliw k⟩, ⟨.tmp 1, .alu .w .or (.tmp 4)⟩, ⟨.tmp 0, .slliw k⟩]
    | .logical | .arithmetic =>
      [⟨.tmp 4, .mov (.tmp 1)⟩, ⟨.tmp 4, .slliw cross⟩,
       ⟨.tmp 0, .srliw k⟩, ⟨.tmp 0, .alu .w .or (.tmp 4)⟩,
       ⟨.tmp 1, match op with | .arithmetic => .sraiw k | _ => .srliw k⟩]
  else
    let k : Fin 32 := ⟨count.val - 32, by omega⟩
    match op with
    | .left =>
      [⟨.tmp 1, .mov (.tmp 0)⟩, ⟨.tmp 1, .slliw k⟩, ⟨.tmp 0, .load .w 0⟩]
    | .logical =>
      [⟨.tmp 0, .mov (.tmp 1)⟩, ⟨.tmp 0, .srliw k⟩, ⟨.tmp 1, .load .w 0⟩]
    | .arithmetic =>
      [⟨.tmp 0, .mov (.tmp 1)⟩, ⟨.tmp 0, .sraiw k⟩, ⟨.tmp 1, .sraiw 31⟩]

inductive Expr where
  | atom (x : Atom)
  | shiftBy (op : Shift) (x : Expr) (count : Fin 64)
  | neg (x : Expr)
  | not (x : Expr)
  | binary (op : Op) (x : Expr) (y : Atom)
  deriving Repr

def Atom.eval (args : Arg → Int64) : Atom → Int64
  | .arg i => args i
  | .const n => n

def Expr.eval (args : Arg → Int64) : Expr → Int64
  | .atom x => x.eval args
  | .shiftBy op x n => op.eval (x.eval args) (BitVec.ofNat 32 n.val)
  | .neg x => I64.neg (x.eval args)
  | .not x => I64.not (x.eval args)
  | .binary op x y => op.eval (x.eval args) (y.eval args)

def load (low high : Reg) : Atom → Code
  | .arg i => [⟨low, .mov (lo i)⟩, ⟨high, .mov (hi i)⟩]
  | .const n => loadimm32 low (I64.loword n) ++ loadimm32 high (I64.hiword n)

def operation : Op → Code
  | .add =>
    [⟨.tmp 0, .alu .w .add (.tmp 2)⟩, ⟨.tmp 4, .mov (.tmp 0)⟩,
     ⟨.tmp 4, .test .w .sltu (.tmp 2) false⟩,
     ⟨.tmp 1, .alu .w .add (.tmp 3)⟩, ⟨.tmp 1, .alu .w .add (.tmp 4)⟩]
  | .sub =>
    [⟨.tmp 4, .mov (.tmp 0)⟩, ⟨.tmp 4, .test .w .sltu (.tmp 2) false⟩,
     ⟨.tmp 0, .alu .w .sub (.tmp 2)⟩,
     ⟨.tmp 1, .alu .w .sub (.tmp 3)⟩, ⟨.tmp 1, .alu .w .sub (.tmp 4)⟩]
  | .mul =>
    [⟨.tmp 1, .alu .w .mul (.tmp 2)⟩,
     ⟨.tmp 3, .alu .w .mul (.tmp 0)⟩, ⟨.tmp 1, .alu .w .add (.tmp 3)⟩,
     ⟨.tmp 4, .mov (.tmp 0)⟩, ⟨.tmp 4, .mulhu32 (.tmp 2)⟩,
     ⟨.tmp 1, .alu .w .add (.tmp 4)⟩, ⟨.tmp 0, .alu .w .mul (.tmp 2)⟩]
  | .and => [⟨.tmp 0, .alu .w .and (.tmp 2)⟩, ⟨.tmp 1, .alu .w .and (.tmp 3)⟩]
  | .or => [⟨.tmp 0, .alu .w .or (.tmp 2)⟩, ⟨.tmp 1, .alu .w .or (.tmp 3)⟩]
  | .xor => [⟨.tmp 0, .alu .w .xor (.tmp 2)⟩, ⟨.tmp 1, .alu .w .xor (.tmp 3)⟩]

def negate : Code :=
  [⟨.tmp 4, .load .w 0⟩, ⟨.tmp 4, .test .w .sltu (.tmp 0) false⟩,
   ⟨.tmp 0, .neg .w⟩, ⟨.tmp 1, .neg .w⟩, ⟨.tmp 1, .alu .w .sub (.tmp 4)⟩]

def complement : Code :=
  [⟨.tmp 0, .xori .w (-1)⟩, ⟨.tmp 1, .xori .w (-1)⟩]

def lower : Expr → Code
  | .atom x => load (.tmp 0) (.tmp 1) x
  | .shiftBy op x n => lower x ++ shift op n
  | .neg x => lower x ++ negate
  | .not x => lower x ++ complement
  | .binary op x y => lower x ++ load (.tmp 2) (.tmp 3) y ++ operation op

def compile (x : Expr) : Code :=
  lower x ++ [⟨.arg 0, .mov (.tmp 0)⟩, ⟨.arg 1, .mov (.tmp 1)⟩]

end LCC.RISCV.SplitLong
