/- RISC-V uncompressed R/I/U instruction fields. Only the integer ALU,
   immediate, LUI and JALR primary opcodes are recognized. Decoding does
   not check secondary opcode legality. Words are little-endian. -/
import LCC.RISCV.Asm

namespace LCC.RISCV.Encoding

abbrev X := BitVec 5

inductive IOpcode where
  | imm | imm32 | jalr
  deriving DecidableEq, Repr

inductive Fields where
  | reg (word : Bool) (dst : X) (f3 : BitVec 3) (x y : X) (f7 : BitVec 7)
  | imm (op : IOpcode) (dst : X) (f3 : BitVec 3) (x : X) (value : BitVec 12)
  | lui (dst : X) (hi : BitVec 20)
  deriving DecidableEq, Repr

def Fields.pack : Fields → Int32
  | .reg word d f a b fn => fn ++ b ++ a ++ f ++ d ++ (if word then 0x3b#7 else 0x33#7)
  | .imm op d f a value =>
    value ++ a ++ f ++ d ++ (match op with
      | .imm => 0x13#7 | .imm32 => 0x1b#7 | .jalr => 0x67#7)
  | .lui d hi => hi ++ d ++ 0x37#7

def parts (a b : Nat) (v : BitVec (a + b)) : BitVec a × BitVec b :=
  (v.extractLsb' b a, v.extractLsb' 0 b)

theorem parts_append {a b : Nat} (x : BitVec a) (y : BitVec b) :
    parts a b (x ++ y) = (x, y) := by
  simp [parts, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

theorem append_parts (a b : Nat) (v : BitVec (a + b)) :
    (parts a b v).1 ++ (parts a b v).2 = v := BitVec.extractLsb'_append_extractLsb'

def unpack (v : Int32) : Option Fields :=
  let (body, op) := parts 25 7 v
  let (hi, d) := parts 20 5 body
  let (operands, f) := parts 17 3 hi
  let (value, a) := parts 12 5 operands
  let (fn, b) := parts 7 5 value
  if op == 0x33 then some (.reg false d f a b fn)
  else if op == 0x3b then some (.reg true d f a b fn)
  else if op == 0x13 then some (.imm .imm d f a value)
  else if op == 0x1b then some (.imm .imm32 d f a value)
  else if op == 0x67 then some (.imm .jalr d f a value)
  else if op == 0x37 then some (.lui d hi)
  else none

theorem unpack_pack (f : Fields) : unpack f.pack = some f := by
  cases f with
  | reg word d fun3 a b fn =>
    cases word <;> simp only [Fields.pack, unpack, parts_append, Bool.false_eq_true, if_false,
      if_true] <;> rfl
  | imm op d fun3 a value =>
    cases op <;> simp only [Fields.pack, unpack] <;>
      erw [parts_append, parts_append, parts_append, parts_append] <;> rfl
  | lui d hi =>
    simp only [Fields.pack, unpack, parts_append]
    rfl

abbrev Byte := BitVec 8

def bytes (v : Int32) : List Byte :=
  let (h, a) := parts 24 8 v
  let (m, b) := parts 16 8 h
  let (d, c) := parts 8 8 m
  [a, b, c, d]

def encode (fs : List Fields) := fs.flatMap (fun f => bytes f.pack)

def decode : List Byte → Option (List Fields)
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let f ← unpack (d ++ c ++ b ++ a)
    return f :: (← decode rest)
  | _ => none

theorem decode_bytes (v : Int32) (tail : List Byte) :
    decode (bytes v ++ tail) = do
      let f ← unpack v
      return f :: (← decode tail) := by
  simp only [bytes, List.cons_append, List.nil_append, decode, append_parts]

theorem decode_encode (fs : List Fields) : decode (encode fs) = some fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change decode (bytes f.pack ++ encode fs) = _
    rw [decode_bytes, unpack_pack, ih]
    rfl

theorem encode_injective {xs ys : List Fields} (h : encode xs = encode ys) : xs = ys := by
  have eq := congrArg decode h
  rw [decode_encode, decode_encode] at eq
  exact Option.some.inj eq

end LCC.RISCV.Encoding
