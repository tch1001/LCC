/-
  LCC — PowerPC D, X and XO fields, exact-width immediates, big-endian
  serialization and strict decoder for word-integer leaves.
-/
import LCC.PowerPC.Leaf

namespace LCC.PowerPC.Encoding

open Asm

/-- D form. X and XO form use the same first 16 bits. -/
def dform (op : BitVec 6) (x y : GPR) (imm : Int16) : Int32 :=
  op ++ (x ++ (y ++ imm))

/-- Last 11 bits contain the extended opcode and Rc, with OE=0 for
    operations having an overflow-enable flag. -/
def xform (x y z : GPR) (xo : BitVec 11) : Int32 := dform 31 x y (z ++ xo)

def encode : Instruction → Int32
  | .Pli d n => dform 14 d 0 n
  | .Plis d n => dform 15 d 0 n
  | .Pori d a n => dform 24 a d n
  | .Pandi_ d a n => dform 28 a d n
  | .Psubfic d a n => dform 8 d a n
  | .Pextsb d a => xform a d 0 0x774
  | .Pextsh d a => xform a d 0 0x734
  | .X op d a b =>
    match op with
    | .Padd => xform d a b 0x214
    | .Psubfc => xform d a b 0x010
    | .Pmullw => xform d a b 0x1d6
    | .Pmulhw => xform d a b 0x096
    | .Pmulhwu => xform d a b 0x016
    | .Pand_ => xform a d b 0x039
    | .Por => xform a d b 0x378
    | .Pxor => xform a d b 0x278
    | .Pnand => xform a d b 0x3b8
    | .Pnor => xform a d b 0x0f8
    | .Peqv => xform a d b 0x238
    | .Pandc => xform a d b 0x078
    | .Porc => xform a d b 0x338

def fields (hi lo : Nat) (n : BitVec (hi + lo)) : BitVec hi × BitVec lo :=
  (n.extractLsb' lo hi, n.extractLsb' 0 lo)

@[simp] theorem fields_append {h l : Nat} (a : BitVec h) (b : BitVec l) :
    fields h l (a ++ b) = (a,b) := by
  simp only [fields, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

theorem fields_join {h l : Nat} (n : BitVec (h + l)) :
    (fields h l n).1 ++ (fields h l n).2 = n := BitVec.extractLsb'_append_extractLsb'

def decodeX (x y z : GPR) (xo : BitVec 11) : Option Instruction :=
  match xo.toNat with
  | 0x774 => if z = 0 then some (.Pextsb y x) else none
  | 0x734 => if z = 0 then some (.Pextsh y x) else none
  | 0x214 => some (.X .Padd x y z)
  | 0x010 => some (.X .Psubfc x y z)
  | 0x1d6 => some (.X .Pmullw x y z)
  | 0x096 => some (.X .Pmulhw x y z)
  | 0x016 => some (.X .Pmulhwu x y z)
  | 0x039 => some (.X .Pand_ y x z)
  | 0x378 => some (.X .Por y x z)
  | 0x278 => some (.X .Pxor y x z)
  | 0x3b8 => some (.X .Pnand y x z)
  | 0x0f8 => some (.X .Pnor y x z)
  | 0x238 => some (.X .Peqv y x z)
  | 0x078 => some (.X .Pandc y x z)
  | 0x338 => some (.X .Porc y x z)
  | _ => none

def decode (n : Int32) : Option Instruction :=
  let (op, tail) := fields 6 26 n
  let (x, tail) := fields 5 21 tail
  let (y, imm) := fields 5 16 tail
  match op.toNat with
  | 14 => if y = 0 then some (.Pli x imm) else none
  | 15 => if y = 0 then some (.Plis x imm) else none
  | 24 => some (.Pori y x imm)
  | 28 => some (.Pandi_ y x imm)
  | 8 => some (.Psubfic x y imm)
  | 31 =>
    let (z, xo) := fields 5 11 imm
    decodeX x y z xo
  | _ => none

theorem decode_encode (i : Instruction) : decode (encode i) = some i := by
  cases i with
  | X op => cases op <;> simp only [decode, encode, dform, xform, fields_append] <;> rfl
  | _ => simp only [decode, encode, dform, xform, fields_append] <;> rfl

def bytes (n : Int32) : List Byte :=
  let (hi, lo) := fields 16 16 n
  let (a,b) := fields 8 8 hi
  let (c,d) := fields 8 8 lo
  [a,b,c,d]

def blr : Int32 := 0x4e800020

def emit : Code → List Byte
  | [] => bytes blr
  | i :: code => bytes (encode i) ++ emit code

/-- Accept precisely a body followed by a single blr. Truncation, unknown
    words, embedded returns and trailing bytes all fail. -/
def parseWith {α : Type} (decoder : Int32 → Option α) : List Byte → Option (List α)
  | a :: b :: c :: d :: rest =>
    let n := (a ++ b) ++ (c ++ d)
    match decoder n with
    | some i => (parseWith decoder rest).map (i :: ·)
    | none => if n = blr ∧ rest = [] then some [] else none
  | _ => none

private theorem parseWith_word {α : Type} (decoder : Int32 → Option α) (n : Int32)
    (i : α) (rest : List Byte) (h : decoder n = some i) :
    parseWith decoder (bytes n ++ rest) = (parseWith decoder rest).map (i :: ·) := by
  simp only [bytes, List.cons_append, List.nil_append, parseWith, fields_join, h]

theorem parseWith_emit {α : Type} (decoder : Int32 → Option α) (encoder : α → Int32)
    (code : List α) (ret : decoder blr = none)
    (ok : ∀ i ∈ code, decoder (encoder i) = some i) :
    parseWith decoder ((code.map encoder ++ [blr]).flatMap bytes) = some code := by
  induction code with
  | nil =>
    change parseWith decoder [0x4e,0x80,0,0x20] = some []
    rw [parseWith]
    change (match decoder blr with
      | some i => (parseWith decoder []).map (i :: ·)
      | none => if blr = blr ∧ ([] : List Byte) = [] then some [] else none) = some []
    rw [ret]
    rfl
  | cons i code ih =>
    rw [List.map_cons, List.cons_append, List.flatMap_cons, parseWith_word _ _ _ _
      (ok i List.mem_cons_self), ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))]
    rfl

def parse : List Byte → Option Code := parseWith decode

theorem parse_word (n : Int32) (rest : List Byte) :
    parse (bytes n ++ rest) =
      match decode n with
      | some i => (parse rest).map (i :: ·)
      | none => if n = blr ∧ rest = [] then some [] else none := by
  simp only [bytes, List.cons_append, List.nil_append, parse, parseWith, fields_join]
  cases decode n <;> rfl

theorem parse_emit (code : Code) : parse (emit code) = some code := by
  induction code with
  | nil => rfl
  | cons i code ih =>
    rw [emit, parse_word, decode_encode, ih]
    rfl

theorem emit_injective : Function.Injective emit := by
  intro a b h
  exact Option.some.inj ((parse_emit a).symm.trans ((congrArg parse h).trans (parse_emit b)))

theorem emit_length (code : Code) : (emit code).length = 4 * (code.length + 1) := by
  induction code with
  | nil => rfl
  | cons i code ih =>
    rw [emit, List.length_append, ih, List.length_cons]
    have : (bytes (encode i)).length = 4 := rfl
    omega

def compileBytes (f : Cminor.Function) : Option (List Byte) := (Leaf.compile f).map emit

def runBytes (image : List Byte) (rs : Regset) : Option Regset :=
  (parse image).map fun code => run code rs

end LCC.PowerPC.Encoding
