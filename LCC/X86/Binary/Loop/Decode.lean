/- Integer leaf bodies in AMD64 long mode. This decoder consumes only bytes.
   It neither calls the Asm encoder nor looks up labels or source instructions. -/
import LCC.X86.Binary.Reloc
import LCC.Lib.Integers

namespace LCC.Binary.Loop

/-- The body can address the volatile SysV integer registers. The stack
    pointer and memory are private to the frame and return instructions. -/
inductive Reg where
  | ax | cx | dx | si | di | r8 | r9 | r10 | r11
  deriving DecidableEq, Repr

def register : Nat → Option Reg
  | 0 => some .ax | 1 => some .cx | 2 => some .dx
  | 6 => some .si | 7 => some .di | 8 => some .r8
  | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | _ => none

inductive Source where
  | reg (r : Reg)
  | imm (n : LCC.Int32)
  deriving DecidableEq, Repr

inductive Alu where
  | add | sub | cmp | xor | and | or | test
  deriving DecidableEq, Repr

inductive Op where
  | mov (wide : Bool) (dst src : Reg)
  | literal (dst : Reg) (n : LCC.Int32)
  | lea (dst base : Reg) (index : Option (Reg × Nat)) (disp : Int)
  | alu (kind : Alu) (dst : Reg) (src : Source)
  | mul (src : Reg)
  | shr (arithmetic : Bool) (dst : Reg) (imm : Nat)
  | cmov (cc : Nat) (dst src : Reg)
  | jmp (cc : Option Nat) (disp : Int)
  deriving DecidableEq, Repr

structure Instruction where
  size : Nat
  op : Op
  deriving DecidableEq, Repr

private def octet (bs : Bytes) (i : Nat) : Option Nat := do
  let x ← bs[i]?
  guard (x < 256)
  return x

private def immediate (bs : Bytes) (i count : Nat) : Option Int := do
  let xs := (bs.drop i).take count
  guard (xs.length = count && xs.all (· < 256))
  return signed xs

private def address (bs : Bytes) (start rex : Nat) : Option Instruction := do
  let mr ← octet bs start
  let mode := mr / 64
  guard (mode < 3)
  let dst ← register (mr / 8 % 8 + (rex / 4 % 2) * 8)
  let sib := mr % 8 = 4
  let b ← if sib then octet bs (start+1) else some mr
  -- Reject disp32 with no base, including EIP-relative addressing.
  guard (mode ≠ 0 ∨ b % 8 ≠ 5)
  let base ← register (b % 8 + (rex % 2) * 8)
  let x := b / 8 % 8 + (rex / 2 % 2) * 8
  let idx ← if sib ∧ x ≠ 4 then do
      let r ← register x
      pure (some (r, 2^(b / 64)))
    else pure none
  let i := start + (if sib then 2 else 1)
  let w := if mode = 0 then 0 else if mode = 1 then 1 else 4
  let d ← if w = 0 then some 0 else immediate bs i w
  return ⟨i+w, .lea dst base idx d⟩

private def aluGroup : Nat → Option Alu
  | 0 => some .add | 1 => some .or | 4 => some .and
  | 5 => some .sub | 6 => some .xor | 7 => some .cmp
  | _ => none

private def rrOp : Nat → Option Alu
  | 0x01 => some .add | 0x09 => some .or | 0x21 => some .and
  | 0x29 => some .sub | 0x31 => some .xor | 0x39 => some .cmp
  | 0x85 => some .test
  | _ => none

/-- Decode a single register-only integer instruction, address computation
    or relative transfer. The byte count includes all prefixes. Every operand
    read fails on truncated data, including on the untaken side of Jcc. -/
def decode (bs : Bytes) : Option Instruction := do
  let b ← octet bs 0
  if b = 0xeb ∨ b = 0xe9 ∨ 0x70 ≤ b ∧ b < 0x80 then
    let w := if b = 0xe9 then 4 else 1
    let d ← immediate bs 1 w
    return ⟨1+w, .jmp (if b < 0x80 then some (b%16) else none) d⟩
  if b = 0x0f then
    let b' ← octet bs 1
    if 0x80 ≤ b' ∧ b' < 0x90 then
      return ⟨6, .jmp (some (b'%16)) (← immediate bs 2 4)⟩
  let a := if b = 0x67 then 1 else 0
  let r ← octet bs a
  let hasRex := 0x40 ≤ r ∧ r < 0x50
  let rex := if hasRex then r%16 else 0
  let wide := decide (8 ≤ rex)
  let i := a + (if hasRex then 1 else 0)
  let op ← octet bs i
  if a = 1 then
    guard (!wide && op == 0x8d)
    address bs (i+1) rex
  else if 0xb8 ≤ op ∧ op < 0xc0 then
    guard (!wide)
    let dst ← register (op%8 + (rex%2)*8)
    return ⟨i+5, .literal dst (I32.repr (← immediate bs (i+1) 4))⟩
  else if op = 0xa9 ∧ !wide then
    return ⟨i+5, .alu .test .ax (.imm (I32.repr (← immediate bs (i+1) 4)))⟩
  else
    let j := i + (if op = 0x0f then 2 else 1)
    let mr ← octet bs j
    guard (mr / 64 = 3)
    let rm ← register (mr%8 + (rex%2)*8)
    let group := mr / 8 % 8
    let rg := group + (rex / 4 % 2)*8
    let k := j + 1
    if op = 0x89 then
      return ⟨k, .mov wide rm (← register rg)⟩
    if op = 0x0f then
      let cc ← octet bs (i+1)
      guard (wide ∧ 0x40 ≤ cc ∧ cc < 0x50)
      return ⟨k, .cmov (cc%16) (← register rg) rm⟩
    guard (!wide)
    if op = 0x81 ∨ op = 0x83 then
      let w := if op = 0x83 then 1 else 4
      let d ← immediate bs k w
      return ⟨k+w, .alu (← aluGroup group) rm (.imm (I32.repr d))⟩
    if op = 0xf7 then
      if group = 5 then return ⟨k, .mul rm⟩
      guard (group = 0)
      return ⟨k+4, .alu .test rm (.imm (I32.repr (← immediate bs k 4)))⟩
    if op = 0xd1 ∨ op = 0xc1 then
      guard (group = 5 ∨ group = 7)
      if op = 0xd1 then return ⟨k, .shr (group == 7) rm 1⟩
      return ⟨k+1, .shr (group == 7) rm (← octet bs k)⟩
    return ⟨k, .alu (← rrOp op) rm (.reg (← register rg))⟩

end LCC.Binary.Loop
