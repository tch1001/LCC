/- An AMD64 long-mode decoder for whole call graphs. It consumes
   only bytes: no Asm instruction, label, symbol or relocation is visible
   here. All sixteen integer registers, base+index*scale+disp and
   RIP-relative operands, 8, 16, 32 and 64-bit loads and stores, near CALL
   and RET, and scalar SSE2 are covered. A successful decode never changes when further
   bytes are appended. -/
import LCC.X86.Binary.Loop.Decode

namespace LCC.Binary.Calls

/-- Architectural register number, including the REX extension bit. -/
abbrev Reg := Fin 16

/-- `none` as base denotes the disp32-only SIB form. RIP-relative operands
    are a separate constructor of the operand. -/
structure Address where
  base : Option Reg
  index : Option (Reg × Nat)
  disp : Int
  deriving DecidableEq, Repr

inductive Source where
  | reg (r : Reg)
  | imm (n : Int)
  deriving DecidableEq, Repr

inductive Alu where
  | add | or | and | sub | xor | cmp | test
  deriving DecidableEq, Repr

inductive Unary where
  | not | neg
  /-- BSWAP reverses the order of the bytes. -/
  | swap
  deriving DecidableEq, Repr

inductive Shift where
  | ror | shl | shr | sar
  deriving DecidableEq, Repr

inductive Count where
  | imm (n : Nat)
  | cl
  deriving DecidableEq, Repr

inductive Size where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr

/-- What is done with a computed address. A load of fewer than eight bytes
    writes a 32-bit register, with zero or sign extension. The last three
    are for vector registers, of which only the low 64 bits are modelled: a
    scalar load clears the rest, `mask` combines with 16 bytes in memory by
    XOR or AND. -/
inductive Move where
  | load (n : Size) (sign : Bool) (dst : Reg)
  /-- Into the low bytes of a register, which keeps the others. -/
  | merge (n : Size) (dst : Reg)
  | store (n : Size) (src : Reg)
  | lea (dst : Reg)
  | loadV (n : Size) (dst : Reg)
  | storeV (n : Size) (src : Reg)
  | mask (xor : Bool) (dst : Reg)
  deriving DecidableEq, Repr

inductive Calc where
  | add | mul | sub | div
  deriving DecidableEq, Repr

/-- Scalar operations on vector registers, in double or single precision. -/
inductive Vector where
  | copy (dst src : Reg)
  | xor (dst src : Reg)
  | arith (double : Bool) (kind : Calc) (dst src : Reg)
  | sqrt (dst src : Reg)
  | compare (double : Bool) (a b : Reg)
  | toSingle (dst src : Reg)
  | toDouble (dst src : Reg)
  /-- Between integer and vector registers. -/
  | ofInt (double wide : Bool) (dst src : Reg)
  | toInt (double wide : Bool) (dst src : Reg)
  deriving DecidableEq, Repr

/-- `wide` selects 64-bit operands. Address computation is always 64 bits
    except for LEA under the 67 prefix, which is the constructor `lea32`.
    `move` is used for one and two bytes, `rip` for all sizes. -/
inductive Op where
  | mov (wide : Bool) (dst src : Reg)
  | literal (dst : Reg) (n : LCC.Int64)
  | lea32 (dst : Reg) (a : Address)
  | lea64 (dst : Reg) (a : Address)
  | load (wide : Bool) (dst : Reg) (a : Address)
  | store (wide : Bool) (a : Address) (src : Reg)
  | alu (wide : Bool) (kind : Alu) (dst : Reg) (src : Source)
  | unary (wide : Bool) (kind : Unary) (dst : Reg)
  | mul (wide : Bool) (dst src : Reg) (factor : Option Int)
  | mulPair (wide sign : Bool) (src : Reg)
  | divPair (wide sign : Bool) (src : Reg)
  | extend (wide : Bool)
  | shift (wide : Bool) (kind : Shift) (dst : Reg) (count : Count)
  | cmov (cc : Nat) (dst src : Reg)
  | setcc (cc : Nat) (dst : Reg)
  | movzb (dst src : Reg)
  | narrow (n : Size) (sign : Bool) (dst src : Reg)
  | move (m : Move) (a : Address)
  | rip (m : Move) (disp : Int)
  | movslq (dst src : Reg)
  /-- MOVSXD from memory, as for the entries of a jump table. -/
  | widen (dst : Reg) (a : Address)
  | shld (dst src : Reg) (n : Nat)
  /-- A 64-bit operation, `none` for IMUL, whose second operand is in memory
      at a fixed distance. Immediates which need more than 32 bits are there. -/
  | constant (kind : Option Alu) (dst : Reg) (disp : Int)
  /-- A scalar operation in double precision, `none` for UCOMISD, of the same
      form. Only functions of the compiler's library use it. -/
  | constantV (kind : Option Calc) (dst : Reg) (disp : Int)
  | vector (k : Vector)
  /-- MOVSB, MOVSW and MOVSL, also with REP. -/
  | movs (rep : Bool) (n : Size)
  | jmp (cc : Option Nat) (disp : Int)
  | call (disp : Int)
  | callReg (src : Reg)
  | jmpReg (src : Reg)
  | ret
  deriving DecidableEq, Repr

structure Instruction where
  size : Nat
  op : Op
  deriving DecidableEq, Repr

/-- Every read is of a byte at a fixed position, so results obtained from
    a prefix of memory are final. -/
structure Parse (α : Type) where
  run : Bytes → Option α
  stable : ∀ {xs v} ys, run xs = some v → run (xs ++ ys) = some v

private def bindParse {α β : Type} (x : Parse α) (f : α → Parse β) : Parse β where
  run b := (x.run b).bind fun y => (f y).run b
  stable := by
    intro xs v ys h
    obtain ⟨y,hy,hv⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨y,x.stable ys hy,(f y).stable ys hv⟩

instance : Monad Parse where
  pure v := ⟨fun _ => some v,fun _ h => h⟩
  bind := bindParse

namespace Parse

def fail {α} : Parse α := ⟨fun _ => none,by simp⟩

def lift {α} : Option α → Parse α
  | some v => pure v
  | none => fail

def need (p : Prop) [Decidable p] : Parse Unit := if p then pure () else fail

def octet (i : Nat) : Parse Nat where
  run bs := bs[i]?.bind fun x => if x < 256 then some x else none
  stable := by
    intro xs v ys h
    obtain ⟨x,hx,hv⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hx
    exact Option.bind_eq_some_iff.mpr ⟨x,by rw [List.getElem?_append_left hi,hx],hv⟩

/-- `n` consecutive bytes, all present. -/
def octets (i n : Nat) : Parse Bytes where
  run bs :=
    let xs := (bs.drop i).take n
    if xs.length = n ∧ xs.all (· < 256) then some xs else none
  stable := by
    intro xs v ys h
    dsimp only at h ⊢
    split at h
    next hx =>
      have hl := hx.1
      rw [List.length_take, List.length_drop] at hl
      have he : ((xs ++ ys).drop i).take n = (xs.drop i).take n := by
        by_cases hi : i ≤ xs.length
        · rw [List.drop_append_of_le_length hi,
            List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        · have : n = 0 := by omega
          subst n
          simp
      rw [he,if_pos hx,h]
    next => contradiction

def immediate (i n : Nat) : Parse Int := do return signed (← octets i n)

end Parse

open Parse

def register (n : Nat) : Reg := ⟨n % 16,Nat.mod_lt _ (by decide)⟩

/-- A ModRM memory operand starting at `start`, with the length of its
    ModRM, SIB and displacement bytes. The reg field is returned too.
    RIP-relative operands and mode 3 fail. -/
def operand (start rex : Nat) : Parse (Reg × Address × Nat) := do
  let mr ← octet start
  let mode := mr / 64
  need (mode < 3)
  let r := register (mr / 8 % 8 + (rex / 4 % 2) * 8)
  let sib := mr % 8 = 4
  let b ← if sib then octet (start+1) else pure mr
  let bare := mode = 0 ∧ b % 8 = 5
  need (¬ bare ∨ sib)
  let base := if bare then none else some (register (b % 8 + (rex % 2) * 8))
  let x := b / 8 % 8 + (rex / 2 % 2) * 8
  let index := if sib ∧ x ≠ 4 then some (register x,2^(b / 64)) else none
  let i := if sib then 2 else 1
  let w := if bare then 4 else if mode = 0 then 0 else if mode = 1 then 1 else 4
  let d ← if w = 0 then pure 0 else immediate (start+i) w
  return (r,⟨base,index,d⟩,i+w)

/-- A memory operand with the instruction built from it. The displacement
    of a RIP-relative operand ends the instruction in this fragment, so it
    is relative to the next one. -/
def memory (start rex : Nat) (rip : Reg → Move) (other : Reg → Address → Op) : Parse Instruction := do
  let mr ← octet start
  if mr / 64 = 0 ∧ mr % 8 = 5 then
    return ⟨start+5,.rip (rip (register (mr / 8 % 8 + (rex / 4 % 2) * 8))) (← immediate (start+1) 4)⟩
  let (r,a,n) ← operand start rex
  return ⟨start+n,other r a⟩

def group1 : Nat → Option Alu
  | 0 => some .add | 1 => some .or | 4 => some .and
  | 5 => some .sub | 6 => some .xor | 7 => some .cmp
  | _ => none

def twoReg : Nat → Option Alu
  | 0x01 => some .add | 0x09 => some .or | 0x21 => some .and
  | 0x29 => some .sub | 0x31 => some .xor | 0x39 => some .cmp
  | 0x85 => some .test
  | _ => none

/-- Forms which read the second operand from memory. -/
def fromMemory : Nat → Option Alu
  | 0x03 => some .add | 0x0b => some .or | 0x23 => some .and
  | 0x2b => some .sub | 0x33 => some .xor | 0x3b => some .cmp
  | _ => none

/-- Accumulator forms with a full immediate. -/
def accumulator : Nat → Option Alu
  | 0x05 => some .add | 0x0d => some .or | 0x25 => some .and
  | 0x2d => some .sub | 0x35 => some .xor | 0x3d => some .cmp
  | 0xa9 => some .test
  | _ => none

def shiftGroup : Nat → Option Shift
  | 1 => some .ror | 4 => some .shl | 5 => some .shr | 7 => some .sar
  | _ => none

/-- Extension of a byte or halfword: MOVZX and MOVSX. -/
def extension : Nat → Option (Size × Bool)
  | 0xb6 => some (.b1,false) | 0xb7 => some (.b2,false)
  | 0xbe => some (.b1,true) | 0xbf => some (.b2,true)
  | _ => none

def calculation : Nat → Option Calc
  | 0x58 => some .add | 0x59 => some .mul | 0x5c => some .sub | 0x5e => some .div
  | _ => none

/-- Two-byte opcodes after a prefix 66, F2 or F3, which selects packed
    double, scalar double or scalar single precision. -/
def decodeVector (p j rex : Nat) : Parse Instruction := do
  let op ← octet j
  let mr ← octet (j+1)
  let double := decide (p = 0xf2)
  let n : Size := if double then .b8 else .b4
  if mr / 64 < 3 then
    need (rex < 8)
    if (p = 0x66 ∧ op = 0x2e ∨ p = 0xf2 ∧ (calculation op).isSome) ∧ mr / 64 = 0 ∧ mr % 8 = 5 then
      return ⟨j+6,.constantV (calculation op) (register (mr / 8 % 8 + (rex / 4 % 2) * 8)) (← immediate (j+2) 4)⟩
    if p = 0x66 then
      need (op = 0x57 ∨ op = 0x54)
      let xor := decide (op = 0x57)
      memory (j+1) rex (.mask xor) fun r => .move (.mask xor r)
    else if op = 0x10 then memory (j+1) rex (.loadV n) fun r => .move (.loadV n r)
    else
      need (op = 0x11)
      memory (j+1) rex (.storeV n) fun r => .move (.storeV n r)
  else
  let rm := register (mr % 8 + (rex % 2) * 8)
  let r := register (mr / 8 % 8 + (rex / 4 % 2) * 8)
  let next := j+2
  if p = 0x66 then
    need (rex < 8)
    if op = 0x28 then return ⟨next,.vector (.copy r rm)⟩
    if op = 0x57 ∨ op = 0xef then return ⟨next,.vector (.xor r rm)⟩
    need (op = 0x2f)
    return ⟨next,.vector (.compare true r rm)⟩
  if op = 0x2a then return ⟨next,.vector (.ofInt double (decide (8 ≤ rex)) r rm)⟩
  if op = 0x2c then return ⟨next,.vector (.toInt double (decide (8 ≤ rex)) r rm)⟩
  need (rex < 8)
  if op = 0x5a then return ⟨next,.vector (if double then .toSingle r rm else .toDouble r rm)⟩
  if op = 0x51 then
    need (double = true)
    return ⟨next,.vector (.sqrt r rm)⟩
  return ⟨next,.vector (.arith double (← lift (calculation op)) r rm)⟩

/-- Two-byte opcodes. `j` is the position following the 0F escape. -/
def decodeEscape (j rex : Nat) (hasRex wide : Bool) : Parse Instruction := do
  let op ← octet j
  let mr ← octet (j+1)
  if mr / 64 < 3 then
    if op = 0xaf then
      need (wide = true ∧ mr / 64 = 0 ∧ mr % 8 = 5)
      return ⟨j+6,.constant none (register (mr / 8 % 8 + (rex / 4 % 2) * 8)) (← immediate (j+2) 4)⟩
    need (wide = false)
    let (n,sign) ← lift (extension op)
    memory (j+1) rex (.load n sign) fun r => .move (.load n sign r)
  else
  need (mr / 64 = 3)
  let rm := register (mr % 8 + (rex % 2) * 8)
  let r := register (mr / 8 % 8 + (rex / 4 % 2) * 8)
  let next := j+2
  if 0x40 ≤ op ∧ op < 0x50 then
    need (wide = true)
    return ⟨next,.cmov (op % 16) r rm⟩
  if op = 0x2f then
    need (wide = false)
    return ⟨next,.vector (.compare false r rm)⟩
  if op = 0xa4 then
    need (wide = false)
    return ⟨next+1,.shld rm r (← octet next)⟩
  -- Without REX, byte registers four to seven are AH to BH.
  need (hasRex = true ∨ mr % 8 < 4 ∨ op = 0xaf ∨ op = 0xb7 ∨ op = 0xbf)
  if 0x90 ≤ op ∧ op < 0xa0 then return ⟨next,.setcc (op % 16) rm⟩
  if op = 0xb6 then
    need (wide = false)
    return ⟨next,.movzb r rm⟩
  if op = 0xb7 ∨ op = 0xbe ∨ op = 0xbf then
    need (wide = false)
    let (n,sign) ← lift (extension op)
    return ⟨next,.narrow n sign r rm⟩
  need (op = 0xaf)
  return ⟨next,.mul wide r rm none⟩

/-- One-byte opcodes with a ModRM operand. -/
def decodeModrm (op j rex : Nat) (hasRex wide : Bool) : Parse Instruction := do
  if op = 0x8d then
    need (wide = true)
    memory j rex .lea .lea64
  else
  let mr ← octet j
  if mr / 64 < 3 then
    let n : Size := if wide then .b8 else .b4
    if op = 0x8b then memory j rex (.load n false) (.load wide)
    else if op = 0x89 then memory j rex (.store n) fun r a => .store wide a r
    else if let some k := fromMemory op then
      need (wide = true ∧ mr / 64 = 0 ∧ mr % 8 = 5)
      return ⟨j+5,.constant (some k) (register (mr / 8 % 8 + (rex / 4 % 2) * 8)) (← immediate (j+1) 4)⟩
    else if op = 0x63 then
      need (wide = true)
      let (r,a,n) ← operand j rex
      return ⟨j+n,.widen r a⟩
    else
      need ((op = 0x88 ∨ op = 0x8a) ∧ wide = false)
      -- Without REX, registers four to seven are AH to BH.
      need (hasRex = true ∨ mr / 8 % 8 < 4)
      let m := if op = 0x88 then Move.store .b1 else .merge .b1
      memory j rex m fun r => .move (m r)
  else
  let rm := register (mr % 8 + (rex % 2) * 8)
  let r := register (mr / 8 % 8 + (rex / 4 % 2) * 8)
  let group := mr / 8 % 8
  let k := j+1
  if op = 0x89 then return ⟨k,.mov wide rm r⟩
  if op = 0x63 then
    need (wide = true)
    return ⟨k,.movslq r rm⟩
  if op = 0x81 ∨ op = 0x83 then
    let w := if op = 0x83 then 1 else 4
    return ⟨k+w,.alu wide (← lift (group1 group)) rm (.imm (← immediate k w))⟩
  if op = 0xff then
    need (wide = false)
    if group = 2 then return ⟨k,.callReg rm⟩
    need (group = 4)
    return ⟨k,.jmpReg rm⟩
  if op = 0x69 ∨ op = 0x6b then
    let w := if op = 0x6b then 1 else 4
    return ⟨k+w,.mul wide r rm (some (← immediate k w))⟩
  if op = 0xc7 then
    need (wide = true ∧ group = 0)
    return ⟨k+4,.literal rm (BitVec.ofInt 64 (← immediate k 4))⟩
  if op = 0xf7 then
    match group with
    | 0 => return ⟨k+4,.alu wide .test rm (.imm (← immediate k 4))⟩
    | 2 => return ⟨k,.unary wide .not rm⟩
    | 3 => return ⟨k,.unary wide .neg rm⟩
    | 4 => return ⟨k,.mulPair wide false rm⟩
    | 5 => return ⟨k,.mulPair wide true rm⟩
    | 6 => return ⟨k,.divPair wide false rm⟩
    | 7 => return ⟨k,.divPair wide true rm⟩
    | _ => fail
  else if op = 0xc1 then
    return ⟨k+1,.shift wide (← lift (shiftGroup group)) rm (.imm (← octet k))⟩
  else if op = 0xd1 then
    return ⟨k,.shift wide (← lift (shiftGroup group)) rm (.imm 1)⟩
  else if op = 0xd3 then
    return ⟨k,.shift wide (← lift (shiftGroup group)) rm .cl⟩
  else return ⟨k,.alu wide (← lift (twoReg op)) rm (.reg r)⟩

/-- The instruction at the start of the given bytes. -/
def decode : Parse Instruction := do
  let b ← octet 0
  if b = 0x67 then
    -- Only LEA uses an address-size override in this fragment.
    let r ← octet 1
    let hasRex := 0x40 ≤ r ∧ r < 0x48
    let j := if hasRex then 2 else 1
    need ((← octet j) = 0x8d)
    let (r,a,n) ← operand (j+1) (if hasRex then r % 16 else 0)
    return ⟨j+1+n,.lea32 r a⟩
  if b = 0x66 ∨ b = 0xf2 ∨ b = 0xf3 then
    let r ← octet 1
    let hasRex := decide (0x40 ≤ r ∧ r < 0x50)
    let j := if hasRex then 2 else 1
    let rex := if hasRex then r % 16 else 0
    let op ← octet j
    if op = 0x0f then decodeVector b (j+1) rex
    else if op = 0xa5 ∨ op = 0xa4 then
      need (hasRex = false ∧ (b = 0xf3 ∨ (b = 0x66 ∧ op = 0xa5)))
      return ⟨2,.movs (decide (b = 0xf3)) (if b = 0x66 then .b2 else if op = 0xa5 then .b4 else .b1)⟩
    else
      -- Among the others only 16-bit moves have an operand-size override.
      need (b = 0x66 ∧ (op = 0x89 ∨ op = 0x8b) ∧ rex < 8)
      let m := if op = 0x89 then Move.store .b2 else .merge .b2
      memory (j+1) rex m fun r => .move (m r)
  else
  let hasRex := decide (0x40 ≤ b ∧ b < 0x50)
  let rex := if hasRex then b % 16 else 0
  let wide := decide (8 ≤ rex)
  let i := if hasRex then 1 else 0
  let op ← octet i
  if op = 0xeb ∨ op = 0xe9 ∨ (0x70 ≤ op ∧ op < 0x80) then
    need (hasRex = false)
    let w := if op = 0xe9 then 4 else 1
    return ⟨1+w,.jmp (if op < 0x80 then some (op % 16) else none) (← immediate 1 w)⟩
  if op = 0xe8 then
    need (hasRex = false)
    return ⟨5,.call (← immediate 1 4)⟩
  if op = 0xc3 then
    need (hasRex = false)
    return ⟨1,.ret⟩
  if op = 0xa4 then
    need (hasRex = false)
    return ⟨1,.movs false .b1⟩
  if op = 0x99 then return ⟨i+1,.extend wide⟩
  if 0xb8 ≤ op ∧ op < 0xc0 then
    let w := if wide then 8 else 4
    return ⟨i+1+w,.literal (register (op % 8 + (rex % 2) * 8))
      (BitVec.ofNat 64 (unsigned (← octets (i+1) w)))⟩
  match accumulator op with
  | some k => return ⟨i+5,.alu wide k 0 (.imm (← immediate (i+1) 4))⟩
  | none =>
    if op = 0x0f then
      let cc ← octet (i+1)
      if 0x80 ≤ cc ∧ cc < 0x90 then
        need (hasRex = false)
        return ⟨6,.jmp (some (cc % 16)) (← immediate 2 4)⟩
      if 0xc8 ≤ cc ∧ cc < 0xd0 then
        return ⟨i+2,.unary wide .swap (register (cc % 8 + (rex % 2) * 8))⟩
      decodeEscape (i+1) rex hasRex wide
    else decodeModrm op (i+1) rex hasRex wide

theorem decode_append {xs i} (h : decode.run xs = some i) (ys : Bytes) :
    decode.run (xs ++ ys) = some i := decode.stable ys h

end LCC.Binary.Calls
