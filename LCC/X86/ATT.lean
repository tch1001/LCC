/-
  A conservative reader for the AT&T operands emitted on x86-64 Linux.
  This file deliberately does not use printer tables to decode operands.
-/
import LCC.X86.TargetPrinter

namespace LCC.ATT

open Asm

inductive Width where
  | byte | word | long | quad
  deriving DecidableEq, Repr

/-- One column per legal integer-register spelling.  No high-byte aliases. -/
def gpr (w : Width) (s : String) : Option Ireg :=
  match w with
  | .byte => match s with
    | "%al" => some .RAX | "%bl" => some .RBX | "%cl" => some .RCX | "%dl" => some .RDX
    | "%sil" => some .RSI | "%dil" => some .RDI | "%bpl" => some .RBP | "%spl" => some .RSP
    | "%r8b" => some .R8 | "%r9b" => some .R9 | "%r10b" => some .R10 | "%r11b" => some .R11
    | "%r12b" => some .R12 | "%r13b" => some .R13 | "%r14b" => some .R14 | "%r15b" => some .R15
    | _ => none
  | .word => match s with
    | "%ax" => some .RAX | "%bx" => some .RBX | "%cx" => some .RCX | "%dx" => some .RDX
    | "%si" => some .RSI | "%di" => some .RDI | "%bp" => some .RBP | "%sp" => some .RSP
    | "%r8w" => some .R8 | "%r9w" => some .R9 | "%r10w" => some .R10 | "%r11w" => some .R11
    | "%r12w" => some .R12 | "%r13w" => some .R13 | "%r14w" => some .R14 | "%r15w" => some .R15
    | _ => none
  | .long => match s with
    | "%eax" => some .RAX | "%ebx" => some .RBX | "%ecx" => some .RCX | "%edx" => some .RDX
    | "%esi" => some .RSI | "%edi" => some .RDI | "%ebp" => some .RBP | "%esp" => some .RSP
    | "%r8d" => some .R8 | "%r9d" => some .R9 | "%r10d" => some .R10 | "%r11d" => some .R11
    | "%r12d" => some .R12 | "%r13d" => some .R13 | "%r14d" => some .R14 | "%r15d" => some .R15
    | _ => none
  | .quad => match s with
    | "%rax" => some .RAX | "%rbx" => some .RBX | "%rcx" => some .RCX | "%rdx" => some .RDX
    | "%rsi" => some .RSI | "%rdi" => some .RDI | "%rbp" => some .RBP | "%rsp" => some .RSP
    | "%r8" => some .R8 | "%r9" => some .R9 | "%r10" => some .R10 | "%r11" => some .R11
    | "%r12" => some .R12 | "%r13" => some .R13 | "%r14" => some .R14 | "%r15" => some .R15
    | _ => none

def xmm : String → Option Freg
  | "%xmm0" => some .XMM0 | "%xmm1" => some .XMM1 | "%xmm2" => some .XMM2
  | "%xmm3" => some .XMM3 | "%xmm4" => some .XMM4 | "%xmm5" => some .XMM5
  | "%xmm6" => some .XMM6 | "%xmm7" => some .XMM7 | "%xmm8" => some .XMM8
  | "%xmm9" => some .XMM9 | "%xmm10" => some .XMM10 | "%xmm11" => some .XMM11
  | "%xmm12" => some .XMM12 | "%xmm13" => some .XMM13 | "%xmm14" => some .XMM14
  | "%xmm15" => some .XMM15 | _ => none

def cond : String → Option Testcond
  | "e" => some .Cond_e | "ne" => some .Cond_ne
  | "b" => some .Cond_b | "be" => some .Cond_be
  | "a" => some .Cond_a | "ae" => some .Cond_ae
  | "l" => some .Cond_l | "le" => some .Cond_le
  | "g" => some .Cond_g | "ge" => some .Cond_ge
  | "p" => some .Cond_p | "np" => some .Cond_np | _ => none

def negate : Testcond → Testcond
  | .Cond_e => .Cond_ne | .Cond_ne => .Cond_e
  | .Cond_b => .Cond_ae | .Cond_be => .Cond_a
  | .Cond_a => .Cond_be | .Cond_ae => .Cond_b
  | .Cond_l => .Cond_ge | .Cond_le => .Cond_g
  | .Cond_g => .Cond_le | .Cond_ge => .Cond_l
  | .Cond_p => .Cond_np | .Cond_np => .Cond_p

def after (token s : String) : Option String :=
  if s.startsWith token then some (s.drop token.length).toString else none

def before (token s : String) : Option String :=
  if s.endsWith token then some (s.dropEnd token.length).toString else none

/-- Reject alternative integer bases (notably GNU as octal) and malformed signs. -/
def decimal (s : String) : Option Int := do
  let i ← s.toInt?
  guard (toString i == s)
  return i

def bounded (lo hi : Int) (i : Int) : Option Int := do
  guard (lo ≤ i && i ≤ hi)
  return i

def signed32 (s : String) : Option Int := do
  bounded (-2147483648) 2147483647 (← decimal s)

def imm32 (s : String) : Option Int32 := do
  return I32.repr (← signed32 (← after "$" s))

def imm64 (s : String) : Option Int64 := do
  let i ← decimal (← after "$" s)
  return I64.repr (← bounded (-9223372036854775808) 9223372036854775807 i)

def imm8 (s : String) : Option Int32 := do
  return I32.repr (← bounded 0 255 (← decimal (← after "$" s)))

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexWord (s : String) : Option Int32 := do
  let cs := (← after "0x" s).toList
  guard (0 < cs.length && cs.length ≤ 8)
  let n ← cs.foldlM (fun acc c => do return 16 * acc + (← hexDigit c)) 0
  return I32.repr n

/-- x86-64 ELF data is little-endian.  The first .long is the low word. -/
def wordPair (s : String) : Option Int64 := do
  let [lo, hi] := s.splitOn ", " | none
  return I64.ofwords (← hexWord hi) (← hexWord lo)

/-- Keep globals disjoint from generated .L labels and the four SSE masks.
    This deliberately excludes otherwise possible assembler identifiers. -/
def globalName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | h :: t =>
    (h.isAlpha || h == '_') &&
    t.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '$') &&
    !["__negd_mask", "__absd_mask", "__negs_mask", "__abss_mask",
      "_GLOBAL_OFFSET_TABLE_"].contains s

def localName (s : String) : Bool :=
  match after ".L" s with
  | some n => !n.isEmpty && n.toList.all Char.isDigit
  | none => false

/-- Symbol names map back to the compilation unit's atom numbers. -/
abbrev Symbols := List (String × Ident)

/-- A relocation with a signed addend. -/
def symbolAddend (names : Symbols) (s : String) : Option (Ident × Ptrofs) := do
  match s.splitOn " + " with
  | [name] => return (← names.lookup name, POfs.zero)
  | [name, offset] =>
      let i ← bounded (-9223372036854775808) 9223372036854775807 (← decimal offset)
      return (← names.lookup name, I64.repr i)
  | _ => none

private def indexPart (w : Width) (r scale : String) : Option (Ireg × Int) := do
  let idx ← gpr w r
  guard (idx != .RSP)
  let k ← decimal scale
  guard ([1, 2, 4, 8].contains k)
  return (idx, k)

/-- Numeric displacement and optional base/index/scale, or a symbol
    relative to %rip.  An index on a %rip reference is illegal. -/
def address (names : Symbols) (s : String) (w := Width.quad) : Option Addrmode := do
  guard (w == .quad || w == .long)
  if let some sym := before "(%rip)" s then
    let (id, off) ←
      if sym.startsWith "(" then symbolAddend names (← after "(" (← before ")" sym))
      else pure (← names.lookup sym, POfs.zero)
    let _ ← bounded (-2147483648) 2147483647 (I64.signed off)
    return .Addrmode none none (.inr (id, off))
  match s.splitOn "(" with
  | [n] => return .Addrmode none none (.inl (← signed32 n))
  | [n, addr] =>
    let disp ← signed32 n
    match (← before ")" addr).splitOn "," with
    | [base] => return .Addrmode (some (← gpr w base)) none (.inl disp)
    | [base, index, scale] =>
      let b ← if base == "" then pure none else some <$> gpr w base
      return .Addrmode b (some (← indexPart w index scale)) (.inl disp)
    | _ => none
  | _ => none

/-! The following are unconditional facts about the real printer. -/

theorem gpr8_roundtrip (r : Ireg) : gpr .byte (TargetPrinter.ireg8 r) = some r := by
  cases r <;> decide

theorem gpr16_roundtrip (r : Ireg) : gpr .word (TargetPrinter.ireg16 r) = some r := by
  cases r <;> decide

theorem gpr32_roundtrip (r : Ireg) : gpr .long (TargetPrinter.ireg32 r) = some r := by
  cases r <;> decide

theorem gpr64_roundtrip (r : Ireg) : gpr .quad (TargetPrinter.ireg64 r) = some r := by
  cases r <;> decide

theorem xmm_roundtrip (r : Freg) : xmm (TargetPrinter.freg r) = some r := by
  cases r <;> decide

theorem cond_roundtrip (c : Testcond) : cond (TargetPrinter.name_of_condition c) = some c := by
  cases c <;> decide

theorem neg_cond_roundtrip (c : Testcond) :
    (cond (TargetPrinter.name_of_neg_condition c)).map negate = some c := by
  cases c <;> decide

end LCC.ATT
