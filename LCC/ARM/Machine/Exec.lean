/- Execution of A32 instruction words over registers and flat memory.

   The definitions follow the operation sections of the Arm Architecture
   Reference Manual for the instructions of `Inst`. A state has the core
   registers, D0 to D15, both sets of condition flags, and one memory of 2^32
   bytes that also holds the code.

   Simplifications: there is no address translation, memory is sequential and
   little-endian, and stores into code act on the next fetch. `none` stands for
   UNDEFINED and UNPREDICTABLE encodings, for uses of the program counter that
   the compiler does not need, and for accesses that are not aligned, some of
   which the processor allows. A jump to an address that is not a multiple of 4
   is a switch to Thumb code, or unpredictable. Here it leaves that address in
   the program counter, and nothing can be fetched from it. -/
import LCC.ARM.Machine.Encoding
import LCC.Target.Float

namespace LCC.ARM.A32

abbrev Address := BitVec 32
abbrev Memory := Address → BitVec 8

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

structure MState where
  /-- R0 to R14. Index 15 is not used. -/
  x : Reg → BitVec 32
  pc : Address
  d : Reg → BitVec 64
  flags : Flags
  /-- The flags of the floating-point status register. -/
  fflags : Flags
  mem : Memory

/-! ## Memory -/

def upd {A : Type} [DecidableEq A] {B : Type} (f : A → B) (a : A) (b : B) : A → B :=
  fun a' => if a' = a then b else f a'

/-- `n` bytes from address `a`, little-endian. -/
def readBytes (m : Memory) (a : Address) : Nat → Nat
  | 0 => 0
  | n + 1 => (m a).toNat + readBytes m (a + 1) n * 256

/-- The low `n` bytes of `v` at address `a`, little-endian. -/
def writeBytes (m : Memory) (a : Address) : Nat → BitVec 64 → Memory
  | 0, _ => m
  | n + 1, v => writeBytes (upd m a (v.setWidth 8)) (a + 1) n (v >>> 8)

def aligned (a : Address) (n : Nat) : Bool := a.toNat % n == 0

/-! ## Registers -/

def low (w : BitVec 64) : BitVec 32 := w.setWidth 32
def high (w : BitVec 64) : BitVec 32 := (w >>> 32).setWidth 32
def join (h l : BitVec 32) : BitVec 64 := h ++ l

namespace MState

/-- An operand. The program counter reads as the address of the instruction
    plus 8. -/
def r (s : MState) (n : Reg) : BitVec 32 := if n = 15 then s.pc + 8 else s.x n

def setR (s : MState) (n : Reg) (v : BitVec 32) : MState := { s with x := upd s.x n v }
def setD (s : MState) (n : Reg) (v : BitVec 64) : MState := { s with d := upd s.d n v }
/-- The low half of a D register, which is an S register. -/
def setS (s : MState) (n : Reg) (v : BitVec 32) : MState := s.setD n (join (high (s.d n)) v)
def next (s : MState) : MState := { s with pc := s.pc + 4 }

/-- S registers by number. -/
def getS (s : MState) (f : BitVec 5) : BitVec 32 :=
  if (parts 4 1 f).2 = 1 then high (s.d (parts 4 1 f).1) else low (s.d (parts 4 1 f).1)
def putS (s : MState) (f : BitVec 5) (v : BitVec 32) : MState :=
  let n := (parts 4 1 f).1
  if (parts 4 1 f).2 = 1 then s.setD n (join v (low (s.d n))) else s.setS n v

end MState

/-! ## Integer operations -/

/-- AddWithCarry(): the sum, and flags from the unbounded sums. -/
def addWithCarry (x y : BitVec 32) (c : Bool) : BitVec 32 × Flags :=
  let r := x + y + (BitVec.ofBool c).setWidth 32
  (r, { n := r.msb, z := r == 0#32
        c := r.toNat != x.toNat + y.toNat + c.toNat
        v := r.toInt != x.toInt + y.toInt + (c.toNat : Int) })

/-- Shift by an immediate. LSR and ASR by 0 stand for 32, ROR by 0 for RRX,
    which is not used. -/
def shiftConst (type : BitVec 2) (n : Nat) (v : BitVec 32) : Option (BitVec 32) :=
  if type = 0 then some (v <<< n)
  else if type = 1 then some (v >>> (if n = 0 then 32 else n))
  else if type = 2 then some (v.sshiftRight (if n = 0 then 32 else n))
  else if n = 0 then none else some (v.rotateRight n)

/-- Shift by the low byte of a register. -/
def shiftVar (type : BitVec 2) (n : Nat) (v : BitVec 32) : BitVec 32 :=
  if type = 0 then v <<< n
  else if type = 1 then v >>> n
  else if type = 2 then v.sshiftRight n
  else v.rotateRight (n % 32)

def operand (s : MState) : Operand → Option (BitVec 32)
  | .imm rot val => some ((val.setWidth 32).rotateRight (2 * rot.toNat))
  | .shift m ty n => shiftConst ty n.toNat (s.r m)
  | .shiftReg m ty n =>
    if m = 15 ∨ n = 15 then none else some (shiftVar ty ((s.x n).setWidth 8).toNat (s.x m))

/-- Arithmetic and its flags, or a logical operation without flags. -/
def alu (op : Alu) (a b : BitVec 32) (c : Bool) : BitVec 32 × Option Flags :=
  let sum := fun (x y : BitVec 32) (c : Bool) => ((addWithCarry x y c).1, some (addWithCarry x y c).2)
  match op with
  | .add => sum a b false
  | .adc => sum a b c
  | .sub => sum a (~~~b) true
  | .sbc => sum a (~~~b) c
  | .rsb => sum (~~~a) b true
  | .rsc => sum (~~~a) b c
  | .and => (a &&& b, none)
  | .orr => (a ||| b, none)
  | .eor => (a ^^^ b, none)
  | .bic => (a &&& ~~~b, none)
  | .mov => (b, none)
  | .mvn => (~~~b, none)

/-- ConditionHolds(). -/
def holds (cond : BitVec 4) (f : Flags) : Bool :=
  let k := (parts 3 1 cond).1
  let b :=
    if k = 0 then f.z
    else if k = 1 then f.c
    else if k = 2 then f.n
    else if k = 3 then f.v
    else if k = 4 then f.c && !f.z
    else if k = 5 then f.n == f.v
    else if k = 6 then f.n == f.v && !f.z
    else true
  if (parts 3 1 cond).2 = 1 then !b else b

def reverse4 (v : BitVec 32) : BitVec 32 :=
  (v.extractLsb' 0 8) ++ ((v.extractLsb' 8 8) ++ ((v.extractLsb' 16 8) ++ (v.extractLsb' 24 8)))

def reverse22 (v : BitVec 32) : BitVec 32 :=
  ((v >>> 8) &&& 0x00ff00ff#32) ||| ((v &&& 0x00ff00ff#32) <<< 8)

/-! ## Loads and stores -/

/-- Address of an access, and the base register after it. -/
def indexed (idx : Index) (up : Bool) (base offset : BitVec 32) : Address × BitVec 32 :=
  let a := if up then base + offset else base - offset
  match idx with
  | .off => (a, base)
  | .post => (base, a)
  | .pre => (a, a)

/-- Loads and stores of core registers: the transfer, then the base. -/
def transfer (s : MState) (load : Bool) (bytes : Nat) (extend : Nat → BitVec 32) (idx : Index) (up : Bool)
    (n t : Reg) (offset : BitVec 32) : Option MState :=
  let (a, b) := indexed idx up (s.r n) offset
  if t = 15 ∨ (idx ≠ .off ∧ (n = 15 ∨ n = t)) ∨ aligned a bytes = false then none
  else
    let s' := if load then s.setR t (extend (readBytes s.mem a bytes))
      else { s with mem := writeBytes s.mem a bytes ((s.x t).setWidth 64) }
    some (if idx = .off then s' else s'.setR n b)

def Half.load : Half → Bool
  | .strh => false
  | _ => true

def Half.bytes : Half → Nat
  | .ldrsb => 1
  | _ => 2

def Half.extend (h : Half) (v : Nat) : BitVec 32 :=
  match h with
  | .ldrsb => (BitVec.ofNat 8 v).signExtend 32
  | .ldrsh => (BitVec.ofNat 16 v).signExtend 32
  | _ => BitVec.ofNat 32 v

/-! ## Floating point -/

section
variable (t : Target)

def dbl (w : BitVec 64) : Float := Float.of_bits w
def sgl (w : BitVec 32) : Float32' := Float32'.of_bits w

def fp2Double (op : Fp2) (a b : BitVec 64) : BitVec 64 :=
  Float.to_bits (match op with
    | .add => Target.fp64.add t (dbl a) (dbl b)
    | .sub => Target.fp64.sub t (dbl a) (dbl b)
    | .mul => Target.fp64.mul t (dbl a) (dbl b)
    | .div => Target.fp64.div t (dbl a) (dbl b))

def fp2Single (op : Fp2) (a b : BitVec 32) : BitVec 32 :=
  Float32'.to_bits (match op with
    | .add => Target.fp32.add t (sgl a) (sgl b)
    | .sub => Target.fp32.sub t (sgl a) (sgl b)
    | .mul => Target.fp32.mul t (sgl a) (sgl b)
    | .div => Target.fp32.div t (sgl a) (sgl b))

/-- VCMP: less, equal, greater, unordered. -/
def compareFlags (o : Option Ordering) : Flags :=
  match o with
  | none => { n := false, z := false, c := true, v := true }
  | some .eq => { n := false, z := true, c := true, v := false }
  | some .lt => { n := true, z := false, c := false, v := false }
  | some .gt => { n := false, z := false, c := true, v := false }

/-- What VCVT gives for numbers out of range, and zero for NaN. -/
def saturate (unsigned less greater : Bool) : BitVec 32 :=
  if greater then (if unsigned then BitVec.allOnes 32 else BitVec.intMax 32)
  else if less then (if unsigned then 0 else BitVec.intMin 32)
  else 0

/-- VCVT to an integer: round towards zero. -/
def intOfDouble (unsigned : Bool) (w : BitVec 64) : BitVec 32 :=
  let x := dbl w
  (if unsigned then Float.to_intu x else Float.to_int x).getD
    (saturate unsigned (Float.cmp .Clt x Float.zero) (Float.cmp .Cgt x Float.zero))

def intOfSingle (unsigned : Bool) (w : BitVec 32) : BitVec 32 :=
  let x := sgl w
  (if unsigned then Float32'.to_intu x else Float32'.to_int x).getD
    (saturate unsigned (Float32'.cmp .Clt x Float32'.zero) (Float32'.cmp .Cgt x Float32'.zero))

def fp1 (op : Fp1) (double : Bool) (d m : Reg) (s : MState) : MState :=
  let a := s.d m
  let b := low (s.d m)
  match op with
  | .abs => if double then s.setD d (Float.abs (dbl a)).to_bits else s.setS d (Float32'.abs (sgl b)).to_bits
  | .neg => if double then s.setD d (Float.neg (dbl a)).to_bits else s.setS d (Float32'.neg (sgl b)).to_bits
  | .sqrt =>
    if double then s.setD d (Float.to_bits (Target.fp64.sqrt t (dbl a))) else s.setS d (Float32'.to_bits (Target.fp32.sqrt t (sgl b)))
  | .cmp =>
    { s with fflags := compareFlags (if double then Float.compare (dbl (s.d d)) (dbl a)
        else Float32'.compare (sgl (low (s.d d))) (sgl b)) }
  | .cvt => if double then s.setS d (t.to_single (dbl a)).to_bits else s.setD d (t.of_single (sgl b)).to_bits
  | .ofInt => if double then s.setD d (Float.of_int b).to_bits else s.setS d (Float32'.of_int b).to_bits
  | .ofIntu => if double then s.setD d (Float.of_intu b).to_bits else s.setS d (Float32'.of_intu b).to_bits
  | .toInt => s.setS d (if double then intOfDouble false a else intOfSingle false b)
  | .toIntu => s.setS d (if double then intOfDouble true a else intOfSingle true b)

/-! ## Instructions -/

/-- Execute one instruction whose condition holds. -/
def exec (i : Inst) (s : MState) : Option MState :=
  match i with
  | .alu op flags n d o => do
    let b ← operand s o
    let (r, f) := alu op (s.r n) b s.flags.c
    if d = 15 ∨ ((op = .mov ∨ op = .mvn) ∧ n ≠ 0) then none
    match flags, f with
    | false, _ => return (s.setR d r).next
    | true, some f => return { (s.setR d r).next with flags := f }
    | true, none => none
  | .cmp neg n o => do
    let b ← operand s o
    return { s.next with flags := (addWithCarry (s.r n) (if neg then b else ~~~b) (!neg)).2 }
  | .wide top imm d =>
    if d = 15 then none
    else some (s.setR d (if top then imm ++ (s.x d).setWidth 16 else imm.setWidth 32)).next
  | .mul op h l a b =>
    if h = 15 ∨ l = 15 ∨ a = 15 ∨ b = 15 then none else
    match op with
    | .mul => if l = 0 then some (s.setR h (s.x b * s.x a)).next else none
    | .mla => some (s.setR h (s.x b * s.x a + s.x l)).next
    | .umull =>
      let p := (s.x b).setWidth 64 * (s.x a).setWidth 64
      if h = l then none else some ((s.setR l (low p)).setR h (high p)).next
    | .smull =>
      let p := (s.x b).signExtend 64 * (s.x a).signExtend 64
      if h = l then none else some ((s.setR l (low p)).setR h (high p)).next
  | .div signed d n m =>
    if d = 15 ∨ n = 15 ∨ m = 15 then none
    else some (s.setR d (if signed then (s.x n).sdiv (s.x m) else s.x n / s.x m)).next
  | .unary op d m =>
    if d = 15 ∨ m = 15 then none
    else some (s.setR d (match op with
      | .clz => (s.x m).clz | .rev => reverse4 (s.x m) | .rev16 => reverse22 (s.x m))).next
  | .sbfx d n lsb w =>
    if d = 15 ∨ n = 15 ∨ 32 ≤ lsb.toNat + w.toNat then none
    else some (s.setR d (((s.x n >>> lsb.toNat).setWidth (w.toNat + 1)).signExtend 32)).next
  | .mem load byte up idx n t o => do
    let offset ← match o with
      | .imm v => some (v.setWidth 32)
      | .shift m ty k => if m = 15 then none else shiftConst ty k.toNat (s.x m)
    let s' ← transfer s load (if byte then 1 else 4) (BitVec.ofNat 32) idx up n t offset
    return s'.next
  | .half op up idx n t o => do
    let offset ← match o with
      | .imm v => some (v.setWidth 32)
      | .reg m => if m = 15 then none else some (s.x m)
    let s' ← transfer s op.load op.bytes op.extend idx up n t offset
    return s'.next
  | .branch link imm =>
    some { (if link then s.setR 14 (s.pc + 4) else s) with pc := s.pc + 8 + imm.signExtend 32 <<< 2 }
  | .jump link m =>
    if m = 15 then none
    else some { (if link then s.setR 14 (s.pc + 4) else s) with pc := s.x m }
  | .fp2 op double n d m =>
    some (if double then s.setD d (fp2Double t op (s.d n) (s.d m))
      else s.setS d (fp2Single t op (low (s.d n)) (low (s.d m)))).next
  | .fp1 op double d m => some (fp1 t op double d m s).next
  | .fcmpz double d =>
    some { s.next with fflags := compareFlags (if double then Float.compare (dbl (s.d d)) Float.zero
      else Float32'.compare (sgl (low (s.d d))) Float32'.zero) }
  | .fmovd d m => some (s.setD d (s.d m)).next
  | .fmovs d m => some (s.putS d (s.getS m)).next
  | .core toCore f r =>
    if r = 15 then none else some (if toCore then s.setR r (s.getS f) else s.putS f (s.x r)).next
  | .core2 toCore r r2 m =>
    if r = 15 ∨ r2 = 15 ∨ (toCore ∧ r = r2) then none
    else some (if toCore then (s.setR r (low (s.d m))).setR r2 (high (s.d m))
      else s.setD m (join (s.x r2) (s.x r))).next
  | .fmem load double up imm n d =>
    let offset := imm.setWidth 32 <<< 2
    let a := if up then s.r n + offset else s.r n - offset
    if aligned a 4 = false then none
    else some (if load then
        (if double then s.setD d (BitVec.ofNat 64 (readBytes s.mem a 8)) else s.setS d (BitVec.ofNat 32 (readBytes s.mem a 4)))
      else { s with mem := writeBytes s.mem a (if double then 8 else 4) (s.d d) }).next
  | .fflags => some { s.next with flags := s.fflags }

/-! ## Fetching -/

def fetch (s : MState) : Word := BitVec.ofNat 32 (readBytes s.mem s.pc 4)

/-- Fetch, decode and execute the word at the program counter. -/
def advance (s : MState) : Option MState :=
  if aligned s.pc 4 then
    (decode (fetch s)).bind fun (c, i) => if holds c s.flags then exec t i s else some s.next
  else none

end

end LCC.ARM.A32
