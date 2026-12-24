/-
  Execution of A64 machine words over registers and flat memory.

  The definitions follow the operation sections of the Arm Architecture
  Reference Manual for the instructions of `Inst`. A state has the general
  registers, the stack pointer, the low halves of the vector registers, the
  condition flags and one memory of 2^64 bytes that also holds the code.

  Simplifications: there is no address translation, memory is sequential, the
  upper halves of the vector registers are left out, and stores into code act
  on the next fetch. Whether accesses are permitted is not looked at here but
  in `Rights`.
  `none` stands for UNDEFINED and CONSTRAINED UNPREDICTABLE encodings and for
  an access through a stack pointer that is not 16-aligned.
-/
import LCC.AArch64.Machine.Encoding
import LCC.AArch64.Floats

namespace LCC.AArch64.Machine

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

abbrev Address := BitVec 64
abbrev Memory := Address → BitVec 8

structure MState where
  /-- X0 to X30; index 31 is not a register. -/
  x : Reg → BitVec 64
  sp : BitVec 64
  pc : Address
  /-- D0 to D31. -/
  d : Reg → BitVec 64
  flags : Flags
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

/-! ## Registers -/

namespace MState

/-- Operand register, with 31 as the zero register. -/
def r (s : MState) (n : Reg) : BitVec 64 := if n = 31 then 0 else s.x n

/-- Operand register, with 31 as the stack pointer. -/
def rsp (s : MState) (n : Reg) : BitVec 64 := if n = 31 then s.sp else s.x n

def setR (s : MState) (n : Reg) (v : BitVec 64) : MState :=
  if n = 31 then s else { s with x := upd s.x n v }

def setRsp (s : MState) (n : Reg) (v : BitVec 64) : MState :=
  if n = 31 then { s with sp := v } else { s with x := upd s.x n v }

def setD (s : MState) (n : Reg) (v : BitVec 64) : MState := { s with d := upd s.d n v }

def next (s : MState) : MState := { s with pc := s.pc + 4 }

end MState

/-! ## Integer operations -/

/-- Apply an operation at the operand size; 32-bit results are zero-extended. -/
def sized (sf : Bool) (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) (a b : BitVec 64) : BitVec 64 :=
  if sf then f a b else (f (a.setWidth 32) (b.setWidth 32)).setWidth 64

/-- AddWithCarry(): the sum, and flags from the unbounded sums. -/
def addWithCarry {w : Nat} (x y : BitVec w) (c : Bool) : BitVec w × Flags :=
  let r := x + y + (BitVec.ofBool c).setWidth w
  (r, { n := r.msb, z := r == 0#w,
        c := r.toNat != x.toNat + y.toNat + c.toNat,
        v := r.toInt != x.toInt + y.toInt + (c.toNat : Int) })

/-- ADD(S) and SUB(S) at the operand size. -/
def addSub (sf sub : Bool) (a b : BitVec 64) : BitVec 64 × Flags :=
  if sf then addWithCarry a (if sub then ~~~b else b) sub
  else
    let (r, f) := addWithCarry (a.setWidth 32) (if sub then ~~~(b.setWidth 32) else b.setWidth 32) sub
    (r.setWidth 64, f)

def logic {w : Nat} (op : Logic) (a b : BitVec w) : BitVec w :=
  match op with
  | .and | .ands => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b

/-- Flags of ANDS: C and V are cleared. -/
def logicFlags (sf : Bool) (r : BitVec 64) : Flags :=
  { n := if sf then r.msb else (r.setWidth 32).msb
    z := if sf then r == 0 else r.setWidth 32 == 0#32
    c := false, v := false }

/-- ShiftReg(): shift by a constant below the operand size. -/
def shiftConst {w : Nat} (type : BitVec 2) (amount : Nat) (x : BitVec w) : BitVec w :=
  if type = 0 then x <<< amount
  else if type = 1 then x >>> amount
  else if type = 2 then x.sshiftRight amount
  else x.rotateRight amount

def shiftReg (sf : Bool) (type : BitVec 2) (amount : BitVec 6) (x : BitVec 64) : Option (BitVec 64) :=
  if sf then some (shiftConst type amount.toNat x)
  else if amount.toNat < 32 then some ((shiftConst type amount.toNat (x.setWidth 32)).setWidth 64)
  else none

/-- ExtendReg(): UXTB, UXTH, UXTW, UXTX, SXTB, SXTH, SXTW, SXTX, then a left shift. -/
def extendReg (option : BitVec 3) (shift : Nat) (x : BitVec 64) : BitVec 64 :=
  let v : BitVec 64 :=
    if option = 0 then (x.setWidth 8).setWidth 64
    else if option = 1 then (x.setWidth 16).setWidth 64
    else if option = 2 then (x.setWidth 32).setWidth 64
    else if option = 4 then (x.setWidth 8).signExtend 64
    else if option = 5 then (x.setWidth 16).signExtend 64
    else if option = 6 then (x.setWidth 32).signExtend 64
    else x
  v <<< shift

/-- `k` ones. -/
def ones (k : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ k - 1)

/-- Repeat the low `e` bits, `e` being a power of two. -/
def replicate (e : Nat) (v : BitVec 64) : BitVec 64 :=
  [1, 2, 4, 8, 16, 32].foldl (fun v k => if e ≤ k then v ||| (v <<< k) else v) v

/-- DecodeBitMasks() for a logical immediate. -/
def decodeMask (sf : Bool) (N : BitVec 1) (immr imms : BitVec 6) : Option (BitVec 64) :=
  let sel := (N ++ ~~~imms).toNat
  if sel < 2 ∨ (sf = false ∧ N = 1) then none else
  let len := Nat.log2 sel
  let e := 2 ^ len
  let S := imms.toNat % e
  let R := immr.toNat % e
  if S = e - 1 then none else
  let w := ones (S + 1)
  let v := replicate e (((w >>> R) ||| (w <<< (e - R))) &&& ones e)
  some (if sf then v else (v.setWidth 32).setWidth 64)

/-- UBFM and SBFM by what they compute: a field that moves down (`imms ≥ immr`)
    or up, extended with zeros or with copies of its sign. -/
def moveField {w : Nat} (signed : Bool) (immr imms : Nat) (x : BitVec w) : BitVec w :=
  let extend := fun (k : Nat) (x : BitVec w) =>
    if signed then (x.setWidth k).signExtend w else (x.setWidth k).setWidth w
  if immr ≤ imms then extend (imms - immr + 1) (x >>> immr)
  else (extend (imms + 1) x) <<< (w - immr)

/-- BFM is not emitted by this compiler and stays undefined here. -/
def bitfield (sf : Bool) (op : Field) (N : BitVec 1) (immr imms : BitVec 6) (x : BitVec 64) :
    Option (BitVec 64) :=
  let signed := op == .sbfm
  if op = .bfm then none
  else if sf then if N = 1 then some (moveField signed immr.toNat imms.toNat x) else none
  else if N = 0 ∧ immr.toNat < 32 ∧ imms.toNat < 32 then
    some ((moveField signed immr.toNat imms.toNat (x.setWidth 32)).setWidth 64)
  else none

def moveWide {w : Nat} (op : Wide) (imm : BitVec 16) (pos : Nat) (old : BitVec w) : BitVec w :=
  match op with
  | .movz => imm.setWidth w <<< pos
  | .movn => ~~~(imm.setWidth w <<< pos)
  | .movk => (old &&& ~~~((BitVec.allOnes 16).setWidth w <<< pos)) ||| (imm.setWidth w <<< pos)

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
  if (parts 3 1 cond).2 = 1 ∧ cond ≠ 15 then !b else b

def alu2 {w : Nat} (op : Alu2) (a b : BitVec w) : BitVec w :=
  match op with
  | .udiv => a / b
  | .sdiv => a.sdiv b
  | .lslv => a <<< (b.toNat % w)
  | .lsrv => a >>> (b.toNat % w)
  | .asrv => a.sshiftRight (b.toNat % w)
  | .rorv => a.rotateRight (b.toNat % w)

/-- Number of bits after the sign bit that are equal to it. -/
def leadingSigns {w : Nat} (x : BitVec w) : BitVec w := (x ^^^ x.sshiftRight 1).clz - 1#w

/-- Reverse the bytes. -/
def reverseBytes : (n : Nat) → BitVec 64 → BitVec 64
  | 0, _ => 0
  | n + 1, x => ((x.setWidth 8).setWidth 64 <<< (8 * n)) ||| reverseBytes n (x >>> 8)

/-- Swap the bytes of each halfword. -/
def reverseHalves (x : BitVec 64) : BitVec 64 :=
  ((x >>> 8) &&& 0x00ff00ff00ff00ff#64) ||| ((x &&& 0x00ff00ff00ff00ff#64) <<< 8)

def alu1 (sf : Bool) (op : Alu1) (a : BitVec 64) : BitVec 64 :=
  let low := a.setWidth 32
  match op with
  | .rbit => if sf then a.reverse else low.reverse.setWidth 64
  | .rev16 => if sf then reverseHalves a else reverseHalves (low.setWidth 64)
  | .rev => if sf then reverseBytes 8 a else reverseBytes 4 (low.setWidth 64)
  | .clz => if sf then a.clz else low.clz.setWidth 64
  | .cls => if sf then leadingSigns a else (leadingSigns low).setWidth 64

/-- MADD, MSUB, SMULH, UMULH. -/
def multiply (op : Mul) (m a n : BitVec 64) : BitVec 64 :=
  match op with
  | .madd true => a + n * m
  | .madd false => (a.setWidth 32 + n.setWidth 32 * m.setWidth 32).setWidth 64
  | .msub true => a - n * m
  | .msub false => (a.setWidth 32 - n.setWidth 32 * m.setWidth 32).setWidth 64
  | .smulh => ((n.signExtend 128 * m.signExtend 128) >>> 64).setWidth 64
  | .umulh => ((n.setWidth 128 * m.setWidth 128) >>> 64).setWidth 64

/-- SMULH and UMULH have no third operand, and its field is 31. Other values
    are unpredictable. -/
def Mul.accepts (op : Mul) (a : Reg) : Bool :=
  match op with
  | .smulh | .umulh => a == 31
  | .madd _ | .msub _ => true

/-! ## Loads and stores -/

/-- Log2 of the number of bytes accessed. -/
def Access.scale : Access → Nat
  | .strb | .ldrb | .ldrsbx | .ldrsbw => 0
  | .strh | .ldrh | .ldrshx | .ldrshw => 1
  | .strw | .ldrw | .ldrsw | .strs | .ldrs => 2
  | .strx | .ldrx | .strd | .ldrd => 3

def Access.bytes (a : Access) : Nat := 2 ^ a.scale

/-- The access goes to a vector register. -/
def Access.vector : Access → Bool
  | .strs | .ldrs | .strd | .ldrd => true
  | _ => false

def Access.isLoad : Access → Bool
  | .strb | .strh | .strw | .strx | .strs | .strd => false
  | _ => true

/-- The register value of a load, from the bytes read. -/
def Access.extend (a : Access) (v : Nat) : BitVec 64 :=
  match a with
  | .ldrsbx => (BitVec.ofNat 8 v).signExtend 64
  | .ldrsbw => ((BitVec.ofNat 8 v).signExtend 32).setWidth 64
  | .ldrshx => (BitVec.ofNat 16 v).signExtend 64
  | .ldrshw => ((BitVec.ofNat 16 v).signExtend 32).setWidth 64
  | .ldrsw => (BitVec.ofNat 32 v).signExtend 64
  | _ => BitVec.ofNat 64 v

/-- One access at `addr`. The transferred register 31 is the zero register. -/
def access (a : Access) (addr : Address) (t : Reg) (s : MState) : MState :=
  if a.isLoad then
    let v := a.extend (readBytes s.mem addr a.bytes)
    if a.vector then s.setD t v else s.setR t v
  else { s with mem := writeBytes s.mem addr a.bytes (if a.vector then s.d t else s.r t) }

/-- CheckSPAlignment() for a base register. -/
def baseOk (s : MState) (n : Reg) : Bool := n != 31 || s.sp.toNat % 16 == 0

/-- Address of an access, and the base register after it. -/
def indexed (idx : Index) (base offset : BitVec 64) : Address × BitVec 64 :=
  match idx with
  | .off => (base + offset, base)
  | .post => (base, base + offset)
  | .pre => (base + offset, base + offset)

/-- Writeback to a register that is also transferred is unpredictable. -/
def writebackOk (idx : Index) (vector : Bool) (n t : Reg) : Bool :=
  idx == .off || vector || n == 31 || n != t

/-! ## Floating point -/

def dbl (x : BitVec 64) : Float := Float.of_bits x
def sgl (x : BitVec 64) : Float32' := Float32'.of_bits (x.setWidth 32)
def ofDbl (x : Float) : BitVec 64 := Float.to_bits x
def ofSgl (x : Float32') : BitVec 64 := (Float32'.to_bits x).setWidth 64

/-- FMAX and FMIN. An operand that is not a number propagates as it does in an
    addition; of two zeros the maximum is positive and the minimum negative. -/
def extreme (max ordered less greater : Bool) (nan a b : BitVec 64) : BitVec 64 :=
  if !ordered then nan
  else if greater then (if max then a else b)
  else if less then (if max then b else a)
  else if max then a &&& b else a ||| b

/-- Results in terms of the IEEE-754 operations with the AArch64 NaN rules. -/
def float2 (double : Bool) (op : Float2) (a b : BitVec 64) : BitVec 64 :=
  if double then
    let x := dbl a
    let y := dbl b
    let ends := (extreme · (Float.ordered x y) (Float.cmp .Clt x y) (Float.cmp .Cgt x y) (ofDbl (FP64.add x y)) a b)
    match op with
    | .mul => ofDbl (FP64.mul x y) | .div => ofDbl (FP64.div x y)
    | .add => ofDbl (FP64.add x y) | .sub => ofDbl (FP64.sub x y)
    | .nmul => ofDbl (Float.neg (FP64.mul x y))
    | .max => ends true | .min => ends false
  else
    let x := sgl a
    let y := sgl b
    let ends := (extreme · (Float32'.ordered x y) (Float32'.cmp .Clt x y) (Float32'.cmp .Cgt x y) (ofSgl (FP32.add x y))
      ((a.setWidth 32).setWidth 64) ((b.setWidth 32).setWidth 64))
    match op with
    | .mul => ofSgl (FP32.mul x y) | .div => ofSgl (FP32.div x y)
    | .add => ofSgl (FP32.add x y) | .sub => ofSgl (FP32.sub x y)
    | .nmul => ofSgl (Float32'.neg (FP32.mul x y))
    | .max => ends true | .min => ends false

/-- SCVTF, UCVTF: the nearest number, ties to even. -/
def floatOfInt (sf double unsigned : Bool) (a : BitVec 64) : BitVec 64 :=
  let low := a.setWidth 32
  if double then
    ofDbl (if sf then (if unsigned then Float.of_longu a else Float.of_long a)
      else (if unsigned then Float.of_intu low else Float.of_int low))
  else
    ofSgl (if sf then (if unsigned then Float32'.of_longu a else Float32'.of_long a)
      else (if unsigned then Float32'.of_intu low else Float32'.of_int low))

/-- What FCVTZS and FCVTZU give for numbers out of range, and zero for NaN. -/
def saturate (w : Nat) (unsigned negative positive : Bool) : BitVec w :=
  if positive then (if unsigned then BitVec.allOnes w else BitVec.intMax w)
  else if negative then (if unsigned then 0 else BitVec.intMin w)
  else 0

/-- FCVTZS, FCVTZU: round towards zero. -/
def intOfFloat (sf double unsigned : Bool) (a : BitVec 64) : BitVec 64 :=
  if double then
    let x := dbl a
    let out := fun w => saturate w unsigned (Float.cmp .Clt x Float.zero) (Float.cmp .Cgt x Float.zero)
    if sf then (if unsigned then Float.to_longu x else Float.to_long x).getD (out 64)
    else ((if unsigned then Float.to_intu x else Float.to_int x).getD (out 32)).setWidth 64
  else
    let x := sgl a
    let out := fun w => saturate w unsigned (Float32'.cmp .Clt x Float32'.zero) (Float32'.cmp .Cgt x Float32'.zero)
    if sf then (if unsigned then Float32'.to_longu x else Float32'.to_long x).getD (out 64)
    else ((if unsigned then Float32'.to_intu x else Float32'.to_int x).getD (out 32)).setWidth 64

def float1 (op : Float1) (a : BitVec 64) : BitVec 64 :=
  match op with
  | .mov true => a
  | .mov false => (a.setWidth 32).setWidth 64
  | .abs true => ofDbl (Float.abs (dbl a))
  | .abs false => ofSgl (Float32'.abs (sgl a))
  | .neg true => ofDbl (Float.neg (dbl a))
  | .neg false => ofSgl (Float32'.neg (sgl a))
  | .sqrt true => ofDbl (FP64.sqrt (dbl a))
  | .sqrt false => ofSgl (FP32.sqrt (sgl a))
  | .toSingle => ofSgl (Archi.arch.to_single (dbl a))
  | .toDouble => ofDbl (Archi.arch.of_single (sgl a))

/-- FMADD and its negated forms: `±a ± n * m` with one rounding. -/
def float3 (double negate sub : Bool) (m a n : BitVec 64) : BitVec 64 :=
  let negProduct := negate != sub
  if double then
    ofDbl (FP64.fma (if negProduct then Float.neg (dbl n) else dbl n) (dbl m)
      (if negate then Float.neg (dbl a) else dbl a))
  else
    ofSgl (FP32.fma (if negProduct then Float32'.neg (sgl n) else sgl n) (sgl m)
      (if negate then Float32'.neg (sgl a) else sgl a))

/-- FCMP: less, equal, greater, unordered. -/
def compareFlags (less equal ordered : Bool) : Flags :=
  if !ordered then { n := false, z := false, c := true, v := true }
  else if equal then { n := false, z := true, c := true, v := false }
  else if less then { n := true, z := false, c := false, v := false }
  else { n := false, z := false, c := true, v := false }

def floatCompare (double : Bool) (a b : BitVec 64) : Flags :=
  if double then
    compareFlags (Float.cmp .Clt (dbl a) (dbl b)) (Float.cmp .Ceq (dbl a) (dbl b))
      (Float.ordered (dbl a) (dbl b))
  else
    compareFlags (Float32'.cmp .Clt (sgl a) (sgl b)) (Float32'.cmp .Ceq (sgl a) (sgl b))
      (Float32'.ordered (sgl a) (sgl b))

/-- VFPExpandImm(). -/
def expandImm (double : Bool) (imm : BitVec 8) : BitVec 64 :=
  let (sign, rest) := parts 1 7 imm
  let (b, rest) := parts 1 6 rest
  if double then
    sign ++ (~~~b ++ (BitVec.replicate 8 b ++ (rest ++ 0#48)))
  else
    (sign ++ (~~~b ++ (BitVec.replicate 5 b ++ (rest ++ 0#19)))).setWidth 64

/-! ## Instructions -/

/-- Branch offsets count words. -/
def target (pc : Address) {w : Nat} (imm : BitVec w) : Address := pc + imm.signExtend 64 <<< 2

/-- Execute one instruction. Every case sets the program counter. -/
def exec (i : Inst) (s : MState) : Option MState :=
  match i with
  | .adr page imm d =>
    some <| (s.setR d (if page then (s.pc &&& ~~~0xfff#64) + imm.signExtend 64 <<< 12
      else s.pc + imm.signExtend 64)).next
  | .addImm sf sub flags shift imm n d =>
    let (r, f) := addSub sf sub (s.rsp n) (imm.setWidth 64 <<< (if shift then 12 else 0))
    some (if flags then { s.setR d r with flags := f } else s.setRsp d r).next
  | .logicImm sf op N immr imms n d => do
    let m ← decodeMask sf N immr imms
    let r := sized sf (logic op) (s.r n) m
    return (if op = .ands then { s.setR d r with flags := logicFlags sf r } else s.setRsp d r).next
  | .moveWide sf op hw imm d =>
    if sf then some (s.setR d (moveWide op imm (16 * hw.toNat) (s.r d))).next
    else if hw.toNat < 2 then
      some (s.setR d ((moveWide op imm (16 * hw.toNat) ((s.r d).setWidth 32)).setWidth 64)).next
    else none
  | .bitfield sf op N immr imms n d => do
    let r ← bitfield sf op N immr imms (s.r n)
    return (s.setR d r).next
  | .branchCond cond imm => some (if holds cond s.flags then { s with pc := target s.pc imm } else s.next)
  | .branch link imm =>
    some { (if link then s.setR 30 (s.pc + 4) else s) with pc := target s.pc imm }
  | .compareBranch sf nonzero imm t =>
    let zero := if sf then s.r t == 0 else (s.r t).setWidth 32 == 0#32
    some (if zero != nonzero then { s with pc := target s.pc imm } else s.next)
  | .testBranch nonzero b imm t =>
    some (if (s.r t).getLsbD b.toNat == nonzero then { s with pc := target s.pc imm } else s.next)
  | .jump op n =>
    some { (if op = .blr then s.setR 30 (s.pc + 4) else s) with pc := s.r n }
  | .nop => some s.next
  | .pair idx load imm t2 n t =>
    if baseOk s n && writebackOk idx false n t && writebackOk idx false n t2 && !(load && t == t2) then
      let (a, b) := indexed idx (s.rsp n) (imm.signExtend 64 <<< 3)
      let s' :=
        if load then
          (s.setR t (BitVec.ofNat 64 (readBytes s.mem a 8))).setR t2
            (BitVec.ofNat 64 (readBytes s.mem (a + 8) 8))
        else { s with mem := writeBytes (writeBytes s.mem a 8 (s.r t)) (a + 8) 8 (s.r t2) }
      some (if idx = .off then s' else s'.setRsp n b).next
    else none
  | .memImm a imm n t =>
    if baseOk s n then some (access a (s.rsp n + imm.setWidth 64 <<< a.scale) t s).next else none
  | .memIdx a idx imm n t =>
    if baseOk s n && writebackOk idx a.vector n t then
      let (addr, b) := indexed idx (s.rsp n) (imm.signExtend 64)
      let s' := access a addr t s
      some (if idx = .off then s' else s'.setRsp n b).next
    else none
  | .memReg a m ext scaled n t =>
    if baseOk s n && ext.getLsbD 1 then
      let offset := extendReg ext (if scaled then a.scale else 0) (s.r m)
      some (access a (s.rsp n + offset) t s).next
    else none
  | .logicReg sf op shift invert m amount n d => do
    let b ← shiftReg sf shift amount (s.r m)
    let r := sized sf (logic op) (s.r n) (if invert then ~~~b else b)
    let s' := s.setR d r
    return (if op = .ands then { s' with flags := logicFlags sf r } else s').next
  | .addReg sf sub flags shift m amount n d =>
    if shift = 3 then none else do
    let b ← shiftReg sf shift amount (s.r m)
    let (r, f) := addSub sf sub (s.r n) b
    let s' := s.setR d r
    return (if flags then { s' with flags := f } else s').next
  | .addExt sf sub flags m ext amount n d =>
    if 4 < amount.toNat then none else
    let (r, f) := addSub sf sub (s.rsp n) (extendReg ext amount.toNat (s.r m))
    some (if flags then { s.setR d r with flags := f } else s.setRsp d r).next
  | .select sf inc m cond n d =>
    let a := s.r n
    let b := if inc then s.r m + 1 else s.r m
    let r := if holds cond s.flags then a else b
    some (s.setR d (if sf then r else (r.setWidth 32).setWidth 64)).next
  | .alu2 sf op m n d => some (s.setR d (sized sf (alu2 op) (s.r n) (s.r m))).next
  | .alu1 sf op n d => some (s.setR d (alu1 sf op (s.r n))).next
  | .mul op m a n d =>
    if op.accepts a then some (s.setR d (multiply op (s.r m) (s.r a) (s.r n))).next else none
  | .float1 op n d => some (s.setD d (float1 op (s.d n))).next
  | .float2 double op m n d => some (s.setD d (float2 double op (s.d n) (s.d m))).next
  | .float3 double negate sub m a n d =>
    some (s.setD d (float3 double negate sub (s.d m) (s.d a) (s.d n))).next
  | .floatCmp double m n => some { s.next with flags := floatCompare double (s.d n) (s.d m) }
  | .floatCmpZero double n => some { s.next with flags := floatCompare double (s.d n) 0 }
  | .floatImm double imm d => some (s.setD d (expandImm double imm)).next
  | .floatSelect double m cond n d =>
    let r := if holds cond s.flags then s.d n else s.d m
    some (s.setD d (if double then r else (r.setWidth 32).setWidth 64)).next
  | .floatOfBits double n d =>
    some (s.setD d (if double then s.r n else ((s.r n).setWidth 32).setWidth 64)).next
  | .bitsOfFloat double n d =>
    some (s.setR d (if double then s.d n else ((s.d n).setWidth 32).setWidth 64)).next
  | .floatOfInt sf double unsigned n d => some (s.setD d (floatOfInt sf double unsigned (s.r n))).next
  | .intOfFloat sf double unsigned n d => some (s.setR d (intOfFloat sf double unsigned (s.d n))).next

/-! ## Fetching -/

def fetch (s : MState) : Word := BitVec.ofNat 32 (readBytes s.mem s.pc 4)

/-- Fetch, decode and execute the word at the program counter. -/
def advance (s : MState) : Option MState :=
  if s.pc.toNat % 4 = 0 then (decode (fetch s)).bind (exec · s) else none

end LCC.AArch64.Machine
