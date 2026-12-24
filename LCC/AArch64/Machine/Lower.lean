/-
  From expanded assembly to machine instructions, once addresses are known.

  Every operand is checked by computing back its meaning: an immediate is
  accepted when the machine reads the wanted number from it, a branch when
  the machine jumps from here to the wanted address. Anything that does not
  fit is refused, so the search for an encoding needs no proof.

  Operand forms follow what LLVM and GNU as choose for the printed text, and
  what their linkers make of the relocations. `Ploadsymbol` takes the form
  after relaxation of the load from the global offset table.
-/
import LCC.AArch64.Machine.Exec
import LCC.AArch64.Expanded

namespace LCC.AArch64.Machine
open Asm

/-! ## Registers and conditions -/

def xr : Ireg → Reg
  | .X0 => 0 | .X1 => 1 | .X2 => 2 | .X3 => 3 | .X4 => 4 | .X5 => 5 | .X6 => 6 | .X7 => 7
  | .X8 => 8 | .X9 => 9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13 | .X14 => 14
  | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20 | .X21 => 21
  | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27 | .X28 => 28
  | .X29 => 29 | .X30 => 30

def dr : Freg → Reg
  | .D0 => 0 | .D1 => 1 | .D2 => 2 | .D3 => 3 | .D4 => 4 | .D5 => 5 | .D6 => 6 | .D7 => 7
  | .D8 => 8 | .D9 => 9 | .D10 => 10 | .D11 => 11 | .D12 => 12 | .D13 => 13 | .D14 => 14
  | .D15 => 15 | .D16 => 16 | .D17 => 17 | .D18 => 18 | .D19 => 19 | .D20 => 20 | .D21 => 21
  | .D22 => 22 | .D23 => 23 | .D24 => 24 | .D25 => 25 | .D26 => 26 | .D27 => 27 | .D28 => 28
  | .D29 => 29 | .D30 => 30 | .D31 => 31

/-- Register or zero. -/
def zr : Ireg0 → Reg
  | .RR0 r => xr r
  | .XZR => 31

/-- Register or stack pointer. -/
def sr : Iregsp → Reg
  | .RR1 r => xr r
  | .XSP => 31

def wide : Isize → Bool
  | .W => false
  | .X => true

def double : Fsize → Bool
  | .S => false
  | .D => true

def condition : Testcond → BitVec 4
  | .TCeq => 0 | .TCne => 1 | .TChs => 2 | .TClo => 3 | .TCmi => 4 | .TCpl => 5
  | .TChi => 8 | .TCls => 9 | .TCge => 10 | .TClt => 11 | .TCgt => 12 | .TCle => 13

/-! ## Operands -/

/-- An immediate as the machine sees it. -/
def constant : Isize → Int → BitVec 64
  | .W, n => (I32.repr n).setWidth 64
  | .X, n => I64.repr n

def addImmediate (sf sub flags : Bool) (k : BitVec 64) (n d : Reg) : Option Inst :=
  let shift := decide (4096 ≤ k.toNat)
  let imm := (if shift then k >>> 12 else k).setWidth 12
  if imm.setWidth 64 <<< (if shift then 12 else 0) = k then some (.addImm sf sub flags shift imm n d)
  else none

/-- Number of ones. -/
def ones? (k : BitVec 64) : Nat := (List.range 64).countP fun i => k.getLsbD i

/-- The fields of a logical immediate, by search over period and rotation. -/
def encodeMask (sf : Bool) (k : BitVec 64) : Option (BitVec 1 × BitVec 6 × BitVec 6) :=
  let full := if sf then k else k ||| (k <<< 32)
  let candidates := [1, 2, 3, 4, 5, 6].flatMap fun len =>
    let e := 2 ^ len
    let elem := full &&& ones e
    if replicate e elem = full then
      let S := ones? elem - 1
      (List.range e).map fun R =>
        (if len = 6 then 1#1 else 0#1, BitVec.ofNat 6 R, BitVec.ofNat 6 (64 - 2 * e + S))
    else []
  candidates.find? fun (N, immr, imms) => decodeMask sf N immr imms = some k

def logicImmediate (sf : Bool) (op : Logic) (k : BitVec 64) (n d : Reg) : Option Inst :=
  match encodeMask sf k with
  | some (N, immr, imms) =>
    if decodeMask sf N immr imms = some k then some (.logicImm sf op N immr imms n d) else none
  | none => none

/-- A shift amount below the operand size. -/
def amount (sf : Bool) (n : Int32) : Option (BitVec 6) :=
  if n.toNat < (if sf then 64 else 32) then some (n.setWidth 6) else none

def shiftOperand (sf : Bool) : ShiftOp → Option (BitVec 2 × BitVec 6)
  | .SOnone => some (0, 0)
  | .SOlsl n => (amount sf n).map (0, ·)
  | .SOlsr n => (amount sf n).map (1, ·)
  | .SOasr n => (amount sf n).map (2, ·)
  | .SOror n => (amount sf n).map (3, ·)

def extendOperand (x : ExtendOp) : Option (BitVec 3 × BitVec 3) :=
  let (option, n) : BitVec 3 × Int32 := match x with
    | .EOuxtb n => (0, n) | .EOuxth n => (1, n) | .EOuxtw n => (2, n) | .EOuxtx n => (3, n)
    | .EOsxtb n => (4, n) | .EOsxth n => (5, n) | .EOsxtw n => (6, n)
  if n.toNat ≤ 4 then some (option, n.setWidth 3) else none

/-! ## Addresses -/

structure Env where
  /-- The code of the function and its address. -/
  code : Code
  base : Address
  symbol : Ident → Option Address
  /-- Where a floating-point constant is stored, by size and bits. -/
  literal : Bool → BitVec 64 → Option Address

/-- Byte offset of a label. -/
def labelOffset (l : Label) : Code → Option Nat
  | [] => none
  | i :: c => if is_label l i then some 0 else (labelOffset l c).map (Expand.byteSize i + ·)

namespace Env
variable (e : Env)

def label (l : Label) : Option Address :=
  (labelOffset l e.code).map fun n => e.base + BitVec.ofNat 64 n

def symbolAt (id : Ident) (ofs : Ptrofs) : Option Address := (e.symbol id).map (· + ofs)

end Env

/-- The branch offset from `pc` to `dst`, when the field can hold it. -/
def reach (w : Nat) (pc dst : Address) : Option (BitVec w) :=
  let imm := ((dst - pc).sshiftRight 2).setWidth w
  if target pc imm = dst then some imm else none

def low12 (a : Address) : BitVec 64 := a &&& 0xfff#64
def page (a : Address) : BitVec 64 := a &&& ~~~0xfff#64

def adrp (pc dst : Address) (d : Reg) : Option Inst :=
  let imm : BitVec 21 := ((page dst - page pc).sshiftRight 12).setWidth 21
  if page pc + imm.signExtend 64 <<< 12 = page dst then some (.adr true imm d) else none

/-- ADD of the low 12 bits of an address. -/
def addLow (a : Address) (n d : Reg) : Inst := .addImm true false false false (low12 a |>.setWidth 12) n d

/-! ## Loads and stores -/

/-- Unsigned scaled offset, or else a signed byte offset. -/
def offsetAccess (a : Access) (k : BitVec 64) (n t : Reg) : Option Inst :=
  let imm := (k >>> a.scale).setWidth 12
  if imm.setWidth 64 <<< a.scale = k then some (.memImm a imm n t)
  else if (k.setWidth 9).signExtend 64 = k then some (.memIdx a .off (k.setWidth 9) n t)
  else none

/-- An index register shifted by the size of the access or by nothing. -/
def indexAccess (a : Access) (option : BitVec 3) (k : Int32) (m n t : Reg) : Option Inst :=
  if k.toNat = a.scale then some (.memReg a m option true n t)
  else if k = 0 then some (.memReg a m option false n t)
  else none

def writebackAccess (a : Access) (idx : Index) (k : BitVec 64) (n t : Reg) : Option Inst :=
  if (k.setWidth 9).signExtend 64 = k then some (.memIdx a idx (k.setWidth 9) n t) else none

def lowerAccess (e : Env) (a : Access) (t : Reg) : Asm.Addressing → Option Inst
  | .ADimm b k => offsetAccess a k (sr b) t
  | .ADreg b r => some (.memReg a (xr r) 3 false (sr b) t)
  | .ADlsl b r k => indexAccess a 3 k (xr r) (sr b) t
  | .ADsxt b r k => indexAccess a 6 k (xr r) (sr b) t
  | .ADuxt b r k => indexAccess a 2 k (xr r) (sr b) t
  | .ADadr b id ofs => (e.symbolAt id ofs).bind fun s =>
    let imm := (low12 s >>> a.scale).setWidth 12
    if imm.setWidth 64 <<< a.scale = low12 s then some (.memImm a imm (sr b) t) else none
  | .ADpostincr b k => writebackAccess a .post k (sr b) t
  | .ADpreincr b k => writebackAccess a .pre k (sr b) t

def pairAccess (load : Bool) (idx : Index) (k : BitVec 64) (t₁ t₂ n : Reg) : Option Inst :=
  let imm := (k.sshiftRight 3).setWidth 7
  if imm.signExtend 64 <<< 3 = k then some (.pair idx load imm t₂ n t₁) else none

def lowerPair (load : Bool) (t₁ t₂ : Reg) : Asm.Addressing → Option Inst
  | .ADimm b k => pairAccess load .off k t₁ t₂ (sr b)
  | .ADpostincr b k => pairAccess load .post k t₁ t₂ (sr b)
  | .ADpreincr b k => pairAccess load .pre k t₁ t₂ (sr b)
  | _ => none

/-! ## Instructions -/

/-- `SBFIZ`, `UBFIZ`: insert at `r`; `SBFX`, `UBFX`: extract from `r`. -/
def fieldMove (sf : Bool) (op : Field) (up : Bool) (r : Int32) (s : Int) (n d : Reg) : Option Inst :=
  let size := if sf then 64 else 32
  let k := s.toNat
  if 0 < s ∧ r.toNat + k ≤ size then
    let immr := if up then (size - r.toNat) % size else r.toNat
    let imms := if up then k - 1 else r.toNat + k - 1
    some (.bitfield sf op (bit sf) (BitVec.ofNat 6 immr) (BitVec.ofNat 6 imms) n d)
  else none

def moveImmediate (sz : Isize) (op : Wide) (imm : BitVec 16) (pos : Nat) (d : Reg) : Option Inst :=
  if pos % 16 = 0 ∧ pos < sz.width then
    some (.moveWide (wide sz) op (BitVec.ofNat 2 (pos / 16)) imm d)
  else none

def shifted (f : BitVec 2 → BitVec 6 → Inst) (sf : Bool) (s : ShiftOp) : Option Inst :=
  (shiftOperand sf s).map fun (type, k) => f type k

/-- ADD, SUB and comparisons cannot rotate. -/
def shiftedSum (f : BitVec 2 → BitVec 6 → Inst) (sf : Bool) (s : ShiftOp) : Option Inst :=
  match s with
  | .SOror _ => none
  | s => shifted f sf s

def extended (f : BitVec 3 → BitVec 3 → Inst) (x : ExtendOp) : Option Inst :=
  (extendOperand x).map fun (option, k) => f option k

def floatImmediate (dbl : Bool) (bits : BitVec 64) (d : Reg) : Option Inst :=
  let imm : BitVec 8 :=
    if dbl then bits.extractLsb' 63 1 ++ bits.extractLsb' 48 7
    else bits.extractLsb' 31 1 ++ bits.extractLsb' 19 7
  if expandImm dbl imm = bits then some (.floatImm dbl imm d) else none

/-- Load a constant from memory, through X16. -/
def floatLiteral (e : Env) (pc : Address) (dbl : Bool) (bits : BitVec 64) (d : Reg) : Option (List Inst) := do
  let a ← e.literal dbl bits
  let hi ← adrp pc a 16
  let k := if dbl then Access.ldrd else .ldrs
  let imm := (low12 a >>> k.scale).setWidth 12
  if imm.setWidth 64 <<< k.scale = low12 a then some [hi, .memImm k imm 16 d] else none

def one (i : Option Inst) : Option (List Inst) := i.map ([·])

def branchTo (e : Env) (pc : Address) (l : Label) (w : Nat) (f : BitVec w → Inst) : Option Inst :=
  (e.label l).bind fun a => (reach w pc a).map f

def callTo (e : Env) (pc : Address) (id : Ident) (link : Bool) : Option Inst :=
  (e.symbolAt id 0).bind fun a => (reach 26 pc a).map (.branch link)

/-- The branches of a jump table, the first one at `pc`. -/
def tableEntries (e : Env) : Address → List Label → Option (List Inst)
  | _, [] => some []
  | pc, l :: tbl => (branchTo e pc l 26 (.branch false)).bind fun i =>
    (tableEntries e (pc + 4) tbl).map (i :: ·)

/-- An argument of a volatile access that does not need X16, where expansion
    computes the address if the offset is large. -/
def accessible : BuiltinArg Preg → Bool
  | .BA (.IR r) | .BA_addptr (.BA (.IR r)) (.BA_long _) => r != .X16
  | .BA (.FR _) | .BA_addrstack _ => true
  | _ => false

/-- The machine instructions for `i` at address `pc`. -/
def lower (e : Env) (pc : Address) (i : Instruction) : Option (List Inst) :=
  match i with
  | .Pb l => one (branchTo e pc l 26 (.branch false))
  | .Pbc c l => one (branchTo e pc l 19 (.branchCond (condition c)))
  | .Pbl id _ => one (callTo e pc id true)
  | .Pbs id _ => one (callTo e pc id false)
  | .Pblr r _ => some [.jump .blr (xr r)]
  | .Pbr r _ => some [.jump .br (xr r)]
  | .Pret r => some [.jump .ret (xr r)]
  | .Pcbnz sz r l => one (branchTo e pc l 19 (.compareBranch (wide sz) true · (xr r)))
  | .Pcbz sz r l => one (branchTo e pc l 19 (.compareBranch (wide sz) false · (xr r)))
  | .Ptbnz sz r n l => one ((amount (wide sz) n).bind fun k =>
      branchTo e pc l 14 (.testBranch true k · (xr r)))
  | .Ptbz sz r n l => one ((amount (wide sz) n).bind fun k =>
      branchTo e pc l 14 (.testBranch false k · (xr r)))
  | .Pldrw rd a | .Pldrw_a rd a | .Pldrzw rd a => one (lowerAccess e .ldrw (xr rd) a)
  | .Pldrx rd a | .Pldrx_a rd a => one (lowerAccess e .ldrx (xr rd) a)
  | .Pldrb _ rd a => one (lowerAccess e .ldrb (xr rd) a)
  | .Pldrsb sz rd a => one (lowerAccess e (if wide sz then .ldrsbx else .ldrsbw) (xr rd) a)
  | .Pldrh _ rd a => one (lowerAccess e .ldrh (xr rd) a)
  | .Pldrsh sz rd a => one (lowerAccess e (if wide sz then .ldrshx else .ldrshw) (xr rd) a)
  | .Pldrsw rd a => one (lowerAccess e .ldrsw (xr rd) a)
  | .Pldp r₁ r₂ a => one (lowerPair true (xr r₁) (xr r₂) a)
  | .Pstrw r a | .Pstrw_a r a => one (lowerAccess e .strw (xr r) a)
  | .Pstrx r a | .Pstrx_a r a => one (lowerAccess e .strx (xr r) a)
  | .Pstrb r a => one (lowerAccess e .strb (xr r) a)
  | .Pstrh r a => one (lowerAccess e .strh (xr r) a)
  | .Pstp r₁ r₂ a => one (lowerPair false (xr r₁) (xr r₂) a)
  | .Paddimm sz rd r n => one (addImmediate (wide sz) false false (constant sz n) (sr r) (sr rd))
  | .Psubimm sz rd r n => one (addImmediate (wide sz) true false (constant sz n) (sr r) (sr rd))
  | .Pcmpimm sz r n => one (addImmediate (wide sz) true true (constant sz n) (xr r) 31)
  -- CMN with zero sets the carry flag to zero, unlike a comparison with zero.
  | .Pcmnimm sz r n =>
    if constant sz n = 0 then none
    else one (addImmediate (wide sz) false true (constant sz n) (xr r) 31)
  | .Pmov rd r =>
    match rd, r with
    | .RR1 rd, .RR1 r => some [.logicReg true .orr 0 false (xr r) 0 31 (xr rd)]
    | rd, r => some [.addImm true false false false 0 (sr r) (sr rd)]
  | .Pandimm sz rd r n => one (logicImmediate (wide sz) .and (constant sz n) (zr r) (xr rd))
  | .Peorimm sz rd r n => one (logicImmediate (wide sz) .eor (constant sz n) (zr r) (xr rd))
  | .Porrimm sz rd r n => one (logicImmediate (wide sz) .orr (constant sz n) (zr r) (xr rd))
  | .Ptstimm sz r n => one (logicImmediate (wide sz) .ands (constant sz n) (xr r) 31)
  | .Pmovz sz rd n pos => one (moveImmediate sz .movz n pos (xr rd))
  | .Pmovn sz rd n pos => one (moveImmediate sz .movn n pos (xr rd))
  | .Pmovk sz rd n pos => one (moveImmediate sz .movk n pos (xr rd))
  | .Padrp rd id ofs => one ((e.symbolAt id ofs).bind (adrp pc · (xr rd)))
  | .Paddadr rd r id ofs => one ((e.symbolAt id ofs).map (addLow · (xr r) (xr rd)))
  | .Psbfiz sz rd r k s => one (fieldMove (wide sz) .sbfm true k s (xr r) (xr rd))
  | .Psbfx sz rd r k s => one (fieldMove (wide sz) .sbfm false k s (xr r) (xr rd))
  | .Pubfiz sz rd r k s => one (fieldMove (wide sz) .ubfm true k s (xr r) (xr rd))
  | .Pubfx sz rd r k s => one (fieldMove (wide sz) .ubfm false k s (xr r) (xr rd))
  | .Padd sz rd r₁ r₂ s => one (shiftedSum (.addReg (wide sz) false false · (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Psub sz rd r₁ r₂ s => one (shiftedSum (.addReg (wide sz) true false · (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Pcmp sz r₁ r₂ s => one (shiftedSum (.addReg (wide sz) true true · (xr r₂) · (zr r₁) 31) (wide sz) s)
  | .Paddext rd r₁ r₂ x => one (extended (.addExt true false false (xr r₂) · · (sr r₁) (sr rd)) x)
  | .Psubext rd r₁ r₂ x => one (extended (.addExt true true false (xr r₂) · · (sr r₁) (sr rd)) x)
  | .Pcmpext r₁ r₂ x => one (extended (.addExt true true true (xr r₂) · · (xr r₁) 31) x)
  | .Pand sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .and · false (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Pbic sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .and · true (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Peon sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .eor · true (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Peor sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .eor · false (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Porr sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .orr · false (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Porn sz rd r₁ r₂ s => one (shifted (.logicReg (wide sz) .orr · true (xr r₂) · (zr r₁) (xr rd)) (wide sz) s)
  | .Ptst sz r₁ r₂ s => one (shifted (.logicReg (wide sz) .ands · false (xr r₂) · (zr r₁) 31) (wide sz) s)
  | .Pasrv sz rd r₁ r₂ => some [.alu2 (wide sz) .asrv (xr r₂) (xr r₁) (xr rd)]
  | .Plslv sz rd r₁ r₂ => some [.alu2 (wide sz) .lslv (xr r₂) (xr r₁) (xr rd)]
  | .Plsrv sz rd r₁ r₂ => some [.alu2 (wide sz) .lsrv (xr r₂) (xr r₁) (xr rd)]
  | .Prorv sz rd r₁ r₂ => some [.alu2 (wide sz) .rorv (xr r₂) (xr r₁) (xr rd)]
  | .Pcls sz rd r => some [.alu1 (wide sz) .cls (xr r) (xr rd)]
  | .Pclz sz rd r => some [.alu1 (wide sz) .clz (xr r) (xr rd)]
  | .Prev sz rd r => some [.alu1 (wide sz) .rev (xr r) (xr rd)]
  | .Prev16 sz rd r => some [.alu1 (wide sz) .rev16 (xr r) (xr rd)]
  | .Prbit sz rd r => some [.alu1 (wide sz) .rbit (xr r) (xr rd)]
  | .Pcsel rd r₁ r₂ c => some [.select true false (xr r₂) (condition c) (xr r₁) (xr rd)]
  | .Pcset rd c => some [.select true true 31 (condition c ^^^ 1) 31 (xr rd)]
  | .Pmadd sz rd r₁ r₂ r₃ => some [.mul (.madd (wide sz)) (xr r₂) (zr r₃) (xr r₁) (xr rd)]
  | .Pmsub sz rd r₁ r₂ r₃ => some [.mul (.msub (wide sz)) (xr r₂) (zr r₃) (xr r₁) (xr rd)]
  | .Psmulh rd r₁ r₂ => some [.mul .smulh (xr r₂) 31 (xr r₁) (xr rd)]
  | .Pumulh rd r₁ r₂ => some [.mul .umulh (xr r₂) 31 (xr r₁) (xr rd)]
  | .Psdiv sz rd r₁ r₂ => some [.alu2 (wide sz) .sdiv (xr r₂) (xr r₁) (xr rd)]
  | .Pudiv sz rd r₁ r₂ => some [.alu2 (wide sz) .udiv (xr r₂) (xr r₁) (xr rd)]
  | .Pldrs rd a => one (lowerAccess e .ldrs (dr rd) a)
  | .Pldrd rd a | .Pldrd_a rd a => one (lowerAccess e .ldrd (dr rd) a)
  | .Pstrs r a => one (lowerAccess e .strs (dr r) a)
  | .Pstrd r a | .Pstrd_a r a => one (lowerAccess e .strd (dr r) a)
  | .Pfmov rd r => some [.float1 (.mov true) (dr r) (dr rd)]
  | .Pfmovimmd rd f =>
    let bits := Float.to_bits f
    if Expand.fmovImmediate64 bits then one (floatImmediate true bits (dr rd))
    else floatLiteral e pc true bits (dr rd)
  | .Pfmovimms rd f =>
    let bits := Float32'.to_bits f
    if Expand.fmovImmediate32 bits then one (floatImmediate false (bits.setWidth 64) (dr rd))
    else floatLiteral e pc false (bits.setWidth 64) (dr rd)
  | .Pfmovi sz rd r => some [.floatOfBits (double sz) (zr r) (dr rd)]
  | .Pfcvtds rd r => some [.float1 .toDouble (dr r) (dr rd)]
  | .Pfcvtsd rd r => some [.float1 .toSingle (dr r) (dr rd)]
  | .Pfcvtzs isz fsz rd r => some [.intOfFloat (wide isz) (double fsz) false (dr r) (xr rd)]
  | .Pfcvtzu isz fsz rd r => some [.intOfFloat (wide isz) (double fsz) true (dr r) (xr rd)]
  | .Pscvtf fsz isz rd r => some [.floatOfInt (wide isz) (double fsz) false (xr r) (dr rd)]
  | .Pucvtf fsz isz rd r => some [.floatOfInt (wide isz) (double fsz) true (xr r) (dr rd)]
  | .Pfabs sz rd r => some [.float1 (.abs (double sz)) (dr r) (dr rd)]
  | .Pfneg sz rd r => some [.float1 (.neg (double sz)) (dr r) (dr rd)]
  | .Pfsqrt sz rd r => some [.float1 (.sqrt (double sz)) (dr r) (dr rd)]
  | .Pfadd sz rd r₁ r₂ => some [.float2 (double sz) .add (dr r₂) (dr r₁) (dr rd)]
  | .Pfdiv sz rd r₁ r₂ => some [.float2 (double sz) .div (dr r₂) (dr r₁) (dr rd)]
  | .Pfmul sz rd r₁ r₂ => some [.float2 (double sz) .mul (dr r₂) (dr r₁) (dr rd)]
  | .Pfnmul sz rd r₁ r₂ => some [.float2 (double sz) .nmul (dr r₂) (dr r₁) (dr rd)]
  | .Pfsub sz rd r₁ r₂ => some [.float2 (double sz) .sub (dr r₂) (dr r₁) (dr rd)]
  | .Pfmax sz rd r₁ r₂ => some [.float2 (double sz) .max (dr r₂) (dr r₁) (dr rd)]
  | .Pfmin sz rd r₁ r₂ => some [.float2 (double sz) .min (dr r₂) (dr r₁) (dr rd)]
  | .Pfmadd sz rd r₁ r₂ r₃ => some [.float3 (double sz) false false (dr r₂) (dr r₃) (dr r₁) (dr rd)]
  | .Pfmsub sz rd r₁ r₂ r₃ => some [.float3 (double sz) false true (dr r₂) (dr r₃) (dr r₁) (dr rd)]
  | .Pfnmadd sz rd r₁ r₂ r₃ => some [.float3 (double sz) true false (dr r₂) (dr r₃) (dr r₁) (dr rd)]
  | .Pfnmsub sz rd r₁ r₂ r₃ => some [.float3 (double sz) true true (dr r₂) (dr r₃) (dr r₁) (dr rd)]
  | .Pfcmp sz r₁ r₂ => some [.floatCmp (double sz) (dr r₂) (dr r₁)]
  | .Pfcmp0 sz r => some [.floatCmpZero (double sz) (dr r)]
  | .Pfsel rd r₁ r₂ c => some [.floatSelect true (dr r₂) (condition c) (dr r₁) (dr rd)]
  | .Pnop => some [.nop]
  | .Ploadsymbol rd id => (e.symbolAt id 0).bind fun a =>
    (adrp pc a (xr rd)).map fun hi => [hi, addLow a (xr rd) (xr rd)]
  | .Pcvtsw2x rd r => some [.bitfield true .sbfm 1 0 31 (xr r) (xr rd)]
  | .Pcvtuw2x rd r => some [.bitfield true .ubfm 1 0 31 (xr r) (xr rd)]
  | .Pbtbl r tbl => (tableEntries e (pc + 12) tbl).map fun entries =>
    .adr false 12 16 :: .addExt true false false (xr r) 2 2 16 16 :: .jump .br 16 :: entries
  | .Plabel _ | .Pcfi_adjust _ | .Pcfi_rel_offset _ | .Pcvtx2w _ => some []
  -- Notes for a debugger and the mark in front of the code of a builtin have no
  -- code themselves.
  | .Pbuiltin (.EF_debug ..) _ .BR_none | .Pbuiltin (.EF_memcpy ..) _ .BR_none => some []
  | .Pbuiltin (.EF_builtin name sg) _ .BR_none | .Pbuiltin (.EF_builtin name sg) _ (.BR (.IR _))
  | .Pbuiltin (.EF_builtin name sg) _ (.BR (.FR _)) =>
    if (ExtraBuiltin.lookup name sg).isSome then some [] else none
  | .Pbuiltin (.EF_vload _) args (.BR (.IR _)) | .Pbuiltin (.EF_vload _) args (.BR (.FR _))
  | .Pbuiltin (.EF_vstore _) args .BR_none => if args.all accessible then some [] else none
  -- CMN with a register, annotations, inline assembly and what expansion removes.
  | .Pcmn .. | .Pcmnext .. | .Pbuiltin .. | .Pallocframe .. | .Pfreeframe .. => none

/-- The instructions of a code sequence at `pc`, each of the size that
    expansion counted. -/
def lowerCode (e : Env) : Address → Code → Option (List Inst)
  | _, [] => some []
  | pc, i :: c =>
    match lower e pc i with
    | some l =>
      if 4 * l.length = Expand.byteSize i then
        (lowerCode e (pc + BitVec.ofNat 64 (Expand.byteSize i)) c).map (l ++ ·)
      else none
    | none => none

end LCC.AArch64.Machine
