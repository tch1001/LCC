/- From expanded assembly to instruction words.

   Each assembly instruction becomes a fixed number of words, which does not
   depend on its place. Constants follow the instruction that loads them,
   behind a jump over them, so that the code of a function needs no pools.
   Choices such as the encoding of an immediate or the distance of a branch
   are checked against the instruction that they are for. -/
import LCC.ARM.Machine.Exec
import LCC.ARM.Expanded

namespace LCC.ARM.A32
open Asm

/-! ## Registers and conditions -/

def num : Ireg → Reg
  | .IR0 => 0 | .IR1 => 1 | .IR2 => 2 | .IR3 => 3 | .IR4 => 4 | .IR5 => 5 | .IR6 => 6 | .IR7 => 7
  | .IR8 => 8 | .IR9 => 9 | .IR10 => 10 | .IR11 => 11 | .IR12 => 12 | .IR13 => 13 | .IR14 => 14

def fnum : Freg → Reg
  | .FR0 => 0 | .FR1 => 1 | .FR2 => 2 | .FR3 => 3 | .FR4 => 4 | .FR5 => 5 | .FR6 => 6 | .FR7 => 7
  | .FR8 => 8 | .FR9 => 9 | .FR10 => 10 | .FR11 => 11 | .FR12 => 12 | .FR13 => 13 | .FR14 => 14 | .FR15 => 15

/-- The number of an S register, from its D register and half. -/
def snum (s : Freg × Bool) : BitVec 5 := fnum s.1 ++ bit s.2

def condition : Testcond → BitVec 4
  | .TCeq => 0 | .TCne => 1 | .TChs => 2 | .TClo => 3 | .TCmi => 4 | .TCpl => 5 | .TChi => 8 | .TCls => 9
  | .TCge => 10 | .TClt => 11 | .TCgt => 12 | .TCle => 13

/-- The opposite condition. -/
def opposite : Testcond → BitVec 4
  | .TCeq => 1 | .TCne => 0 | .TChs => 3 | .TClo => 2 | .TCmi => 5 | .TCpl => 4 | .TChi => 9 | .TCls => 8
  | .TCge => 11 | .TClt => 10 | .TCgt => 13 | .TCle => 12

/-! ## Operands -/

/-- A rotated byte. -/
def immediate (n : Int32) : Option Operand :=
  ((List.range 16).find? fun k => (((n.rotateLeft (2*k)).setWidth 8).setWidth 32).rotateRight (2 * (BitVec.ofNat 4 k).toNat) == n).map
    fun k => .imm (BitVec.ofNat 4 k) ((n.rotateLeft (2*k)).setWidth 8)

/-- A shift by a constant below 32. A shift by 0 has only one encoding. -/
def shift (r : Ireg) (type : BitVec 2) (n : Int32) : Option (Reg × BitVec 2 × BitVec 5) :=
  if n = 0 then some (num r,0,0) else if n.toNat < 32 then some (num r,type,n.setWidth 5) else none

def operandOf : ShiftOp → Option Operand
  | .SOimm n => immediate n
  | .SOreg r => some (.shift (num r) 0 0)
  | .SOlsl r n => (shift r 0 n).map fun (r,t,k) => .shift r t k
  | .SOlsr r n => (shift r 1 n).map fun (r,t,k) => .shift r t k
  | .SOasr r n => (shift r 2 n).map fun (r,t,k) => .shift r t k
  | .SOror r n => (shift r 3 n).map fun (r,t,k) => .shift r t k

/-- The offset of an access and whether it is added. -/
def offsetOf : ShiftOp → Option (Bool × Offset)
  | .SOimm n =>
    if n.toNat < 4096 then some (true,.imm (n.setWidth 12))
    else if (-n).toNat < 4096 then some (false,.imm ((-n).setWidth 12)) else none
  | .SOreg r => some (true,.shift (num r) 0 0)
  | .SOlsl r n => (shift r 0 n).map fun (r,t,k) => (true,.shift r t k)
  | .SOlsr r n => (shift r 1 n).map fun (r,t,k) => (true,.shift r t k)
  | .SOasr r n => (shift r 2 n).map fun (r,t,k) => (true,.shift r t k)
  | .SOror r n => (shift r 3 n).map fun (r,t,k) => (true,.shift r t k)

def offset8Of : ShiftOp → Option (Bool × Offset8)
  | .SOimm n =>
    if n.toNat < 256 then some (true,.imm (n.setWidth 8))
    else if (-n).toNat < 256 then some (false,.imm ((-n).setWidth 8)) else none
  | .SOreg r => some (true,.reg (num r))
  | _ => none

/-- Offsets of floating-point accesses count words. -/
def offsetFloat (n : Int32) : Option (Bool × BitVec 8) :=
  if (((n >>> 2).setWidth 8).setWidth 32) <<< 2 = n then some (true,(n >>> 2).setWidth 8)
  else if (((-n >>> 2).setWidth 8).setWidth 32) <<< 2 = -n then some (false,(-n >>> 2).setWidth 8) else none

/-- The distance of a branch. -/
def distance (source target : Address) : Option (BitVec 24) :=
  let i := ((target - (source + 8)).sshiftRight 2).setWidth 24
  if source + 8 + i.signExtend 32 <<< 2 = target then some i else none

/-! ## Instructions -/

/-- A word of the code: an instruction with its condition, or a constant. -/
inductive Item where
  | inst (cond : BitVec 4) (i : Inst)
  | data (w : Word)
  deriving DecidableEq, Repr

def Item.word : Item → Word
  | .inst c i => i.encode c
  | .data w => w

/-- An instruction that is always executed. -/
def always (i : Inst) : Item := .inst 14 i

/-- The number of words. -/
def words : Instruction → Nat
  | .Plabel _ | .Pcfi_adjust _ | .Pcfi_rel_offset _ | .Pnop => 0
  | .Pmovite .. | .Pfmovite .. | .Pcopy .. => 2
  | .Pfcmpd .. | .Pfcmpzd .. | .Pfcmps .. | .Pfcmpzs .. => 2
  | .Pfsitod .. | .Pfuitod .. | .Pfsitos .. | .Pfuitos .. => 2
  | .Pftosizd .. | .Pftouizd .. | .Pftosizs .. | .Pftouizs .. => 2
  | .Ploadsymbol .. | .Pflis .. | .Pcopy_p .. => 3
  | .Pflid .. => 4
  | .Pbtbl _ tbl => 2 + tbl.length
  | .Psdiv .. | .Pudiv .. => 7
  | .Pbuiltin (.EF_vload .Mint64) .. | .Pbuiltin (.EF_vstore .Mint64) .. => 2
  | _ => 1

/-- What an instruction has to know of its surroundings. -/
structure Env where
  label : Pos → Option Address
  symbol : Ident → Option Address

section
variable (e : Env) (pc : Address)

def aluOp (op : Alu) (s : Bool) (r a : Ireg) (so : ShiftOp) : Option (List Item) := do
  return [always (.alu op s (num a) (num r) (← operandOf so))]

def moveOp (c : BitVec 4) (r : Ireg) (so : ShiftOp) : Option Item := do
  return .inst c (.alu .mov false 0 (num r) (← operandOf so))

def access (load byte : Bool) (idx : Index) (r b : Ireg) (s : ShiftOp) : Option (List Item) := do
  let (up,o) ← offsetOf s
  return [always (.mem load byte up idx (num b) (num r) o)]

def accessHalf (op : Half) (idx : Index) (r b : Ireg) (s : ShiftOp) : Option (List Item) := do
  let (up,o) ← offset8Of s
  return [always (.half op up idx (num b) (num r) o)]

def accessFloat (load double : Bool) (r : Freg) (b : Ireg) (n : Int32) : Option (List Item) := do
  let (up,o) ← offsetFloat n
  return [always (.fmem load double up o (num b) (fnum r))]

/-- A branch at `pc` to `target`. -/
def jumpTo (cond : BitVec 4) (link : Bool) (source : Address) (target : Option Address) : Option Item := do
  return .inst cond (.branch link (← distance source (← target)))

/-- Division by way of D6 and D7, which hold every 32-bit number. The quotient
    in double precision has the right integer part (`to_int_quotient`). -/
def divideOp (signed : Bool) (r a b : Ireg) : List Item :=
  let from' : Fp1 := if signed then .ofInt else .ofIntu
  [always (.core false (snum (.FR6,false)) (num a)),always (.fp1 from' true 6 6),
    always (.core false (snum (.FR7,false)) (num b)),always (.fp1 from' true 7 7),
    always (.fp2 .div true 6 6 7),always (.fp1 (if signed then .toInt else .toIntu) true 6 6),
    always (.core true (snum (.FR6,false)) (num r))]

def tableTo (source : Address) : List Pos → Option (List Item)
  | [] => some []
  | l :: tbl => do return (← jumpTo 14 false source (e.label l)) :: (← tableTo (source + 4) tbl)

/-- The base register and the offset of a volatile access, as `Inline.inline`
    leaves it. -/
def accessOf : BuiltinArg Preg → Option (Ireg × Int32)
  | .BA (.IR b) => some (b, 0)
  | .BA_addptr (.BA (.IR b)) (.BA_int o) => some (b, o)
  | _ => none

/-- The two words of a 64-bit integer. The base register is loaded last if it
    is one of the results. -/
def longLoad (b : Ireg) (o : Int32) (hi lo : Ireg) : Option (List Item) :=
  if lo = hi then none
  else if b = lo then do
    return (← access true false .off hi b (.SOimm (o + 4))) ++ (← access true false .off lo b (.SOimm o))
  else do
    return (← access true false .off lo b (.SOimm o)) ++ (← access true false .off hi b (.SOimm (o + 4)))

/-- A volatile load is the load of its text (`Asmexpand.vload`). -/
def volatileLoad (b : Ireg) (o : Int32) : MemoryChunk → BuiltinRes Preg → Option (List Item)
  | .Mint64, .BR_splitlong (.BR (.IR hi)) (.BR (.IR lo)) => longLoad b o hi lo
  | .Mint8unsigned, .BR (.IR r) => access true true .off r b (.SOimm o)
  | .Mint8signed, .BR (.IR r) => accessHalf .ldrsb .off r b (.SOimm o)
  | .Mint16unsigned, .BR (.IR r) => accessHalf .ldrh .off r b (.SOimm o)
  | .Mint16signed, .BR (.IR r) => accessHalf .ldrsh .off r b (.SOimm o)
  | .Mint32, .BR (.IR r) => access true false .off r b (.SOimm o)
  | .Mfloat32, .BR (.FR f) => accessFloat true false f b o
  | .Mfloat64, .BR (.FR f) => accessFloat true true f b o
  | _, _ => none

/-- A volatile store is the store of its text (`Asmexpand.vstore`). -/
def volatileStore (b : Ireg) (o : Int32) : MemoryChunk → BuiltinArg Preg → Option (List Item)
  | .Mint64, .BA_splitlong (.BA (.IR hi)) (.BA (.IR lo)) => do
    return (← access false false .off lo b (.SOimm o)) ++ (← access false false .off hi b (.SOimm (o + 4)))
  | .Mint8unsigned, .BA (.IR r) | .Mint8signed, .BA (.IR r) => access false true .off r b (.SOimm o)
  | .Mint16unsigned, .BA (.IR r) | .Mint16signed, .BA (.IR r) => accessHalf .strh .off r b (.SOimm o)
  | .Mint32, .BA (.IR r) => access false false .off r b (.SOimm o)
  | .Mfloat32, .BA (.FR f) => accessFloat false false f b o
  | .Mfloat64, .BA (.FR f) => accessFloat false true f b o
  | _, _ => none

/-- The words of a builtin that is left in the code: volatile accesses of
    integers and floating-point numbers. That they are accesses to
    ordinary memory is a condition on the program (`Loaded.calm`). -/
def builtinWords : ExternalFunction → List (BuiltinArg Preg) → BuiltinRes Preg → Option (List Item)
  | .EF_vload c, [a], res => (accessOf a).bind fun x => volatileLoad x.1 x.2 c res
  | .EF_vstore c, [a, src], .BR_none => (accessOf a).bind fun x => volatileStore x.1 x.2 c src
  | _, _, _ => none

/-- The words of an instruction at address `pc`. Instructions without a
    semantics have none, and of the builtins only those of `builtinWords`
    have some. -/
def lower : Instruction → Option (List Item)
  | .Plabel _ | .Pcfi_adjust _ | .Pcfi_rel_offset _ | .Pnop => some []
  | .Padd r a s => aluOp .add false r a s
  | .Pand r a s => aluOp .and false r a s
  | .Pbic r a s => aluOp .bic false r a s
  | .Peor r a s => aluOp .eor false r a s
  | .Porr r a s => aluOp .orr false r a s
  | .Prsb r a s => aluOp .rsb false r a s
  | .Psub r a s => aluOp .sub false r a s
  | .Padc r a s => aluOp .adc false r a s
  | .Psbc r a s => aluOp .sbc false r a s
  | .Prsc r a s => aluOp .rsc false r a s
  | .Padds r a s => aluOp .add true r a s
  | .Psubs r a s => aluOp .sub true r a s
  | .Prsbs r a s => aluOp .rsb true r a s
  | .Pmov r s => do return [← moveOp 14 r s]
  | .Pmvn r s => aluOp .mvn false r .IR0 s
  | .Plsl r a b => some [always (.alu .mov false 0 (num r) (.shiftReg (num a) 0 (num b)))]
  | .Plsr r a b => some [always (.alu .mov false 0 (num r) (.shiftReg (num a) 1 (num b)))]
  | .Pasr r a b => some [always (.alu .mov false 0 (num r) (.shiftReg (num a) 2 (num b)))]
  | .Pcmp a s => do return [always (.cmp false (num a) (← operandOf s))]
  | .Pcmn a s => do return [always (.cmp true (num a) (← operandOf s))]
  | .Pmovw r n => if n.toNat < 65536 then some [always (.wide false (n.setWidth 16) (num r))] else none
  | .Pmovt r n => if n.toNat < 65536 then some [always (.wide true (n.setWidth 16) (num r))] else none
  | .Pmul r a b => some [always (.mul .mul (num r) 0 (num b) (num a))]
  | .Pmla r a b c => some [always (.mul .mla (num r) (num c) (num b) (num a))]
  | .Pumull lo hi a b => if lo = hi then none else some [always (.mul .umull (num hi) (num lo) (num b) (num a))]
  | .Psmull lo hi a b => if lo = hi then none else some [always (.mul .smull (num hi) (num lo) (num b) (num a))]
  | .Pclz r a => some [always (.unary .clz (num r) (num a))]
  | .Prev r a => some [always (.unary .rev (num r) (num a))]
  | .Prev16 r a => some [always (.unary .rev16 (num r) (num a))]
  | .Psbfx r a lsb sz =>
    if 0 < sz.toNat ∧ lsb.toNat + sz.toNat ≤ 32 then
      some [always (.sbfx (num r) (num a) (lsb.setWidth 5) ((sz - 1).setWidth 5))] else none
  | .Psdiv r a b => some (divideOp true r a b)
  | .Pudiv r a b => some (divideOp false r a b)
  | .Pmovite c r t f => do return [← moveOp (condition c) r t,← moveOp (opposite c) r f]
  -- Branches
  | .Pb l => do return [← jumpTo 14 false pc (e.label l)]
  | .Pbc c l => do return [← jumpTo (condition c) false pc (e.label l)]
  | .Pbne l => do return [← jumpTo 1 false pc (e.label l)]
  | .Pbsymb id _ => do return [← jumpTo 14 false pc (e.symbol id)]
  | .Pblsymb id _ => do return [← jumpTo 14 true pc (e.symbol id)]
  | .Pbreg r _ => some [always (.jump false (num r))]
  | .Pblreg r _ => some [always (.jump true (num r))]
  | .Pbtbl r tbl => do
    return always (.alu .add false 15 14 (.shift (num r) 0 2)) :: always (.jump false 14) :: (← tableTo e (pc + 8) tbl)
  | .Ploadsymbol r id ofs => do
    let a ← e.symbol id
    return [always (.mem true false true .off 15 (num r) (.imm 0)),always (.branch false 0),.data (a + ofs)]
  -- Accesses
  | .Pldr r b s | .Pldr_a r b s => access true false .off r b s
  | .Pldrb r b s => access true true .off r b s
  | .Pldrh r b s => accessHalf .ldrh .off r b s
  | .Pldrsb r b s => accessHalf .ldrsb .off r b s
  | .Pldrsh r b s => accessHalf .ldrsh .off r b s
  | .Pstr r b s | .Pstr_a r b s => access false false .off r b s
  | .Pstrb r b s => access false true .off r b s
  | .Pstrh r b s => accessHalf .strh .off r b s
  | .Pldr_p r b s => access true false .post r b s
  | .Pldrb_p r b s => access true true .post r b s
  | .Pldrh_p r b s => accessHalf .ldrh .post r b s
  | .Pstr_p r b s => access false false .post r b s
  | .Pstrb_p r b s => access false true .post r b s
  | .Pstrh_p r b s => accessHalf .strh .post r b s
  | .Ppush [r] => if r = .IR13 then none else some [always (.mem false false false .pre 13 (num r) (.imm 4))]
  | .Pfldd r b n | .Pfldd_a r b n => accessFloat true true r b n
  | .Pflds r b n => accessFloat true false r b n
  | .Pfstd r b n | .Pfstd_a r b n => accessFloat false true r b n
  | .Pfsts r b n => accessFloat false false r b n
  | .Pcopy w s a d b => match w with
    | 8 => do return (← accessFloat true true .FR7 s a) ++ (← accessFloat false true .FR7 d b)
    | 4 => do return (← access true false .off .IR14 s (.SOimm a)) ++ (← access false false .off .IR14 d (.SOimm b))
    | 2 => do return (← accessHalf .ldrh .off .IR14 s (.SOimm a)) ++ (← accessHalf .strh .off .IR14 d (.SOimm b))
    | 1 => do return (← access true true .off .IR14 s (.SOimm a)) ++ (← access false true .off .IR14 d (.SOimm b))
    | _ => none
  | .Pcopy_p w s d => do
    let count := always (.alu .sub true 14 14 (.imm 0 1))
    match w with
    | 4 => return (← access true false .post .IR12 s (.SOimm 4)) ++ count :: (← access false false .post .IR12 d (.SOimm 4))
    | 2 => return (← accessHalf .ldrh .post .IR12 s (.SOimm 2)) ++ count :: (← accessHalf .strh .post .IR12 d (.SOimm 2))
    | 1 => return (← access true true .post .IR12 s (.SOimm 1)) ++ count :: (← access false true .post .IR12 d (.SOimm 1))
    | _ => none
  -- Floating point
  | .Pfcpyd r a => some [always (.fmovd (fnum r) (fnum a))]
  | .Pfcpy_fs r a => some [always (.fmovs (snum (r,false)) (snum (Expanded.bank a)))]
  | .Pfcpy_sf r a => some [always (.fmovs (snum (Expanded.bank r)) (snum (a,false)))]
  | .Pfcpy_fi r a => some [always (.core false (snum (r,false)) (num a))]
  | .Pfcpy_if r a => some [always (.core true (snum (a,false)) (num r))]
  | .Pfcpy_fii r lo hi => some [always (.core2 false (num lo) (num hi) (fnum r))]
  | .Pfcpy_iif lo hi a => if lo = hi then none else some [always (.core2 true (num lo) (num hi) (fnum a))]
  | .Pfmovite c r t f =>
    some [.inst (condition c) (.fmovd (fnum r) (fnum t)),.inst (opposite c) (.fmovd (fnum r) (fnum f))]
  | .Pflid r f =>
    some [always (.fmem true true true 0 15 (fnum r)),always (.branch false 1),.data (low (Float.to_bits f)),
      .data (high (Float.to_bits f))]
  | .Pflis r f => some [always (.fmem true false true 0 15 (fnum r)),always (.branch false 0),.data (Float32'.to_bits f)]
  | .Pfabsd r a => some [always (.fp1 .abs true (fnum r) (fnum a))]
  | .Pfabss r a => some [always (.fp1 .abs false (fnum r) (fnum a))]
  | .Pfnegd r a => some [always (.fp1 .neg true (fnum r) (fnum a))]
  | .Pfnegs r a => some [always (.fp1 .neg false (fnum r) (fnum a))]
  | .Pfsqrt r a => some [always (.fp1 .sqrt true (fnum r) (fnum a))]
  | .Pfcvtsd r a => some [always (.fp1 .cvt true (fnum r) (fnum a))]
  | .Pfcvtds r a => some [always (.fp1 .cvt false (fnum r) (fnum a))]
  | .Pfaddd r a b => some [always (.fp2 .add true (fnum a) (fnum r) (fnum b))]
  | .Pfsubd r a b => some [always (.fp2 .sub true (fnum a) (fnum r) (fnum b))]
  | .Pfmuld r a b => some [always (.fp2 .mul true (fnum a) (fnum r) (fnum b))]
  | .Pfdivd r a b => some [always (.fp2 .div true (fnum a) (fnum r) (fnum b))]
  | .Pfadds r a b => some [always (.fp2 .add false (fnum a) (fnum r) (fnum b))]
  | .Pfsubs r a b => some [always (.fp2 .sub false (fnum a) (fnum r) (fnum b))]
  | .Pfmuls r a b => some [always (.fp2 .mul false (fnum a) (fnum r) (fnum b))]
  | .Pfdivs r a b => some [always (.fp2 .div false (fnum a) (fnum r) (fnum b))]
  | .Pfcmpd a b => some [always (.fp1 .cmp true (fnum a) (fnum b)),always .fflags]
  | .Pfcmps a b => some [always (.fp1 .cmp false (fnum a) (fnum b)),always .fflags]
  | .Pfcmpzd a => some [always (.fcmpz true (fnum a)),always .fflags]
  | .Pfcmpzs a => some [always (.fcmpz false (fnum a)),always .fflags]
  | .Pfsitod r a => some [always (.core false (snum (r,false)) (num a)),always (.fp1 .ofInt true (fnum r) (fnum r))]
  | .Pfuitod r a => some [always (.core false (snum (r,false)) (num a)),always (.fp1 .ofIntu true (fnum r) (fnum r))]
  | .Pfsitos r a => some [always (.core false (snum (r,false)) (num a)),always (.fp1 .ofInt false (fnum r) (fnum r))]
  | .Pfuitos r a => some [always (.core false (snum (r,false)) (num a)),always (.fp1 .ofIntu false (fnum r) (fnum r))]
  | .Pftosizd r a => some [always (.fp1 .toInt true 6 (fnum a)),always (.core true (snum (.FR6,false)) (num r))]
  | .Pftouizd r a => some [always (.fp1 .toIntu true 6 (fnum a)),always (.core true (snum (.FR6,false)) (num r))]
  | .Pftosizs r a => some [always (.fp1 .toInt false 6 (fnum a)),always (.core true (snum (.FR6,false)) (num r))]
  | .Pftouizs r a => some [always (.fp1 .toIntu false 6 (fnum a)),always (.core true (snum (.FR6,false)) (num r))]
  | .Pbuiltin ef args res => builtinWords ef args res
  | _ => none

end

/-! ## Functions -/

/-- The number of words of some code. -/
def codeWords : Code → Nat
  | [] => 0
  | i :: c => words i + codeWords c

/-- The words before the instruction that follows a label. -/
def labelWords (l : Pos) : Code → Option Nat
  | [] => none
  | .Plabel l' :: c => if l = l' then some 0 else labelWords l c
  | i :: c => (labelWords l c).map (words i + ·)

def wordAt (base : Address) (n : Nat) : Address := base + BitVec.ofNat 32 (4 * n)

def lowerCode (e : Env) : Address → Code → Option (List Item)
  | _, [] => some []
  | pc, i :: c => do
    let a ← lower e pc i
    if a.length ≠ words i then none
    return a ++ (← lowerCode e (wordAt pc (words i)) c)

/-- The words of a function at address `base`. -/
def lowerFunction (symbol : Ident → Option Address) (base : Address) (f : Function) : Option (List Item) :=
  lowerCode ⟨fun l => (labelWords l f.fn_code).map (wordAt base),symbol⟩ base f.fn_code

end LCC.ARM.A32
