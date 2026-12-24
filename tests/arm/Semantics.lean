/- Random instructions with their effect in the semantics of expanded assembly,
   for tests/arm-semantics.py, which executes the printed text in an emulator.

     lake env lean --run tests/arm/Semantics.lean TARGET SEED COUNT

   Each line has the text of an instruction and the state before and after it:
   r0 to r12, sp and lr, s0 to s31, the flags N, Z, C and V, and 64 bytes of
   memory, all in hexadecimal. Question marks are undefined. An instruction
   without a meaning in the state gives no line.

   Besides instructions there are the things whose text the theorems trust:
   `Inline.render` for block copies, reversed subtraction in Thumb code and
   volatile accesses, and CompCert's library for 64-bit integers. -/
import LCC.ARM.Events
import LCC.ARM.Inline
import LCC.ARM.TargetPrinter
import LCC.ARM.Expanded

namespace LCC.ARM.SemanticsTest
open Asm Asmexpand Preg

abbrev R := StateM Nat

def next (n : Nat) : R Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 2^30) % n,s)

def pick [Inhabited α] (xs : List α) : R α := do return xs[← next xs.length]!

def word : R Int32 := do
  if (← next 2) = 0 then
    pick [0,1,2,31,32,33,0xff,0x100,0x8000,0xffff,0x10000,0x7fffffff,0x80000000,0x80000001,0xfffffffe,0xffffffff]
  else return BitVec.ofNat 32 (← next (2^32))

def bits64 : R Int64 := do
  match ← next 4 with
  | 0 => return I64.ofwords (← word) (← word)
  | 1 => -- integers, on both sides of the range of a word
    return (Float.of_int (← word)).to_bits
  | 2 => pick [0,0x8000000000000000,0x3ff0000000000000,0xbff0000000000000,0x7ff0000000000000,0xfff0000000000000,
      0x7ff8000000000001,0xfff8000000000abc,0x7ff0000000000001,0xfff4000000000000,1,0x000fffffffffffff,
      0x7fefffffffffffff,0x41dfffffffc00000,0x41dfffffffe00000,0x41e0000000000000,0xc1e0000000000000,
      0xc1e0000000200000,0x41efffffffe00000,0x41f0000000000000,0xbfe0000000000000,0x3fefffffffffffff,
      0x47efffffe0000000,0x47efffffefffffff,0x47effffff0000000,0x3690000000000000,0x3690000000000001,0x380fffffffffffff]
  | _ => return I64.ofwords (BitVec.ofNat 32 (0x3f000000 + (← next 0x02000000))) (← word)

def bits32 : R Int32 := do
  match ← next 4 with
  | 0 => word
  | 1 => return (Float32'.of_int (← word)).to_bits
  | 2 => pick [0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc00001,0xffc00abc,0x7f800001,0xffa00000,
      1,0x007fffff,0x00800000,0x7f7fffff,0x4effffff,0x4f000000,0xcf000000,0xcf000001,0x4f7fffff,0x4f800000]
  | _ => return BitVec.ofNat 32 (0x3e000000 + (← next 0x04000000))

def double : R Val := return .Vfloat (Float.of_bits (← bits64))
def single : R Val := return .Vsingle (Float32'.of_bits (← bits32))
def pointer (a : Nat) : R Val := return .Vptr .xH (BitVec.ofNat 32 (a * (← next (64/a))))

def iregs : List Ireg := [.IR0,.IR1,.IR2,.IR3,.IR4,.IR5,.IR6,.IR7,.IR8,.IR9,.IR10,.IR11,.IR12,.IR13,.IR14]
def fregs : List Freg := [.FR0,.FR1,.FR2,.FR3,.FR4,.FR5,.FR6,.FR7,.FR8,.FR9,.FR10,.FR11,.FR12,.FR13,.FR14,.FR15]
def sregs : List Sreg := [.SR0,.SR1,.SR2,.SR3,.SR4,.SR5,.SR6,.SR7,.SR8,.SR9,.SR10,.SR11,.SR12,.SR13,.SR14,.SR15]
def conditions : List Testcond := [.TCeq,.TCne,.TChs,.TClo,.TCmi,.TCpl,.TChi,.TCls,.TCge,.TClt,.TCgt,.TCle]

instance : Inhabited Ireg := ⟨.IR0⟩
instance : Inhabited Freg := ⟨.FR0⟩
instance : Inhabited Sreg := ⟨.SR0⟩
instance : Inhabited Testcond := ⟨.TCeq⟩
instance : Inhabited Instruction := ⟨.Pnop⟩

def ir : R Ireg := pick (iregs.filter (· ≠ .IR13))
def fr : R Freg := pick fregs

def immediate (cfg : Config) : R Int32 := do
  let n ← word
  let m := (BitVec.ofNat 32 (← next 256)).rotateRight (2 * (← next 16))
  return if Asmgen.is_immed_arith cfg n then n else if Asmgen.is_immed_arith cfg m then m else 0

def amount : R Int32 := return BitVec.ofNat 32 (← next 32)

def operand (cfg : Config) : R ShiftOp := do
  match ← next 6 with
  | 0 | 1 => return .SOimm (← immediate cfg)
  | 2 => return .SOreg (← ir)
  | _ => do
    let r ← ir
    let n ← amount
    match ← next 4 with
    | 0 => return .SOlsl r n
    | 1 => return .SOlsr r n
    | 2 => return .SOasr r n
    | _ => return .SOror r n

/-- An instruction, and registers that need special values for it. -/
abbrev Test := Instruction × List (Preg × Val)

def shifts : R Test := do
  let (r,a,b) := (← ir,← ir,← ir)
  let i ← pick [Instruction.Pasr r a b,.Plsl r a b,.Plsr r a b]
  let small ← amount
  return (i,if (← next 3) = 0 then [] else [(IR b,.Vint small)])

def integer (cfg : Config) : R Test := do
  let (r,a,b,c) := (← ir,← ir,← ir,← ir)
  let s ← operand cfg
  let n := BitVec.ofNat 32 (← next 65536)
  let lsb ← next 32
  let size := 1 + (← next (32 - lsb))
  let ops : List Instruction :=
    [.Padd r a s,.Pand r a s,.Pbic r a s,.Peor r a s,.Porr r a s,.Prsb r a s,.Psub r a s,.Padds r a s,.Psubs r a s,
     .Prsbs r a s,.Padc r a s,.Psbc r a s,.Prsc r a s,.Pcmp a s,.Pcmp a s,.Pcmn a s,.Pmov r s,.Pmvn r s,.Pmovw r n,
     .Pmovt r n,.Pmul r a b,.Pmla r a b c,.Psbfx r a (BitVec.ofNat 32 lsb) (BitVec.ofNat 32 size),.Pclz r a,
     .Prev r a,.Prev16 r a,.Pmovite (← pick conditions) r s (← operand cfg)] ++
    (if r = c then [] else [.Psmull r c a b,.Pumull r c a b]) ++
    (if cfg.hardware_idiv then [.Psdiv r a b,.Pudiv r a b] else [])
  let p ← pointer 1
  return (← pick ops,if (← next 4) = 0 then [(IR a,p)] else [])

def memory (_ : Config) : R Test := do
  let (r,b,x) := (← ir,← ir,← ir)
  let f ← fr
  let base ← pointer 4
  let near := BitVec.ofInt 32 ((← next 17 : Nat) * 2 - 16)
  let word := BitVec.ofInt 32 ((← next 17 : Nat) * 4 - 32)
  let (s,index) ← match ← next 3 with
    | 0 => pure (ShiftOp.SOimm near,[])
    | 1 => pure (.SOreg x,[(IR x,Val.Vint near)])
    | _ => pure (.SOlsl x 2,[(IR x,.Vint (near.sdiv 4))])
  let i ← pick
    [Instruction.Pldr r b s,.Pldr_a r b s,.Pldrb r b s,.Pldrh r b s,.Pldrsb r b s,.Pldrsh r b s,.Pstr r b s,.Pstr_a r b s,
     .Pstrb r b s,.Pstrh r b s,.Pfldd f b word,.Pfldd_a f b word,.Pflds f b word,.Pfstd f b word,.Pfstd_a f b word,.Pfsts f b word,
     .Pldr_p r b (.SOimm near),.Pldrb_p r b (.SOimm near),.Pldrh_p r b (.SOimm near),.Pstr_p r b (.SOimm near),
     .Pstrb_p r b (.SOimm near),.Pstrh_p r b (.SOimm near),.Ppush [.IR0,.IR3,.IR4],.Ppush [.IR0,.IR1,.IR2,.IR3]]
  let data ← match i with
    | .Pfstd .. => double
    | .Pfsts .. => single
    | _ => if (← next 2) = 0 then double else single
  return (i,index ++ [(IR b,base),(FR f,data)])

def doubles (_ : Config) : R Test := do
  let (d,a,b,r) := (← fr,← fr,← fr,← ir)
  let x := Float.of_bits (← bits64)
  let i ← pick [Instruction.Pfabsd d a,.Pfnegd d a,.Pfaddd d a b,.Pfdivd d a b,.Pfmuld d a b,.Pfsubd d a b,.Pfcmpd a b,
    .Pfcmpd a b,.Pfcmpzd a,.Pftosizd r a,.Pftosizd r a,.Pftouizd r a,.Pfcvtsd d a,.Pfcvtsd d a,.Pfsqrt d a,.Pflid d x]
  return (i,[(FR a,← double),(FR b,← double)])

def singles (_ : Config) : R Test := do
  let (d,a,b,r) := (← fr,← fr,← fr,← ir)
  let x := Float32'.of_bits (← bits32)
  let i ← pick [Instruction.Pfabss d a,.Pfnegs d a,.Pfadds d a b,.Pfdivs d a b,.Pfmuls d a b,.Pfsubs d a b,.Pfcmps a b,
    .Pfcmps a b,.Pfcmpzs a,.Pftosizs r a,.Pftosizs r a,.Pftouizs r a,.Pfcvtds d a,.Pfcvtds d a,.Pflis d x]
  return (i,[(FR a,← single),(FR b,← single)])

def moves (_ : Config) : R Test := do
  let (d,a,b,r,q) := (← fr,← fr,← fr,← ir,← ir)
  let s ← pick sregs
  let i ← pick ([Instruction.Pfcpyd d a,.Pfmovite (← pick conditions) d a b,.Pfsitod d r,.Pfuitod d r,.Pfsitos d r,.Pfuitos d r,
    .Pfcpy_fs d s,.Pfcpy_sf s a,.Pfcpy_fi d r,.Pfcpy_if r a] ++
    if r = q then [] else [.Pfcpy_fii d r q,.Pfcpy_iif r q a])
  return (i,[])

def copies (_ : Config) : R Test := do
  let regs := iregs.filter (· ∉ [.IR12,.IR13,.IR14])
  let (a,b) := (← pick regs,← pick regs)
  let w ← pick [1,2,4,8]
  let d := min w 4
  let (x,y) := (BitVec.ofNat 32 (d * (← next 8)),BitVec.ofNat 32 (d * (← next 8)))
  let count ← word
  let (p,q) := (← pointer d,← pointer d)
  if (← next 2) = 0 then return (.Pcopy w a x b y,[(IR a,p),(IR b,q)])
  else return (.Pcopy_p d a b,[(IR a,p),(IR b,q),(IR .IR14,.Vint count)])

def instruction (cfg : Config) : R Test := do
  match ← next 11 with
  | 0 => shifts
  | 1 | 2 | 3 | 4 => integer cfg
  | 5 | 6 => memory cfg
  | 7 => doubles cfg
  | 8 => singles cfg
  | 9 => copies cfg
  | _ => moves cfg

/-- Something to execute: its text, how the state must be prepared for it,
    and its effect. -/
structure Case where
  text : Code
  prepare : Expanded.Regs → Expanded.Regs
  effect : Expanded.State → Option Expanded.State

def setAll (special : List (Preg × Val)) (r : Expanded.Regs) : Expanded.Regs :=
  ⟨special.foldl (fun rs (r,v) => set rs r v) r.rs,r.odd⟩

def single_step (cfg : Config) : R Case := do
  let (i,special) ← instruction cfg
  return ⟨Inline.render cfg i,setAll special,Expanded.exec cfg (fun _ => none) ⟨signature_main,[i]⟩ i⟩

/-- `Expanded.Step.builtin` for a volatile access. In a block that is not
    volatile it is an ordinary access (`Events.vload`). -/
def volatile (cfg : Config) : R Case := do
  let c ← pick [MemoryChunk.Mint8signed,.Mint8unsigned,.Mint16signed,.Mint16unsigned,.Mint32,.Mint64,.Mfloat32,.Mfloat64]
  let (r,q,b,f) := (← ir,← ir,← ir,← fr)
  let ofs := BitVec.ofInt 32 ((← next 9 : Nat) * 8 - 32)
  let (v,w) := (← double,← single)
  let base ← pointer 8
  let address := Inline.access b ofs
  let special := [(IR b,base),(FR f,if c = .Mfloat32 then w else v)]
  let load := (← next 2) = 0
  let value : BuiltinRes Preg := match c with
    | .Mint64 => .BR_splitlong (.BR (IR r)) (.BR (IR q))
    | .Mfloat32 | .Mfloat64 => .BR (FR f)
    | _ => .BR (IR r)
  let source : BuiltinArg Preg := match c with
    | .Mint64 => .BA_splitlong (.BA (IR r)) (.BA (IR q))
    | .Mfloat32 | .Mfloat64 => .BA (FR f)
    | _ => .BA (IR r)
  let ef : ExternalFunction := if load then .EF_vload c else .EF_vstore c
  let i : Instruction := .Pbuiltin ef (if load then [address] else [address,source]) (if load then value else .BR_none)
  return ⟨Inline.render cfg i,setAll special,fun s => do
    if c = .Mint64 ∧ (r = q ∨ r = .IR12 ∨ q = .IR12 ∨ b = .IR12) then none
    let rs := s.regs.rs
    let a := Val.add (rs (IR b)) (.Vint ofs)
    let (v,m) ← if load then (Memory.loadv cfg c s.m a).map (·,s.m)
      else (eval_builtin_arg cfg (fun _ => none) rs (rs (IR .IR13)) s.m source).bind fun v =>
        (Memory.storev cfg c s.m a v).map (Val.Vundef,·)
    return ⟨.of (nextinstr_nf (set_res (if load then value else .BR_none) v
      (undef_regs (IR .IR14 :: (destroyed_by_builtin ef).map preg_of) rs))),m⟩⟩

def helpers : List (String × standard_builtin) := standard_builtin_table.filter (·.1.startsWith "__compcert_i64_")

def argument (t : Typ) : R Val := do
  match t with
  | .Tlong =>
    let (small,large) := (← word,← bits64)
    return .Vlong (if (← next 3) = 0 then I64.repr (I32.signed small) else large)
  | .Tfloat => double
  | .Tsingle => single
  | _ => return .Vint (← amount)

/-- `Expanded.Step.external` for a function of the runtime library, between
    a call and its return. It may use the stack, which ends below the memory. -/
def helper (cfg : Config) : R (String × Case) := do
  let some (name,b) := helpers[← next helpers.length]? | return ("",⟨[],id,fun _ => none⟩)
  let sg := standard_builtin_sig b
  let args ← (proj_sig_args sg).mapM argument
  let place (rs : Regset) : Rpair Loc × Val → Regset
    | (.One (.R r),v) => set rs (preg_of r) v
    | (.Twolong (.R h) (.R l),v) => set (set rs (preg_of h) (Val.hiword v)) (preg_of l) (Val.loword v)
    | _ => rs
  return (name,⟨[],fun r => Expanded.moves (fixup_arguments cfg .outgoing sg)
      ⟨((loc_arguments cfg sg).zip args).foldl place (set r.rs (IR .IR13) (.Vptr .xH 0)),r.odd⟩,fun s => do
    let r := Expanded.moves (fixup_arguments cfg .incoming sg) s.regs
    let v ← Builtins.function cfg b (← extcall_arguments cfg r.rs s.m sg)
    return ⟨Expanded.moves (fixup_result cfg .outgoing sg)
      (.of (set_pair (loc_external_result cfg sg) v (undef_caller_save_regs r.rs))),s.m⟩⟩)

def initial (cfg : Config) : R (Option Expanded.State) := do
  let mut rs : Regset := fun _ => .Vundef
  for r in iregs do
    rs := set rs (IR r) (← if r = .IR13 then pointer 8 else Val.Vint <$> word)
  let mut odd : Freg → Val := fun _ => .Vundef
  for f in fregs do
    let v ← if (← next 2) = 0 then double else single
    let o ← single
    rs := set rs (FR f) v
    let old := odd
    odd := fun g => if g = f then o else old g
  for b in [Crbit.CN,.CZ,.CC,.CV] do
    rs := set rs (CR b) (.Vint (BitVec.ofNat 32 (← next 2)))
  let mut m := (Mem.alloc Mem.empty 0 64).1
  for i in List.range 16 do
    match Memory.store cfg .Mint32 m .xH (4 * i) (.Vint (← word)) with
    | some m' => m := m'
    | none => return none
  return some ⟨⟨rs,odd⟩,m⟩

/-! ## Printing -/

def base : Nat := 0x20000000

def hex (digits n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

def wordBits : Val → Option Nat
  | .Vint n => some n.toNat
  | .Vptr .xH o => some ((base + o.toNat) % 2^32)
  | .Vsingle s => some s.to_bits.toNat
  | _ => none

def printWord (v : Val) : String := ((wordBits v).map (hex 8)).getD "????????"

/-- The byte of a value that a fragment stands for. -/
def fragment (cfg : Config) (v : LCC.Val) (q : Quantity) (n : Nat) : Option Nat := do
  let bits ← match q, v with
    | .Q32, .Vint n => some n.toNat
    | .Q32, .Vsingle s => some s.to_bits.toNat
    | .Q64, .Vfloat d => some d.to_bits.toNat
    | _, _ => none
  let last := (match q with | .Q32 => 4 | .Q64 => 8) - 1
  return bits / 2^(8 * if cfg.big_endian then n else last - n) % 256

def printByte (cfg : Config) : Memval → String
  | .Byte b => hex 2 b.toNat
  | .Fragment v q n => ((fragment cfg v q n).map (hex 2)).getD "??"
  | .Undef => "??"

def printState (cfg : Config) (s : Expanded.State) : String :=
  let r := s.regs
  " ".intercalate (iregs.map (fun i => printWord (r.rs (IR i))) ++
    fregs.flatMap (fun f => [printWord (r.get (f,false)),printWord (r.get (f,true))])) ++ " " ++
  String.join ([Crbit.CN,.CZ,.CC,.CV].map fun b => match r.rs (CR b) with
    | .Vint n => toString n.toNat
    | _ => "?") ++ " " ++
  match Mem.loadbytes s.m .xH 0 64 with
  | some bs => String.join (bs.map (printByte cfg))
  | none => "?"

def one (cfg : Config) (k : Nat) : R (Option String) := do
  let (call,c) ← match ← next 10 with
    | 0 => pure ("",← volatile cfg)
    | 1 => helper cfg
    | _ => pure ("",← single_step cfg)
  let some s ← initial cfg | return none
  let r := c.prepare s.regs
  let s := { s with regs := ⟨set r.rs PC (.Vptr (.xO .xH) 0),r.odd⟩ }
  let text := if call = "" then Res.mmap (TargetPrinter.instruction cfg (fun _ => "x") (Pos.ofNat (k+1))) c.text
    else .ok ["\tbl\t" ++ call ++ "\n"]
  match c.effect s, text with
  | some s', .ok text =>
    return some ((String.join text).replace "\t" " " |>.replace "\n" ";" |> (· ++ "|" ++ printState cfg s ++ "|" ++ printState cfg s'))
  | _, _ => return none

def configs : List (String × Config) :=
  [("armv6-eabi",⟨.armv6,false,.eabi,false,by decide⟩),("armebv6-eabi",⟨.armv6,true,.eabi,false,by decide⟩),
   ("armv7a-eabihf",⟨.armv7a,false,.hardfloat,false,by decide⟩),("armebv7a-eabihf",⟨.armv7a,true,.hardfloat,false,by decide⟩),
   ("armv7a-eabihf-thumb",⟨.armv7a,false,.hardfloat,true,by decide⟩),("armv7r-eabi",⟨.armv7r,false,.eabi,false,by decide⟩),
   ("armv7m-eabihf",⟨.armv7m,false,.hardfloat,true,by decide⟩),
   ("armv7a-eabi",⟨.armv7a,false,.eabi,false,by decide⟩),("armv7r-eabihf",⟨.armv7r,false,.hardfloat,false,by decide⟩)]

def main (args : List String) : IO UInt32 := do
  let [target,seed,count] := args | IO.eprintln "usage: TARGET SEED COUNT"; return 2
  let some cfg := configs.lookup target | IO.eprintln s!"unknown target {target}"; return 2
  let mut state := seed.toNat!
  for k in List.range count.toNat! do
    let (line,s) := (one cfg k).run state
    state := s
    if let some line := line then IO.println line
  return 0

end LCC.ARM.SemanticsTest

def main := LCC.ARM.SemanticsTest.main
