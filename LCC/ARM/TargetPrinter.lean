/- GNU unified assembly for ARM/Thumb2, following arm/TargetPrinter.ml.
   A constant that `Constants` has not placed gets its own local, branched-over
   pool, which bounds the displacement independently of the function. -/
import LCC.ARM.Asmexpand
import LCC.ARM.FixupExecution
import LCC.Backend.PrintAsmaux

namespace LCC.ARM.TargetPrinter
open Asm Asmexpand

abbrev Names := Ident → String

/-- C identifiers, with dollars as in CompCert except for the mapping symbols
    of the ELF format, which tell code from data. -/
def symbol (names : Names) (id : Ident) : Res String :=
  let name := names id
  match name.toList with
  | c :: cs =>
    if (c.isAlpha || c == '_' || c == '$') && cs.all (fun a => a.isAlphanum || a == '_' || a == '$')
        && !["$a","$d","$t"].contains name
    then .ok name else .error (msg "unsupported ARM assembly symbol")
  | [] => .error (msg "empty ARM assembly symbol")

/-- In an operand a dollar would start an immediate. -/
def symbolParen (names : Names) (id : Ident) : Res String := do
  let name ← symbol names id
  return if name.startsWith "$" then "(" ++ name ++ ")" else name

def symbolOffset (names : Names) (id : Ident) (ofs : Ptrofs) : Res String := do
  if ofs = 0 then symbolParen names id
  else return "(" ++ (← symbol names id) ++ " + " ++ toString (I32.signed ofs) ++ ")"

def label (fn : Ident) (l : Pos) := ".L" ++ toString fn.toNat ++ "_" ++ toString l.toNat

def ireg : Ireg → String
  | .IR13 => "sp" | .IR14 => "lr" | r => "r" ++ toString (irNumber r)

def dreg (r : Freg) := "d" ++ toString (frNumber r)
def sreg (r : Freg) := "s" ++ toString (2 * frNumber r)
def single (r : Sreg) := "s" ++ toString (srNumber r)
def imm (v : Int32) := "#" ++ toString v.toNat

def cc : Testcond → String
  | .TCeq => "eq" | .TCne => "ne" | .TChs => "hs" | .TClo => "lo"
  | .TCmi => "mi" | .TCpl => "pl" | .TChi => "hi" | .TCls => "ls"
  | .TCge => "ge" | .TClt => "lt" | .TCgt => "gt" | .TCle => "le"

def inverse : Testcond → Testcond
  | .TCeq => .TCne | .TCne => .TCeq | .TChs => .TClo | .TClo => .TChs
  | .TCmi => .TCpl | .TCpl => .TCmi | .TChi => .TCls | .TCls => .TChi
  | .TCge => .TClt | .TClt => .TCge | .TCgt => .TCle | .TCle => .TCgt

def shifted (r : Ireg) (op : String) (n : Int32) : String :=
  if n = 0 then ireg r else ireg r ++ ", " ++ op ++ " " ++ imm n

def shift : ShiftOp → String
  | .SOimm n => imm n
  | .SOreg r => ireg r
  | .SOlsl r n => shifted r "lsl" n
  | .SOlsr r n => shifted r "lsr" n
  | .SOasr r n => shifted r "asr" n
  | .SOror r n => shifted r "ror" n

def memoryOffset : ShiftOp → String
  | .SOimm n => "#" ++ toString (I32.signed n)
  | s => shift s

def line (op : String) (args : List String) :=
  "\t" ++ op ++ (if args.isEmpty then "" else "\t" ++ String.intercalate ", " args) ++ "\n"

def architecture : Target.ArmModel → String
  | .armv6 => "armv6" | .armv6t2 => "armv6t2"
  | .armv7a => "armv7-a" | .armv7r => "armv7-r" | .armv7m => "armv7-m"

def prologue (cfg : Config) : String :=
  let fpu := match cfg.model with
    | .armv6 | .armv6t2 => "vfpv2"
    | _ => "vfpv3-d16"
  line ".syntax" ["unified"] ++ line ".arch" [architecture cfg.model] ++
    line ".fpu" [fpu] ++ line ".eabi_attribute" ["28", if cfg.abi = .hardfloat then "1" else "0"] ++
    line (if cfg.thumb then ".thumb" else ".arm") []

/-! ## Annotations and inline assembly -/

def annotArg (names : Names) : BuiltinArg Preg → String
  | .BA (.IR r) => ireg r
  | .BA (.FR r) => dreg r
  | .BA _ => "?"
  | .BA_int n => PrintAsmaux.coqint n
  | .BA_long n => PrintAsmaux.coqint64 n
  | .BA_float n => PrintAsmaux.float_g18 n
  | .BA_single n => PrintAsmaux.single_g18 n
  | .BA_loadstack chunk ofs => s!"mem(sp + {I32.signed ofs}, {size_chunk chunk})"
  | .BA_addrstack ofs => s!"(sp + {I32.signed ofs})"
  | .BA_loadglobal chunk id ofs => s!"mem(\"{names id}\" + {I32.signed ofs}, {size_chunk chunk})"
  | .BA_addrglobal id ofs => s!"(\"{names id}\" + {I32.signed ofs})"
  | .BA_splitlong hi lo => s!"({annotArg names hi} * 0x100000000 + {annotArg names lo})"
  | .BA_addptr a b => s!"({annotArg names a} + {annotArg names b})"

def annotText (names : Names) (text : String) (args : List (BuiltinArg Preg)) : String :=
  String.join ((PrintAsmaux.split_annot_params text).map fun
    | .inl s => s
    | .inr "%%" => "%"
    | .inr s => match args[(s.drop 1).toNat?.getD 0 - 1]? with
      | some a => annotArg names a
      | none => s!"<bad parameter {s}>")

/-- An operand of inline assembly. Q and R select a half of a long. -/
def asmOperand (modifier : String) (ty : Typ) : BuiltinArg Preg → Res String
  | .BA r => reg ty r
  | .BA_splitlong (.BA hi) (.BA lo) =>
    if modifier = "R" then reg .Tint hi
    else if modifier = "Q" then reg .Tint lo
    else return (← reg .Tint hi) ++ ":" ++ (← reg .Tint lo)
  | _ => .error (msg "unsupported operand of inline assembly")
where
  reg (ty : Typ) : Preg → Res String
    | .IR r => .ok (ireg r)
    | .FR r => .ok (if ty = .Tsingle then sreg r else dreg r)
    | _ => .error (msg "unsupported operand of inline assembly")

def inlineAsm (text : String) (sg : Signature) (args : List (BuiltinArg Preg))
    (res : BuiltinRes Preg) : Res String := do
  let result ← match sg.sig_res, res with
    | .Xvoid, _ => .ok []
    | t, .BR r => .ok [(proj_xtype t,BuiltinArg.BA r)]
    | t, .BR_splitlong (.BR hi) (.BR lo) => .ok [(proj_xtype t,.BA_splitlong (.BA hi) (.BA lo))]
    | _, _ => .error (msg "unsupported result of inline assembly")
  let operands := result ++ (proj_sig_args sg).zip args
  let parts ← Res.mmap (fun
    | .inl s => .ok s
    | .inr "%%" => .ok "%"
    | .inr s => do
      let body := (s.drop 1).toString
      let modifier := if body.startsWith "Q" || body.startsWith "R" then (body.take 1).toString else ""
      match operands[(body.drop modifier.length).toNat?.getD 0]? with
      | some (ty,a) => asmOperand modifier ty a
      | none => .error (msg s!"inline assembly without operand {s}")) (PrintAsmaux.split_asm_params text)
  return "@ begin inline assembly\n\t" ++ String.join parts ++ "\n@ end inline assembly\n"

def words64 (big : Bool) (x : Int64) : String :=
  let hi := toString (I64.hiword x).toNat
  let lo := toString (I64.loword x).toNat
  line ".word" (if big then [hi,lo] else [lo,hi])

def constant (cfg : Config) (names : Names) (fn : Ident) : CodeConstant → Res String
  | .Float32 l x => .ok (label fn l ++ ":\n" ++ line ".word" [toString x.to_bits.toNat])
  | .Float64 l x => .ok (label fn l ++ ":\n" ++ words64 cfg.big_endian x.to_bits)
  | .Symbol l id ofs => do
    return label fn l ++ ":\n" ++ line ".word" [← symbolOffset names id ofs]

def literal (opcode dst data : String) :=
  line opcode [dst,"1f"] ++ line "b" ["2f"] ++ line ".balign" ["4"] ++ "1:\n" ++ data ++ "2:\n"

/-- The value of a `vmov` immediate: `n/16 * 2^e` with `16 ≤ n < 32` and
    `-3 ≤ e ≤ 4` has at most seven decimals. -/
def immediate (exponentBits mantissaBits bits : Nat) : String :=
  let sign := if bits / 2 ^ (exponentBits + mantissaBits) % 2 = 1 then "-" else ""
  let bias := 2 ^ (exponentBits - 1) - 1
  let n := 16 + bits / 2 ^ (mantissaBits - 4) % 16
  let v := n * 2 ^ (bits / 2 ^ mantissaBits % 2 ^ exponentBits + 3 - bias) * 10 ^ 7 / 128
  let digits := toString (v % 10 ^ 7)
  "#" ++ sign ++ toString (v / 10 ^ 7) ++ "." ++ String.ofList (List.replicate (7 - digits.length) '0') ++ digits

def mem (op dst : String) (base : Ireg) (offset : ShiftOp) :=
  line op [dst,"[" ++ ireg base ++ ", " ++ memoryOffset offset ++ "]"]

def post (op : String) (dst base : Ireg) (offset : ShiftOp) :=
  line op [ireg dst,"[" ++ ireg base ++ "]",memoryOffset offset]

def op3 (op : String) (d a : Ireg) (s : ShiftOp) := line op [ireg d,ireg a,shift s]
def op4 (op : String) (d a b c : Ireg) := line op [ireg d,ireg a,ireg b,ireg c]
def fcmp (op a b : String) := line op [a,b] ++ line "vmrs" ["APSR_nzcv","FPSCR"]
def fromInt (op dst : String) (d : Freg) (a : Ireg) :=
  line "vmov" [sreg d,ireg a] ++ line op [dst,sreg d]
def toInt (op : String) (d : Ireg) (src : String) :=
  line op [sreg .FR6,src] ++ line "vmov" [ireg d,sreg .FR6]

def conditional (cfg : Config) (cond : Testcond) (dst a b : String) (fp : Bool) :=
  let op (c : Testcond) := if fp then "vmov" ++ cc c ++ ".f64" else "mov" ++ cc c
  (if cfg.thumb then line "ite" [cc cond] else "") ++
    line (op cond) [dst,a] ++ line (op (inverse cond)) [dst,b]

def table (cfg : Config) (fn : Ident) (idx : Ireg) (ls : List Pos) :=
  let start := if cfg.thumb then line "lsl" ["lr",ireg idx,"#2"] ++ line "add" ["pc","lr"]
    else line "add" ["pc","pc",ireg idx,"lsl #2"]
  start ++ line "nop" [] ++ String.join (ls.map (fun l =>
    line (if cfg.thumb then "b.w" else "b") [label fn l]))

def divide (cfg : Config) (signed : Bool) (d a b : Ireg) : Res String :=
  if cfg.hardware_idiv then .ok (line (if signed then "sdiv" else "udiv") [ireg d,ireg a,ireg b])
  else if d = .IR0 ∧ a = .IR0 ∧ b = .IR1 then
    .ok (line "bl" [if signed then "__aeabi_idiv" else "__aeabi_uidiv"])
  else .error (msg "invalid ARM software division registers")

/-- The instructions that Thumb code uses in the form that sets the flags,
    which is shorter. The semantics leaves the flags undefined after them
    (`setsFlags_undefined` in PrintAsmProof). -/
def setsFlags : Instruction → Bool
  | .Padd _ a _ | .Psub _ a _ => a ≠ .IR13
  | .Pmov _ (.SOreg _) => false
  | .Pand .. | .Pasr .. | .Pbic .. | .Peor .. | .Plsl .. | .Plsr .. | .Pmov .. | .Pmvn .. | .Porr .. | .Prsb .. => true
  | _ => false

set_option maxHeartbeats 1200000 in
def instruction (cfg : Config) (names : Names) (fn : Ident) (i : Instruction) : Res String :=
  let suffix := if cfg.thumb && setsFlags i then "s" else ""
  match i with
  | .Padd d a s => .ok (op3 ("add" ++ suffix) d a s)
  | .Padds d a s => .ok (op3 "adds" d a s)
  | .Padc d a s => .ok (op3 "adc" d a s)
  | .Pand d a s => .ok (op3 ("and" ++ suffix) d a s)
  | .Pasr d a b => .ok (op3 ("asr" ++ suffix) d a (.SOreg b))
  | .Pb l => .ok (line "b" [label fn l])
  | .Pbc c l => .ok (line ("b" ++ cc c) [label fn l])
  | .Pbne l => .ok (line "bne" [label fn l])
  | .Pbsymb id _ => do return line "b" [← symbolParen names id]
  | .Pbreg r _ => .ok (line "bx" [ireg r])
  | .Pblsymb id _ => do return line "bl" [← symbolParen names id]
  | .Pblreg r _ => .ok (line "blx" [ireg r])
  | .Pbic d a s => .ok (op3 ("bic" ++ suffix) d a s)
  | .Pclz d a => .ok (line "clz" [ireg d,ireg a])
  | .Pcmp a s => .ok (line "cmp" [ireg a,shift s])
  | .Pcmn a s => .ok (line "cmn" [ireg a,shift s])
  | .Peor d a s => .ok (op3 ("eor" ++ suffix) d a s)
  | .Pldr d a s | .Pldr_a d a s => .ok (mem "ldr" (ireg d) a s)
  | .Pldrb d a s => .ok (mem "ldrb" (ireg d) a s)
  | .Pldrh d a s => .ok (mem "ldrh" (ireg d) a s)
  | .Pldrsb d a s => .ok (mem "ldrsb" (ireg d) a s)
  | .Pldrsh d a s => .ok (mem "ldrsh" (ireg d) a s)
  | .Plsl d a b => .ok (op3 ("lsl" ++ suffix) d a (.SOreg b))
  | .Plsr d a b => .ok (op3 ("lsr" ++ suffix) d a (.SOreg b))
  | .Pmla d a b c => .ok (op4 "mla" d a b c)
  | .Pmov d s => .ok (line ("mov" ++ suffix) [ireg d,shift s])
  | .Pmovw d n => .ok (line "movw" [ireg d,imm n])
  | .Pmovt d n => .ok (line "movt" [ireg d,imm n])
  | .Pmul d a b => .ok (op3 "mul" d a (.SOreg b))
  | .Pmvn d s => .ok (line ("mvn" ++ suffix) [ireg d,shift s])
  | .Porr d a s => .ok (op3 ("orr" ++ suffix) d a s)
  | .Ppush regs => .ok (line "push" ["{" ++ String.intercalate ", " (regs.map ireg) ++ "}"])
  | .Prev d a => .ok (line "rev" [ireg d,ireg a])
  | .Prev16 d a => .ok (line "rev16" [ireg d,ireg a])
  | .Prsb d a s => .ok (op3 ("rsb" ++ suffix) d a s)
  | .Prsbs d a s => .ok (op3 "rsbs" d a s)
  | .Prsc d a s => .ok (op3 "rsc" d a s)
  | .Psbc d a s => .ok (op3 "sbc" d a s)
  | .Psbfx d a l n => .ok (line "sbfx" [ireg d,ireg a,imm l,imm n])
  | .Pstr d a s | .Pstr_a d a s => .ok (mem "str" (ireg d) a s)
  | .Pstrb d a s => .ok (mem "strb" (ireg d) a s)
  | .Pstrh d a s => .ok (mem "strh" (ireg d) a s)
  | .Psdiv d a b => divide cfg true d a b
  | .Psmull d a b c => .ok (op4 "smull" d a b c)
  | .Psub d a s => .ok (op3 ("sub" ++ suffix) d a s)
  | .Psubs d a s => .ok (op3 "subs" d a s)
  | .Pudiv d a b => divide cfg false d a b
  | .Pumull d a b c => .ok (op4 "umull" d a b c)
  | .Pnop => .ok (line "nop" [])
  | .Pdmb => .ok (line "dmb" ["sy"])
  | .Pdsb => .ok (line "dsb" ["sy"])
  | .Pisb => .ok (line "isb" ["sy"])
  | .Pldr_p d a s => .ok (post "ldr" d a s)
  | .Pldrb_p d a s => .ok (post "ldrb" d a s)
  | .Pldrh_p d a s => .ok (post "ldrh" d a s)
  | .Pstr_p d a s => .ok (post "str" d a s)
  | .Pstrb_p d a s => .ok (post "strb" d a s)
  | .Pstrh_p d a s => .ok (post "strh" d a s)
  | .Pfcpyd d a => .ok (line "vmov.f64" [dreg d,dreg a])
  | .Pfabsd d a => .ok (line "vabs.f64" [dreg d,dreg a])
  | .Pfnegd d a => .ok (line "vneg.f64" [dreg d,dreg a])
  | .Pfsqrt d a => .ok (line "vsqrt.f64" [dreg d,dreg a])
  | .Pfaddd d a b => .ok (line "vadd.f64" [dreg d,dreg a,dreg b])
  | .Pfdivd d a b => .ok (line "vdiv.f64" [dreg d,dreg a,dreg b])
  | .Pfmuld d a b => .ok (line "vmul.f64" [dreg d,dreg a,dreg b])
  | .Pfsubd d a b => .ok (line "vsub.f64" [dreg d,dreg a,dreg b])
  | .Pfcmpd a b => .ok (fcmp "vcmp.f64" (dreg a) (dreg b))
  | .Pfcmpzd a => .ok (fcmp "vcmp.f64" (dreg a) "#0")
  | .Pfsitod d a => .ok (fromInt "vcvt.f64.s32" (dreg d) d a)
  | .Pfuitod d a => .ok (fromInt "vcvt.f64.u32" (dreg d) d a)
  | .Pftosizd d a => .ok (toInt "vcvt.s32.f64" d (dreg a))
  | .Pftouizd d a => .ok (toInt "vcvt.u32.f64" d (dreg a))
  | .Pfabss d a => .ok (line "vabs.f32" [sreg d,sreg a])
  | .Pfnegs d a => .ok (line "vneg.f32" [sreg d,sreg a])
  | .Pfadds d a b => .ok (line "vadd.f32" [sreg d,sreg a,sreg b])
  | .Pfdivs d a b => .ok (line "vdiv.f32" [sreg d,sreg a,sreg b])
  | .Pfmuls d a b => .ok (line "vmul.f32" [sreg d,sreg a,sreg b])
  | .Pfsubs d a b => .ok (line "vsub.f32" [sreg d,sreg a,sreg b])
  | .Pfcmps a b => .ok (fcmp "vcmp.f32" (sreg a) (sreg b))
  | .Pfcmpzs a => .ok (fcmp "vcmp.f32" (sreg a) "#0")
  | .Pfsitos d a => .ok (fromInt "vcvt.f32.s32" (sreg d) d a)
  | .Pfuitos d a => .ok (fromInt "vcvt.f32.u32" (sreg d) d a)
  | .Pftosizs d a => .ok (toInt "vcvt.s32.f32" d (sreg a))
  | .Pftouizs d a => .ok (toInt "vcvt.u32.f32" d (sreg a))
  | .Pfcvtsd d a => .ok (line "vcvt.f32.f64" [sreg d,dreg a])
  | .Pfcvtds d a => .ok (line "vcvt.f64.f32" [dreg d,sreg a])
  | .Pfldd d a n | .Pfldd_a d a n => .ok (mem "vldr" (dreg d) a (.SOimm n))
  | .Pflds d a n => .ok (mem "vldr" (sreg d) a (.SOimm n))
  | .Pfstd d a n | .Pfstd_a d a n => .ok (mem "vstr" (dreg d) a (.SOimm n))
  | .Pfsts d a n => .ok (mem "vstr" (sreg d) a (.SOimm n))
  | .Pfcpy_fs d a => .ok (line "vmov.f32" [sreg d,single a])
  | .Pfcpy_sf d a => .ok (line "vmov.f32" [single d,sreg a])
  | .Pfcpy_fii d a b => .ok (line "vmov" [dreg d,ireg a,ireg b])
  | .Pfcpy_fi d a => .ok (line "vmov" [sreg d,ireg a])
  | .Pfcpy_iif d a b => .ok (line "vmov" [ireg d,ireg a,dreg b])
  | .Pfcpy_if d a => .ok (line "vmov" [ireg d,sreg a])
  | .Pmovite c d a b => .ok (conditional cfg c (ireg d) (shift a) (shift b) false)
  | .Pfmovite c d a b => .ok (conditional cfg c (dreg d) (dreg a) (dreg b) true)
  | .Pbtbl r ls => .ok (table cfg fn r ls)
  | .Plabel l => .ok (label fn l ++ ":\n")
  | .Pcfi_adjust n => .ok (line ".cfi_adjust_cfa_offset" [toString n.toNat])
  | .Pcfi_rel_offset n => .ok (line ".cfi_rel_offset" ["lr",toString n.toNat])
  | .Ploadsymbol d id ofs => do
    return literal "ldr" (ireg d) (line ".word" [← symbolOffset names id ofs])
  | .Pflid d x => .ok (literal "vldr" (dreg d) (words64 cfg.big_endian x.to_bits))
  | .Pflis d x => .ok (literal "vldr" (sreg d) (line ".word" [toString x.to_bits.toNat]))
  | .Pflid_imm d x => .ok (line "vmov.f64" [dreg d,immediate 11 52 x.to_bits.toNat])
  | .Pflis_imm d x => .ok (line "vmov.f32" [sreg d,immediate 8 23 x.to_bits.toNat])
  | .Ploadsymbol_imm d id ofs => do
    let expr ← symbolOffset names id ofs
    return line "movw" [ireg d,"#:lower16:" ++ expr] ++ line "movt" [ireg d,"#:upper16:" ++ expr]
  | .Pflid_lbl d l _ => .ok (line "vldr" [dreg d,label fn l])
  | .Pflis_lbl d l _ => .ok (line "vldr" [sreg d,label fn l])
  | .Ploadsymbol_lbl d l _ _ => .ok (line "ldr" [ireg d,label fn l])
  | .Pconstants consts => do
    return line ".balign" ["4"] ++ String.join (← Res.mmap (constant cfg names fn) consts)
  | .Pbuiltin (.EF_annot kind text _) args _ =>
    if kind = .xH then .ok s!"@ annotation: {PrintAsmaux.quote_string (annotText names text args)}\n"
    else .error (msg "AIS annotations are not supported for ARM")
  | .Pbuiltin (.EF_inline_asm text sg _) args res => inlineAsm text sg args res
  | .Pbuiltin (.EF_debug ..) _ _ => .ok ""
  | .Pbuiltin .. => .error (msg "unexpanded ARM builtin")
  | .Pallocframe .. | .Pfreeframe .. => .error (msg "unexpanded ARM frame operation")
  | .Pcopy .. | .Pcopy_p .. => .error (msg "ARM copy that was not rendered")

end LCC.ARM.TargetPrinter
