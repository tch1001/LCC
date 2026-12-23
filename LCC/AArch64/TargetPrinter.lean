/-
  Printing of expanded AArch64 assembly, after aarch64/TargetPrinter.ml. The
  target system follows the ABI: AAPCS64 selects ELF and Apple selects macOS.

  Unlike upstream, an instruction that should have been expanded is an error
  rather than an assertion failure. AIS annotations are not ported.
-/
import LCC.AArch64.Expand
import LCC.Backend.PrintAsmaux

namespace LCC.AArch64.TargetPrinter
open Asm
open PrintAsmaux (Config coqint coqint64 hex32 hex64 float_g18 single_g18 quote_string
  split_annot_params split_asm_params elf_mergeable_literal_section
  elf_mergeable_string_section)

/-- Everything the printer reads from its surroundings. -/
structure Target where
  abi : Archi.AbiKind
  cfg : Config

structure PState where
  /-- `PrintAsmaux.next_label`. -/
  nextLabel : Nat := 100
  /-- Numbers of the labels of the current function. -/
  labels : PTree.t Nat := PTree.empty Nat
  /-- Pooled constants, most recent first. -/
  literals64 : List (Int64 × Nat) := []
  literals32 : List (Int32 × Nat) := []

abbrev P := StateT PState Res

def fail {α} (s : String) : P α := StateT.lift (.error (msg s))

def new_label : P Nat :=
  modifyGet fun st => (st.nextLabel, { st with nextLabel := st.nextLabel + 1 })

def transl_label (l : Label) : P Nat := do
  match PTree.get l (← get).labels with
  | some n => return n
  | none =>
    let n ← new_label
    modify fun st => { st with labels := PTree.set l n st.labels }
    return n

def label_literal64 (x : Int64) : P Nat := do
  match (← get).literals64.lookup x with
  | some n => return n
  | none =>
    let n ← new_label
    modify fun st => { st with literals64 := (x, n) :: st.literals64 }
    return n

def label_literal32 (x : Int32) : P Nat := do
  match (← get).literals32.lookup x with
  | some n => return n
  | none =>
    let n ← new_label
    modify fun st => { st with literals32 := (x, n) :: st.literals32 }
    return n

/-! ## Registers -/

def iregNumber : Ireg → Nat
  | .X0 => 0 | .X1 => 1 | .X2 => 2 | .X3 => 3 | .X4 => 4 | .X5 => 5 | .X6 => 6 | .X7 => 7
  | .X8 => 8 | .X9 => 9 | .X10 => 10 | .X11 => 11 | .X12 => 12 | .X13 => 13 | .X14 => 14
  | .X15 => 15 | .X16 => 16 | .X17 => 17 | .X18 => 18 | .X19 => 19 | .X20 => 20 | .X21 => 21
  | .X22 => 22 | .X23 => 23 | .X24 => 24 | .X25 => 25 | .X26 => 26 | .X27 => 27 | .X28 => 28
  | .X29 => 29 | .X30 => 30

def fregNumber : Freg → Nat
  | .D0 => 0 | .D1 => 1 | .D2 => 2 | .D3 => 3 | .D4 => 4 | .D5 => 5 | .D6 => 6 | .D7 => 7
  | .D8 => 8 | .D9 => 9 | .D10 => 10 | .D11 => 11 | .D12 => 12 | .D13 => 13 | .D14 => 14
  | .D15 => 15 | .D16 => 16 | .D17 => 17 | .D18 => 18 | .D19 => 19 | .D20 => 20 | .D21 => 21
  | .D22 => 22 | .D23 => 23 | .D24 => 24 | .D25 => 25 | .D26 => 26 | .D27 => 27 | .D28 => 28
  | .D29 => 29 | .D30 => 30 | .D31 => 31

def xreg (r : Ireg) : String := "x" ++ toString (iregNumber r)
def wreg (r : Ireg) : String := "w" ++ toString (iregNumber r)
def dreg (r : Freg) : String := "d" ++ toString (fregNumber r)
def sreg (r : Freg) : String := "s" ++ toString (fregNumber r)

def ireg : Isize → Ireg → String
  | .X, r => xreg r
  | .W, r => wreg r

def ireg0 : Isize → Ireg0 → String
  | sz, .RR0 r => ireg sz r
  | .X, .XZR => "xzr"
  | .W, .XZR => "wzr"

def iregsp : Isize → Iregsp → String
  | sz, .RR1 r => ireg sz r
  | .X, .XSP => "sp"
  | .W, .XSP => "wsp"

def xregsp := iregsp .X

def freg : Fsize → Freg → String
  | .D, r => dreg r
  | .S, r => sreg r

def preg_annot : Preg → String
  | .IR r => xreg r
  | .FR r => dreg r
  | _ => "<bad register>"

def preg_asm (ty : Typ) : Preg → String
  | .IR r => if ty = .Tint then wreg r else xreg r
  | .FR r => if ty = .Tsingle then sreg r else dreg r
  | _ => "<bad register>"

/-! ## Symbols, labels and sections -/

section
variable (t : Target)

def comment : String := match t.abi with
  | .AAPCS64 => "//"
  | .Apple => ";"

def symbol (id : Ident) : String := match t.abi with
  | .AAPCS64 => t.cfg.atomTable id
  | .Apple => "_" ++ t.cfg.atomTable id

def plus (ofs : Ptrofs) : String :=
  if I64.signed ofs = 0 then "" else " + " ++ toString (I64.signed ofs)

def symbol_offset_high (id : Ident) (ofs : Ptrofs) : String := match t.abi with
  | .AAPCS64 => symbol t id ++ plus ofs
  | .Apple => symbol t id ++ "@PAGE" ++ plus ofs

def symbol_offset_low (id : Ident) (ofs : Ptrofs) : String := match t.abi with
  | .AAPCS64 => "#:lo12:" ++ symbol t id ++ plus ofs
  | .Apple => symbol t id ++ "@PAGEOFF" ++ plus ofs

def label (n : Nat) : String := match t.abi with
  | .AAPCS64 => ".L" ++ toString n
  | .Apple => "L" ++ toString n

def label_high (n : Nat) : String := match t.abi with
  | .AAPCS64 => label t n
  | .Apple => label t n ++ "@PAGE"

def label_low (n : Nat) : String := match t.abi with
  | .AAPCS64 => "#:lo12:" ++ label t n
  | .Apple => label t n ++ "@PAGEOFF"

def load_symbol_address (rd : Ireg) (id : Ident) : String := match t.abi with
  | .AAPCS64 => s!"\tadrp\t{xreg rd}, :got:{symbol t id}\n" ++
      s!"\tldr\t{xreg rd}, [{xreg rd}, #:got_lo12:{symbol t id}]\n"
  | .Apple => s!"\tadrp\t{xreg rd}, {symbol t id}@GOTPAGE\n" ++
      s!"\tldr\t{xreg rd}, [{xreg rd}, {symbol t id}@GOTPAGEOFF]\n"

/-- Section of a variable, given the names for initialized data without and
    with relocations and for zeros. -/
def variable_section (init reloc bss : String) : Sections.Initialized → String
  | .Uninit => if t.cfg.option_fcommon then "COMM" else bss
  | .Init => init
  | .Init_reloc => reloc

def elf_section : Sections.SectionName → String
  | .Section_text => ".text"
  | .Section_data i | .Section_small_data i =>
    variable_section t ".data" ".data" ".bss" i
  | .Section_const i | .Section_small_const i =>
    variable_section t ".section      .rodata" ".section    .data.rel.ro,\"aw\",@progbits"
      ".section      .rodata" i
  | .Section_string sz => elf_mergeable_string_section sz ".section\t.rodata"
  | .Section_literal sz => elf_mergeable_literal_section sz ".section\t.rodata"
  | .Section_jumptable => ".section\t.rodata"
  | .Section_debug_info _ => ".section\t.debug_info,\"\",%progbits"
  | .Section_debug_loc => ".section\t.debug_loc,\"\",%progbits"
  | .Section_debug_abbrev => ".section\t.debug_abbrev,\"\",%progbits"
  | .Section_debug_line _ => ".section\t.debug_line,\"\",%progbits"
  | .Section_debug_ranges => ".section\t.debug_ranges,\"\",%progbits"
  | .Section_debug_str => ".section\t.debug_str,\"MS\",%progbits,1"
  | .Section_user s wr ex =>
    s!".section\t\"{s}\",\"a{if wr then "w" else ""}{if ex then "x" else ""}\",%progbits"
  | .Section_ais_annotation => ".section\t\"__compcert_ais_annotations\",\"\",@note"

def macos_section : Sections.SectionName → String
  | .Section_text => ".text"
  | .Section_data i | .Section_small_data i =>
    variable_section t ".data" ".data" ".data" i
  | .Section_const i | .Section_small_const i =>
    variable_section t ".const" ".const_data" ".const" i
  | .Section_string 1 => ".cstring"
  | .Section_string _ => ".const"
  | .Section_literal 0 => ".const"
  | .Section_literal sz => ".literal" ++ toString sz
  | .Section_jumptable => ".text"
  | .Section_user s wr ex =>
    s!".section\t\"{if wr then "__DATA" else "__TEXT"}\", {s}, {if ex then "regular, pure_instructions" else "regular"}"
  | .Section_debug_info _ => ".section\t__DWARF,__debug_info,regular,debug"
  | .Section_debug_loc => ".section\t__DWARF,__debug_loc,regular,debug"
  | .Section_debug_line _ => ".section\t__DWARF,__debug_line,regular,debug"
  | .Section_debug_str => ".section\t__DWARF,__debug_str,regular,debug"
  | .Section_debug_ranges => ".section\t__DWARF,__debug_ranges,regular,debug"
  | .Section_debug_abbrev => ".section\t__DWARF,__debug_abbrev,regular,debug"
  | .Section_ais_annotation => ".section\t__DATA,__ais_annotation"

def name_of_section : Sections.SectionName → String := match t.abi with
  | .AAPCS64 => elf_section t
  | .Apple => macos_section t

/-! ## Operands -/

def condition_name : Testcond → String
  | .TCeq => "eq" | .TCne => "ne" | .TChs => "hs" | .TClo => "lo" | .TCmi => "mi" | .TCpl => "pl"
  | .TChi => "hi" | .TCls => "ls" | .TCge => "ge" | .TClt => "lt" | .TCgt => "gt" | .TCle => "le"

/-- An immediate, read as a signed number of the operand size. -/
def intsz : Isize → Int → String
  | .X, n => coqint64 (I64.repr n)
  | .W, n => coqint (I32.repr n)

def addressing : Asm.Addressing → String
  | .ADimm b n => s!"[{xregsp b}, #{coqint64 n}]"
  | .ADreg b r => s!"[{xregsp b}, {xreg r}]"
  | .ADlsl b r n => s!"[{xregsp b}, {xreg r}, lsl #{coqint n}]"
  | .ADsxt b r n => s!"[{xregsp b}, {wreg r}, sxtw #{coqint n}]"
  | .ADuxt b r n => s!"[{xregsp b}, {wreg r}, uxtw #{coqint n}]"
  | .ADadr b id ofs => s!"[{xregsp b}, {symbol_offset_low t id ofs}]"
  | .ADpostincr b n => s!"[{xregsp b}], #{coqint64 n}"
  | .ADpreincr b n => s!"[{xregsp b}, #{coqint64 n}]!"

def shiftop : ShiftOp → String
  | .SOnone => ""
  | .SOlsl n => ", lsl #" ++ coqint n
  | .SOlsr n => ", lsr #" ++ coqint n
  | .SOasr n => ", asr #" ++ coqint n
  | .SOror n => ", ror #" ++ coqint n

def regextend (r : Ireg) : ExtendOp → String
  | .EOsxtb n => s!"{wreg r}, sxtb #{coqint n}"
  | .EOsxth n => s!"{wreg r}, sxth #{coqint n}"
  | .EOsxtw n => s!"{wreg r}, sxtw #{coqint n}"
  | .EOuxtb n => s!"{wreg r}, uxtb #{coqint n}"
  | .EOuxth n => s!"{wreg r}, uxth #{coqint n}"
  | .EOuxtw n => s!"{wreg r}, uxtw #{coqint n}"
  | .EOuxtx n => s!"{xreg r}, uxtx #{coqint n}"

/-! ## Floating-point immediates

The `fmov` immediates have a 4-bit fraction and an exponent in -3 .. 4, so
their decimal expansion has at most seven digits after the point. -/

def is_immediate_float64 (bits : Int64) : Bool :=
  let exp : Int := ((bits.toNat / 2 ^ 52) % 2048 : Nat) - 1023
  let mant := bits.toNat % 2 ^ 52
  decide (-3 ≤ exp) && decide (exp ≤ 4) && mant % 2 ^ 48 == 0

def is_immediate_float32 (bits : Int32) : Bool :=
  let exp : Int := ((bits.toNat / 2 ^ 23) % 256 : Nat) - 127
  let mant := bits.toNat % 2 ^ 23
  decide (-3 ≤ exp) && decide (exp ≤ 4) && mant % 2 ^ 19 == 0

/-- `%.7f` for `(16 + frac) * 2 ^ (exp - 4)`, exact for the immediates. -/
def fixed7 (neg : Bool) (frac : Nat) (exp : Int) : String :=
  -- value * 2 ^ 7 is an integer because exp is at least -3
  let scaled := (16 + frac) * 2 ^ (exp + 3).toNat
  let digits := toString (scaled % 128 * 10 ^ 7 / 128)
  (if neg then "-" else "") ++ toString (scaled / 128) ++ "." ++
    String.ofList (List.replicate (7 - digits.length) '0') ++ digits

def fmov_float64 (bits : Int64) : String :=
  fixed7 (decide (2 ^ 63 ≤ bits.toNat)) (bits.toNat % 2 ^ 52 / 2 ^ 48)
    (((bits.toNat / 2 ^ 52) % 2048 : Nat) - 1023)

def fmov_float32 (bits : Int32) : String :=
  fixed7 (decide (2 ^ 31 ≤ bits.toNat)) (bits.toNat % 2 ^ 23 / 2 ^ 19)
    (((bits.toNat / 2 ^ 23) % 256 : Nat) - 127)

/-! ## Builtins that reach the assembler -/

def annot_arg : BuiltinArg Preg → String
  | .BA x => preg_annot x
  | .BA_int n => coqint n
  | .BA_long n => coqint64 n
  | .BA_float n => float_g18 n
  | .BA_single n => single_g18 n
  | .BA_loadstack chunk ofs =>
    s!"mem(sp + {I32.signed (BitVec.setWidth 32 ofs)}, {size_chunk chunk})"
  | .BA_addrstack ofs => s!"(sp + {I32.signed (BitVec.setWidth 32 ofs)})"
  | .BA_loadglobal chunk id ofs =>
    s!"mem(\"{t.cfg.atomTable id}\" + {I32.signed (BitVec.setWidth 32 ofs)}, {size_chunk chunk})"
  | .BA_addrglobal id ofs => s!"(\"{t.cfg.atomTable id}\" + {I32.signed (BitVec.setWidth 32 ofs)})"
  | .BA_splitlong hi lo => s!"({annot_arg hi} * 0x100000000 + {annot_arg lo})"
  | .BA_addptr a b => s!"({annot_arg a} + {annot_arg b})"

def annot_text (txt : String) (args : List (BuiltinArg Preg)) : String :=
  let fragment : String ⊕ String → String
    | .inl s => s
    | .inr "%%" => "%"
    | .inr s => match args[(s.drop 1).toNat?.getD 0 - 1]? with
      | some a => annot_arg t a
      | none => s!"<bad parameter {s}>"
  String.join ((split_annot_params txt).map fragment)

def debug_text (kind : Nat) (txt : String) (args : List (BuiltinArg Preg)) : String :=
  let list := String.join (args.map fun a => " " ++ annot_arg t a)
  match kind with
  | 3 => s!"{comment t} debug: start live range {txt} ={list}\n"
  | 4 => s!"{comment t} debug: end live range {txt}\n"
  | 5 => s!"{comment t} debug: {txt} resides at{list}\n"
  | 6 => s!"{comment t} debug: current scopes{list}\n"
  | _ => ""

def inline_asm (txt : String) (sg : Signature) (args : List (BuiltinArg Preg))
    (res : BuiltinRes Preg) : P String := do
  let (operands, types) ← match sg.sig_res, res with
    | .Xvoid, _ => pure (args, proj_sig_args sg)
    | tres, .BR r => pure (.BA r :: args, proj_xtype tres :: proj_sig_args sg)
    | _, _ => fail "ill-formed inline assembly result"
  let fragment : String ⊕ String → String
    | .inl s => s
    | .inr "%%" => "%"
    | .inr s =>
      let number := (String.ofList (s.toList.dropWhile fun c => !c.isDigit)).toNat?.getD 0
      match types[number]?, operands[number]? with
      | some ty, some (.BA r) => preg_asm ty r
      | _, _ => s!"<bad parameter {s}>"
  return s!"{comment t} begin inline assembly\n\t" ++
    String.join ((split_asm_params txt).map fragment) ++ s!"\n{comment t} end inline assembly\n"

/-! ## Instructions -/

def op (name : String) (args : List String) : String :=
  "\t" ++ name ++ "\t" ++ String.intercalate ", " args ++ "\n"

def memop (name reg : String) (a : Asm.Addressing) : P String :=
  return op name [reg, addressing t a]

/-- Sizes, a destination, a first operand that may be zero, a shifted one. -/
def shifted (name : String) (sz : Isize) (rd : Ireg) (r1 : Ireg0) (r2 : Ireg) (s : ShiftOp) :
    P String := return op name [ireg sz rd, ireg0 sz r1, ireg sz r2 ++ shiftop s]

def ireg3 (name : String) (sz : Isize) (rd r1 r2 : Ireg) : P String :=
  return op name [ireg sz rd, ireg sz r1, ireg sz r2]

def freg2 (name : String) (sz : Fsize) (rd r1 : Freg) : P String :=
  return op name [freg sz rd, freg sz r1]

def freg3 (name : String) (sz : Fsize) (rd r1 r2 : Freg) : P String :=
  return op name [freg sz rd, freg sz r1, freg sz r2]

def freg4 (name : String) (sz : Fsize) (rd r1 r2 r3 : Freg) : P String :=
  return op name [freg sz rd, freg sz r1, freg sz r2, freg sz r3]

def bitfield (name : String) (sz : Isize) (rd r1 : Ireg) (r : Int32) (s : Int) : P String :=
  return op name [ireg sz rd, ireg sz r1, coqint r, toString s]

def jump (l : Label) (name : String) (args : List String := []) : P String :=
  return op name (args ++ [label t (← transl_label l)])

def instruction : Instruction → P String
  | .Pb l => jump t l "b"
  | .Pbc c l => jump t l ("b." ++ condition_name c)
  | .Pbl id _ => return op "bl" [symbol t id]
  | .Pbs id _ => return op "b" [symbol t id]
  | .Pblr r _ => return op "blr" [xreg r]
  | .Pbr r _ => return op "br" [xreg r]
  | .Pret r => return op "ret" [xreg r]
  | .Pcbnz sz r l => jump t l "cbnz" [ireg sz r]
  | .Pcbz sz r l => jump t l "cbz" [ireg sz r]
  | .Ptbnz sz r n l => jump t l "tbnz" [ireg sz r, "#" ++ coqint n]
  | .Ptbz sz r n l => jump t l "tbz" [ireg sz r, "#" ++ coqint n]
  | .Pldrw rd a | .Pldrw_a rd a | .Pldrzw rd a => memop t "ldr" (wreg rd) a
  | .Pldrx rd a | .Pldrx_a rd a => memop t "ldr" (xreg rd) a
  | .Pldrb _ rd a => memop t "ldrb" (wreg rd) a
  | .Pldrsb sz rd a => memop t "ldrsb" (ireg sz rd) a
  | .Pldrh _ rd a => memop t "ldrh" (wreg rd) a
  | .Pldrsh sz rd a => memop t "ldrsh" (ireg sz rd) a
  | .Pldrsw rd a => memop t "ldrsw" (xreg rd) a
  | .Pldp r1 r2 a => memop t "ldp" (xreg r1 ++ ", " ++ xreg r2) a
  | .Pstrw r a | .Pstrw_a r a => memop t "str" (wreg r) a
  | .Pstrx r a | .Pstrx_a r a => memop t "str" (xreg r) a
  | .Pstrb r a => memop t "strb" (wreg r) a
  | .Pstrh r a => memop t "strh" (wreg r) a
  | .Pstp r1 r2 a => memop t "stp" (xreg r1 ++ ", " ++ xreg r2) a
  | .Paddimm sz rd r1 n => return op "add" [iregsp sz rd, iregsp sz r1, "#" ++ intsz sz n]
  | .Psubimm sz rd r1 n => return op "sub" [iregsp sz rd, iregsp sz r1, "#" ++ intsz sz n]
  | .Pcmpimm sz r1 n => return op "cmp" [ireg sz r1, "#" ++ intsz sz n]
  | .Pcmnimm sz r1 n => return op "cmn" [ireg sz r1, "#" ++ intsz sz n]
  | .Pmov rd r1 => return op "mov" [xregsp rd, xregsp r1]
  | .Pandimm sz rd r1 n => return op "and" [ireg sz rd, ireg0 sz r1, "#" ++ intsz sz n]
  | .Peorimm sz rd r1 n => return op "eor" [ireg sz rd, ireg0 sz r1, "#" ++ intsz sz n]
  | .Porrimm sz rd r1 n => return op "orr" [ireg sz rd, ireg0 sz r1, "#" ++ intsz sz n]
  | .Ptstimm sz r1 n => return op "tst" [ireg sz r1, "#" ++ intsz sz n]
  | .Pmovz sz rd n pos => return op "movz" [ireg sz rd, s!"#{n.toNat}", s!"lsl #{pos}"]
  | .Pmovn sz rd n pos => return op "movn" [ireg sz rd, s!"#{n.toNat}", s!"lsl #{pos}"]
  | .Pmovk sz rd n pos => return op "movk" [ireg sz rd, s!"#{n.toNat}", s!"lsl #{pos}"]
  | .Padrp rd id ofs => return op "adrp" [xreg rd, symbol_offset_high t id ofs]
  | .Paddadr rd r1 id ofs => return op "add" [xreg rd, xreg r1, symbol_offset_low t id ofs]
  | .Psbfiz sz rd r1 r s => bitfield "sbfiz" sz rd r1 r s
  | .Psbfx sz rd r1 r s => bitfield "sbfx" sz rd r1 r s
  | .Pubfiz sz rd r1 r s => bitfield "ubfiz" sz rd r1 r s
  | .Pubfx sz rd r1 r s => bitfield "ubfx" sz rd r1 r s
  | .Padd sz rd r1 r2 s => shifted "add" sz rd r1 r2 s
  | .Psub sz rd r1 r2 s => shifted "sub" sz rd r1 r2 s
  | .Pcmp sz r1 r2 s => return op "cmp" [ireg0 sz r1, ireg sz r2 ++ shiftop s]
  | .Pcmn sz r1 r2 s => return op "cmn" [ireg0 sz r1, ireg sz r2 ++ shiftop s]
  | .Paddext rd r1 r2 x => return op "add" [xregsp rd, xregsp r1, regextend r2 x]
  | .Psubext rd r1 r2 x => return op "sub" [xregsp rd, xregsp r1, regextend r2 x]
  | .Pcmpext r1 r2 x => return op "cmp" [xreg r1, regextend r2 x]
  | .Pcmnext r1 r2 x => return op "cmn" [xreg r1, regextend r2 x]
  | .Pand sz rd r1 r2 s => shifted "and" sz rd r1 r2 s
  | .Pbic sz rd r1 r2 s => shifted "bic" sz rd r1 r2 s
  | .Peon sz rd r1 r2 s => shifted "eon" sz rd r1 r2 s
  | .Peor sz rd r1 r2 s => shifted "eor" sz rd r1 r2 s
  | .Porr sz rd r1 r2 s => shifted "orr" sz rd r1 r2 s
  | .Porn sz rd r1 r2 s => shifted "orn" sz rd r1 r2 s
  | .Ptst sz r1 r2 s => return op "tst" [ireg0 sz r1, ireg sz r2 ++ shiftop s]
  | .Pasrv sz rd r1 r2 => ireg3 "asr" sz rd r1 r2
  | .Plslv sz rd r1 r2 => ireg3 "lsl" sz rd r1 r2
  | .Plsrv sz rd r1 r2 => ireg3 "lsr" sz rd r1 r2
  | .Prorv sz rd r1 r2 => ireg3 "ror" sz rd r1 r2
  | .Pcls sz rd r1 => return op "cls" [ireg sz rd, ireg sz r1]
  | .Pclz sz rd r1 => return op "clz" [ireg sz rd, ireg sz r1]
  | .Prev sz rd r1 => return op "rev" [ireg sz rd, ireg sz r1]
  | .Prev16 sz rd r1 => return op "rev16" [ireg sz rd, ireg sz r1]
  | .Prbit sz rd r1 => return op "rbit" [ireg sz rd, ireg sz r1]
  | .Pcsel rd r1 r2 c => return op "csel" [xreg rd, xreg r1, xreg r2, condition_name c]
  | .Pcset rd c => return op "cset" [xreg rd, condition_name c]
  | .Pmadd sz rd r1 r2 r3 => return op "madd" [ireg sz rd, ireg sz r1, ireg sz r2, ireg0 sz r3]
  | .Pmsub sz rd r1 r2 r3 => return op "msub" [ireg sz rd, ireg sz r1, ireg sz r2, ireg0 sz r3]
  | .Psmulh rd r1 r2 => ireg3 "smulh" .X rd r1 r2
  | .Pumulh rd r1 r2 => ireg3 "umulh" .X rd r1 r2
  | .Psdiv sz rd r1 r2 => ireg3 "sdiv" sz rd r1 r2
  | .Pudiv sz rd r1 r2 => ireg3 "udiv" sz rd r1 r2
  | .Pldrs rd a => memop t "ldr" (sreg rd) a
  | .Pldrd rd a | .Pldrd_a rd a => memop t "ldr" (dreg rd) a
  | .Pstrs r a => memop t "str" (sreg r) a
  | .Pstrd r a | .Pstrd_a r a => memop t "str" (dreg r) a
  | .Pfmov rd r1 => freg2 "fmov" .D rd r1
  | .Pfmovimmd rd f => do
    let bits := Float.to_bits f
    if is_immediate_float64 bits then return op "fmov" [dreg rd, "#" ++ fmov_float64 bits]
    else
      let l ← label_literal64 bits
      return op "adrp" ["x16", label_high t l] ++
        s!"\tldr\t{dreg rd}, [x16, {label_low t l}] {comment t} {float_g18 f}\n"
  | .Pfmovimms rd f => do
    let bits := Float32'.to_bits f
    if is_immediate_float32 bits then return op "fmov" [sreg rd, "#" ++ fmov_float32 bits]
    else
      let l ← label_literal32 bits
      return op "adrp" ["x16", label_high t l] ++
        s!"\tldr\t{sreg rd}, [x16, {label_low t l}] {comment t} {single_g18 f}\n"
  | .Pfmovi .D rd r1 => return op "fmov" [dreg rd, ireg0 .X r1]
  | .Pfmovi .S rd r1 => return op "fmov" [sreg rd, ireg0 .W r1]
  | .Pfcvtds rd r1 => return op "fcvt" [dreg rd, sreg r1]
  | .Pfcvtsd rd r1 => return op "fcvt" [sreg rd, dreg r1]
  | .Pfcvtzs isz fsz rd r1 => return s!"\tfcvtzs  {ireg isz rd}, {freg fsz r1}\n"
  | .Pfcvtzu isz fsz rd r1 => return s!"\tfcvtzu  {ireg isz rd}, {freg fsz r1}\n"
  | .Pscvtf fsz isz rd r1 => return op "scvtf" [freg fsz rd, ireg isz r1]
  | .Pucvtf fsz isz rd r1 => return op "ucvtf" [freg fsz rd, ireg isz r1]
  | .Pfabs sz rd r1 => freg2 "fabs" sz rd r1
  | .Pfneg sz rd r1 => freg2 "fneg" sz rd r1
  | .Pfsqrt sz rd r1 => freg2 "fsqrt" sz rd r1
  | .Pfadd sz rd r1 r2 => freg3 "fadd" sz rd r1 r2
  | .Pfdiv sz rd r1 r2 => freg3 "fdiv" sz rd r1 r2
  | .Pfmul sz rd r1 r2 => freg3 "fmul" sz rd r1 r2
  | .Pfnmul sz rd r1 r2 => freg3 "fnmul" sz rd r1 r2
  | .Pfsub sz rd r1 r2 => freg3 "fsub" sz rd r1 r2
  | .Pfmadd sz rd r1 r2 r3 => freg4 "fmadd" sz rd r1 r2 r3
  | .Pfmsub sz rd r1 r2 r3 => freg4 "fmsub" sz rd r1 r2 r3
  | .Pfnmadd sz rd r1 r2 r3 => freg4 "fnmadd" sz rd r1 r2 r3
  | .Pfnmsub sz rd r1 r2 r3 => freg4 "fnmsub" sz rd r1 r2 r3
  | .Pfmax sz rd r1 r2 => freg3 "fmax" sz rd r1 r2
  | .Pfmin sz rd r1 r2 => freg3 "fmin" sz rd r1 r2
  | .Pfcmp sz r1 r2 => freg2 "fcmp" sz r1 r2
  | .Pfcmp0 sz r1 => return op "fcmp" [freg sz r1, "#0.0"]
  | .Pfsel rd r1 r2 c => return op "fcsel" [dreg rd, dreg r1, dreg r2, condition_name c]
  | .Pnop => return "\tnop\n"
  | .Pallocframe .. | .Pfreeframe .. => fail "unexpanded stack frame"
  | .Pcvtx2w _ => return ""
  | .Plabel l => return label t (← transl_label l) ++ ":\n"
  | .Ploadsymbol rd id => return load_symbol_address t rd id
  | .Pcvtsw2x rd r1 => return op "sxtw" [xreg rd, wreg r1]
  | .Pcvtuw2x rd r1 => return op "uxtw" [xreg rd, wreg r1]
  | .Pbtbl r1 tbl => do
    let l := label t (← new_label)
    let entries ← tbl.mapM fun d => jump t d "b"
    return op "adr" ["x16", l] ++ op "add" ["x16", "x16", wreg r1, "uxtw #2"] ++ op "br" ["x16"] ++
      l ++ ":" ++ String.join entries
  | .Pcfi_adjust n =>
    return if t.cfg.asm_supports_cfi then s!"\t.cfi_adjust_cfa_offset\t{coqint n}\n" else ""
  | .Pcfi_rel_offset n =>
    return if t.cfg.asm_supports_cfi then s!"\t.cfi_rel_offset\tx30, {coqint n}\n" else ""
  | .Pbuiltin (.EF_annot kind txt _) args _ =>
    if kind.toNat = 1 then
      return s!"{comment t} annotation: {quote_string (annot_text t txt args)}\n"
    else fail "AIS annotations are not supported"
  | .Pbuiltin (.EF_debug kind txt _) args _ =>
    if kind.toNat = 1 then fail "line numbers are not supported"
    else return debug_text t kind.toNat (t.cfg.atomTable txt) args
  | .Pbuiltin (.EF_inline_asm txt sg _) args res => inline_asm t txt sg args res
  | .Pbuiltin .. => fail "unexpanded builtin"

end
end LCC.AArch64.TargetPrinter
