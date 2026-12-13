/-
  Conservative x86-64 ELF reader for PrintAsm output. The guide records
  information absent from the textual format, never the generated bodies or
  initializer values. The whole input must parse, including data sections.
-/
import LCC.X86.ATTCode

namespace LCC.PrintAsmProof

open ATT Asm
open PrintAsmaux (Config)

/-- Source declarations surviving only as auxiliary data. The boolean
    `external` on variables means that the initializer list was empty. -/
inductive Decl where
  | ext (ef : ExternalFunction)
  | body (sg : Signature) (hints : List Hint)
  | obj (readonly vol external : Bool)
  deriving Repr, DecidableEq

structure Guide where
  decls : List (Ident × Decl)
  exports : List Ident
  entry : Ident
  /-- The sole extra external name interned by Asmexpand on this target.
      It has no .Gfun declaration in the incoming program. -/
  helpers : List Ident
  deriving Repr, DecidableEq

def guide (p : Asm.program) : Guide :=
  let decls := p.prog_defs.map fun (id, d) =>
    (id, match d with
      | .Gfun (.External ef) => Decl.ext ef
      | .Gfun (.Internal f) => .body f.fn_sig (f.fn_code.map hint)
      | .Gvar v => .obj v.gvar_readonly v.gvar_volatile v.gvar_init.isEmpty)
  let defined := decls.map Prod.fst
  let helpers := p.prog_defs.flatMap fun (_, d) =>
    match d with
    | .Gfun (.Internal f) => f.fn_code.filterMap fun i =>
      match i with
      | .Pcall_s id _ => if defined.contains id then none else some id
      | _ => none
    | _ => []
  ⟨decls, p.prog_public, p.prog_main, helpers.eraseDups⟩

namespace ELF

private structure Input where
  lines : List String
  used : List String := []
  masks : Bool := false

private abbrev Reader := StateT Input Option

private def requireSome {α : Type} (a : Option α) : Reader α :=
  fun st => a.map (·, st)

private def pop : Reader String := do
  let st ← get
  let l :: ls := st.lines | failure
  set { st with lines := ls }
  return l

private def expect (line : String) : Reader Unit := do
  guard ((← pop) == line)

private def nextIs (line : String) : Reader Bool := do
  return (← get).lines.head? == some line

private def takeLines (n : Nat) : Reader (List String) := do
  let st ← get
  let (pre, post) := st.lines.splitAt n
  guard (pre.length == n)
  set { st with lines := post }
  return pre

private def takeWhileLines (f : String → Bool) : Reader (List String) := do
  let st ← get
  let (pre, post) := st.lines.span f
  set { st with lines := post }
  return pre

private def align (n : Nat) : Reader Unit := do
  guard (n > 0 && n ≤ 0x100000 && n &&& (n - 1) == 0)
  expect s!"\t.align\t{n}"

private def header (name : String) (isFunc exported : Bool) : Reader Unit := do
  if exported then
    expect (if isFunc then "\t.globl " ++ name else "\t.globl\t" ++ name)
  expect (name ++ ":")

private def trailer (name kind : String) : Reader Unit := do
  expect s!"\t.type\t{name}, @{kind}"
  expect s!"\t.size\t{name}, . - {name}"

/-- Bind each printed local declaration to a source binder in declaration
    order. A compound jump's private skip label is excluded from the branch
    namespace. All definitions, including private labels, must be distinct. -/
private def localLabels (hs : List Hint) (body : List String) :
    Reader (List (String × Asm.label)) := do
  let names := body.filterMap (before ":")
  let binders := hs.filterMap fun h => match h with
    | .bind l => some (some l)
    | .compound => some none
    | _ => none
  guard (names.length == binders.length && names.all localName)
  let labels : List (String × Asm.label) := (names.zip binders).filterMap fun (name, opt) => opt.map (name, ·)
  guard (labels.map Prod.snd).Nodup
  modify fun st => { st with used := names ++ st.used }
  return labels

private def pool {α : Type} (n : Nat) (parse : String → Option α) :
    Reader (List (String × α)) := do
  let sec := s!"\t.section\t.rodata.cst{n},\"aM\",@progbits,{n}"
  unless ← nextIs sec do return []
  expect sec
  align n
  let ls ← takeWhileLines (·.startsWith ".L")
  guard (!ls.isEmpty)
  let entries ← ls.mapM fun l => do
    let [key, value] := l.splitOn ":\t.long\t" | failure
    guard (localName key)
    let x ← requireSome (parse value)
    return (key, x)
  modify fun st => { st with used := entries.map Prod.fst ++ st.used }
  return entries

private def jumpTables (hs : List Hint) (labels : List (String × Asm.label)) :
    Reader (List (String × List Asm.label)) := do
  let sizes := hs.reverse.filterMap fun h => match h with
    | .table n => some n
    | _ => none
  if sizes.isEmpty then return []
  expect "\t.section\t.rodata"
  align 4
  sizes.mapM fun size => do
    let (l :: rest) ← takeLines size | failure
    let [name, first] := l.splitOn ":" | failure
    guard (localName name)
    modify fun st => { st with used := name :: st.used }
    let targets ← (first :: rest).mapM fun line => do
      let diff ← requireSome (after "\t.long\t" line)
      let key ← requireSome (before (" - " ++ name) diff)
      requireSome (labels.lookup key)
    return (name, targets)

private def usesMask : Instruction → Bool
  | .Pnegd .. | .Pnegs .. | .Pabsd .. | .Pabss .. => true
  | _ => false

private def readFunction (cfg : Config) (names : Symbols) (id : Ident)
    (sg : Signature) (hs : List Hint) : Reader Asm.Function := do
  guard (!cfg.atom_is_iso_inline_definition id)
  let sections := (cfg.fun_sections id).getD
    (.Section_text, .Section_literal 0, .Section_jumptable)
  guard (sections == (.Section_text, .Section_literal 0, .Section_jumptable))
  expect "\t.text"
  align (cfg.option_falignfunctions.getD 16)
  header (cfg.atomTable id) true (!cfg.atom_is_static id)
  expect "\t.cfi_startproc"
  let body ← takeLines (hs.map arity).sum
  expect "\t.cfi_endproc"
  trailer (cfg.atomTable id) "function"
  let labels ← localLabels hs body
  let quads ← pool 8 wordPair
  let words ← pool 4 hexWord
  let tables ← jumpTables hs labels
  let ctx := { names, plt := cfg.symbol_is_relocatable, labels, words, quads, tables : Context }
  let code ← requireSome (readCode ctx hs body)
  if code.any usesMask then modify fun st => { st with masks := true }
  return ⟨sg, code⟩

private def octalDigit (c : Char) : Option Nat := do
  guard ('0' ≤ c && c ≤ '7')
  return c.toNat - '0'.toNat

/-- Every byte has to be present in the .ascii payload, including a NUL
    terminator if any. Only the printer's three-digit octal escapes are read. -/
private def bytes : List Char → Option (List InitData)
  | [] => some []
  | '\\' :: a :: b :: c :: rest => do
    let n := (← octalDigit a) * 64 + (← octalDigit b) * 8 + (← octalDigit c)
    guard (n < 256)
    return .Init_int8 (I32.repr n) :: (← bytes rest)
  | c :: rest => do
    guard (32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\')
    return .Init_int8 (I32.repr c.toNat) :: (← bytes rest)

private def datum (names : Symbols) (line : String) : Option InitData := do
  let ["", op, arg] := line.splitOn "\t" | none
  match op with
  | ".byte" => return .Init_int8 (I32.repr (← bounded (-128) 255 (← decimal arg)))
  | ".short" => return .Init_int16 (I32.repr (← bounded (-32768) 65535 (← decimal arg)))
  | ".long" =>
    let value ← uncomment arg
    if value != arg then
      if value.contains "," then return .Init_float64 (Float.of_bits (← wordPair value))
      return .Init_float32 (Float32'.of_bits (← hexWord value))
    if arg.contains "," then return .Init_int64 (← wordPair arg)
    return .Init_int32 (I32.repr (← signed32 arg))
  | ".space" => return .Init_space (← bounded 1 9223372036854775807 (← decimal arg))
  | ".quad" =>
    let (id, ofs) ← symbolAddend names arg
    return .Init_addrof id ofs
  | _ => none

private def dataSection (common : Bool) : Sections.SectionName → Option String
  | .Section_data i | .Section_small_data i =>
    match i with
    | .Uninit => some (if common then "COMM" else ".bss")
    | _ => some ".data"
  | .Section_const i | .Section_small_const i =>
    match i with
    | .Uninit => if common then some "COMM" else some ".section      .rodata"
    | .Init => some ".section      .rodata"
    | .Init_reloc => some ".section    .data.rel.ro,\"aw\",@progbits"
  | .Section_string 0 => some ".section\t.rodata"
  | .Section_string n =>
    if [1, 2, 4].contains n then some s!".section\t.rodata.str{n}.{n},\"aMS\",@progbits,{n}"
    else none
  | _ => none

private def storage (cfg : Config) (names : Symbols) (id : Ident) : Reader (List InitData) := do
  let sec := (cfg.var_section id).getD (.Section_data .Init)
  let sectionName ← requireSome (dataSection cfg.option_fcommon sec)
  let name := cfg.atomTable id
  let alignment := (cfg.atom_alignof id).getD 8
  if sectionName == "COMM" then
    guard (alignment > 0 && alignment ≤ 0x100000 && alignment &&& (alignment - 1) == 0)
    if cfg.atom_is_static id then expect ("\t.local\t" ++ name)
    let args ← requireSome (after ("\t.comm\t" ++ name ++ ", ") (← pop))
    let s ← requireSome (before (", " ++ toString alignment) args)
    let n ← requireSome (decimal s)
    guard (0 ≤ n && n ≤ 9223372036854775807)
    return [.Init_space n]
  expect ("\t" ++ sectionName)
  align alignment
  header name false (!cfg.atom_is_static id)
  let ls ← takeWhileLines (fun l => !l.startsWith "\t.type\t")
  trailer name "object"
  let data ← match ls with
    | [l] => do
      if let some payload := after "\t.ascii\t\"" l then
        guard (cfg.atom_literal id == .String_literal)
        let text ← requireSome (before "\"" payload)
        requireSome (bytes text.toList)
      else
        return [← requireSome (datum names l)]
    | _ => ls.mapM (fun l => requireSome (datum names l))
  guard (!data.isEmpty)
  if sectionName == ".bss" then
    guard (data.all fun d => match d with | .Init_space _ => true | _ => false)
  return data

private def readDecl (cfg : Config) (names : Symbols) (entry : Ident × Decl) :
    Reader (Ident × Globdef Asm.fundef Unit) := do
  let (id, decl) := entry
  match decl with
  | .ext ef => return (id, .Gfun (.External ef))
  | .body sg hs => return (id, .Gfun (.Internal (← readFunction cfg names id sg hs)))
  | .obj ro vol ext =>
    let data ← if ext then pure [] else storage cfg names id
    return (id, .Gvar ⟨(), data, ro, vol⟩)

private def masks : Reader Unit := do
  expect "\t.section\t.rodata.cst16,\"aM\",@progbits,16"
  align 16
  expect "__negd_mask:\t.quad   0x8000000000000000, 0"
  expect "__absd_mask:\t.quad   0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF"
  expect "__negs_mask:\t.long   0x80000000, 0, 0, 0"
  expect "__abss_mask:\t.long   0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF"

private def comment (start : String) : Reader Unit := do
  let line ← pop
  guard (line.startsWith start && !line.endsWith "\\" && !line.contains "\r" && !line.contains '\x00')

private def program (cfg : Config) (g : Guide) : Reader Asm.program := do
  guard (cfg.system == "linux" && !cfg.option_g && cfg.asm_supports_cfi)
  let names := g.decls.map (fun (id, _) => (cfg.atomTable id, id))
  guard (names.all fun (s, id) => globalName s && (g.exports.contains id != cfg.atom_is_static id))
  guard (g.helpers.all fun id => cfg.atomTable id == "__compcert_va_saveregs")
  let names := names ++ g.helpers.map (fun id => (cfg.atomTable id, id))
  guard (names.map Prod.fst).Nodup
  guard (names.map Prod.snd).Nodup
  comment "# File generated by CompCert "
  comment "# Command line:"
  let defs ← g.decls.mapM (readDecl cfg names)
  if (← get).masks then masks
  expect ""
  expect "\t.section .note.GNU-stack,\"\",%progbits"
  expect ""
  let st ← get
  guard st.lines.isEmpty
  guard st.used.Nodup
  return ⟨defs, g.exports, g.entry⟩

/-- Interpret x86-64 Linux text in the presence of explicit non-textual
    metadata. The input is the entire file including the last line feed. -/
def decode (cfg : Config) (g : Guide) (s : String) : Option Asm.program :=
  (program cfg g { lines := s.splitOn "\n" }).map Prod.fst

end ELF

export ELF (decode)

end LCC.PrintAsmProof
