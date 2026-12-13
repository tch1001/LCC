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

private structure Input (src : List String) where
  lines : List String
  remaining : lines <:+ src
  used : List String := []
  masks : Bool := false

private abbrev Reader (src : List String) := StateT (Input src) Option

variable {src : List String}

private def requireSome {α : Type} (a : Option α) : Reader src α :=
  fun st => a.map (·, st)

private def pop : Reader src String := do
  let st ← get
  let l ← requireSome st.lines.head?
  set { st with lines := st.lines.tail, remaining := (List.tail_suffix _).trans st.remaining }
  return l

private def expect (line : String) : Reader src Unit := do
  guard ((← pop) == line)

private def nextIs (line : String) : Reader src Bool := do
  return (← get).lines.head? == some line

private def chunk (n : Nat) : Reader src { ls : List String // ls <:+: src } := do
  let st ← get
  let pre := st.lines.take n
  guard (pre.length == n)
  set { st with lines := st.lines.drop n, remaining := (List.drop_suffix _ _).trans st.remaining }
  return ⟨pre, (List.take_prefix _ _).isInfix.trans st.remaining.isInfix⟩

private def takeLines (n : Nat) : Reader src (List String) := do
  return (← chunk n).val

private def takeWhileLines (f : String → Bool) : Reader src (List String) := do
  let st ← get
  set { st with lines := st.lines.dropWhile f,
                remaining := (List.dropWhile_suffix _).trans st.remaining }
  return st.lines.takeWhile f

private def validAlignment (n : Nat) : Bool :=
  n > 0 && n ≤ 0x100000 && n &&& (n - 1) == 0

private def align (n : Nat) : Reader src Unit := do
  guard (validAlignment n)
  expect s!"\t.align\t{n}"

/-- Bind each printed local declaration to a source binder in declaration
    order. A compound jump's private skip label is excluded from the branch
    namespace. All definitions, including private labels, must be distinct. -/
private def localLabels (hs : List Hint) (body : List String) :
    Reader src (List (String × Asm.label)) := do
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
    Reader src (List (String × α)) := do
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
    Reader src (List (String × List Asm.label)) := do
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

/-- All semantic directives framing one emitted function body. -/
def prologue (cfg : Config) (id : Ident) : List String :=
  let name := cfg.atomTable id
  ["\t.text", s!"\t.align\t{cfg.option_falignfunctions.getD 16}"] ++
    (if cfg.atom_is_static id then [] else ["\t.globl " ++ name]) ++
    [name ++ ":", "\t.cfi_startproc"]

def epilogue (cfg : Config) (id : Ident) : List String :=
  let name := cfg.atomTable id
  ["\t.cfi_endproc", s!"\t.type\t{name}, @function", s!"\t.size\t{name}, . - {name}"]

/-- Independently stated property of a function in the complete source file.
    Infix here means contiguous occurrence, with no intervening lines. -/
def FunctionAt (cfg : Config) (names : Symbols) (src : List String)
    (id : Ident) (f : Asm.Function) : Prop :=
  ∃ (ctx : Context) (body : List String), ctx.names = names ∧ ctx.plt = cfg.symbol_is_relocatable ∧
    Reads ctx body f.fn_code ∧ prologue cfg id ++ body ++ epilogue cfg id <:+: src

private def readFunction (cfg : Config) (names : Symbols) (id : Ident)
    (sg : Signature) (hs : List Hint) :
    Reader src { f : Asm.Function // FunctionAt cfg names src id f } := do
  guard (!cfg.atom_is_iso_inline_definition id)
  let sections := (cfg.fun_sections id).getD
    (.Section_text, .Section_literal 0, .Section_jumptable)
  guard (sections == (.Section_text, .Section_literal 0, .Section_jumptable))
  guard (validAlignment (cfg.option_falignfunctions.getD 16))
  let n := (hs.map arity).sum
  let pre := prologue cfg id
  let post := epilogue cfg id
  let whole ← chunk (pre.length + n + post.length)
  let body := (whole.val.drop pre.length).take n
  if h : whole.val = pre ++ body ++ post then
    let labels ← localLabels hs body
    let quads ← pool 8 wordPair
    let words ← pool 4 hexWord
    let tables ← jumpTables hs labels
    let ctx := { names, plt := cfg.symbol_is_relocatable, labels, words, quads, tables : Context }
    match hc : readCode ctx hs body with
    | none => failure
    | some code =>
      if code.any usesMask then modify fun st => { st with masks := true }
      return ⟨⟨sg, code⟩, ctx, body, rfl, rfl, (readCode_sound hc).1, h ▸ whole.property⟩
  else failure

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

def sectionFor (cfg : Config) (id : Ident) : Option String :=
  dataSection cfg.option_fcommon ((cfg.var_section id).getD (.Section_data .Init))

def commonLines (cfg : Config) (id : Ident) (n : Int) : List String :=
  let name := cfg.atomTable id
  (if cfg.atom_is_static id then ["\t.local\t" ++ name] else []) ++
    [s!"\t.comm\t{name}, {n}, {(cfg.atom_alignof id).getD 8}"]

def objectHeader (cfg : Config) (id : Ident) (sec : String) : List String :=
  let name := cfg.atomTable id
  ["\t" ++ sec, s!"\t.align\t{(cfg.atom_alignof id).getD 8}"] ++
    (if cfg.atom_is_static id then [] else ["\t.globl\t" ++ name]) ++ [name ++ ":"]

def objectEnd (cfg : Config) (id : Ident) : List String :=
  let name := cfg.atomTable id
  [s!"\t.type\t{name}, @object", s!"\t.size\t{name}, . - {name}"]

/-- Read the complete list of data directives, including escaped strings. -/
def initializers (cfg : Config) (names : Symbols) (id : Ident)
    (ls : List String) : Option (List InitData) := do
  match ls with
  | [l] =>
    if let some payload := after "\t.ascii\t\"" l then
      guard (cfg.atom_literal id == .String_literal)
      bytes (← before "\"" payload).toList
    else return [← datum names l]
  | _ => ls.mapM (datum names)

/-- Every non-external object has either the matching .comm allocation or
    its own block of contiguous data directives in the requested section. -/
def ObjectAt (cfg : Config) (names : Symbols) (src : List String)
    (id : Ident) (data : List InitData) : Prop :=
  (∃ n, data = [.Init_space n] ∧ sectionFor cfg id = some "COMM" ∧
    commonLines cfg id n <:+: src) ∨
  (∃ sec ls, sectionFor cfg id = some sec ∧ sec ≠ "COMM" ∧
    initializers cfg names id ls = some data ∧
    objectHeader cfg id sec ++ ls ++ objectEnd cfg id <:+: src)

private def storage (cfg : Config) (names : Symbols) (id : Ident) :
    Reader src { data : List InitData // ObjectAt cfg names src id data } := do
  let alignment := (cfg.atom_alignof id).getD 8
  guard (validAlignment alignment)
  match hsec : sectionFor cfg id with
  | none => failure
  | some sec =>
    if hc : sec = "COMM" then
      let whole ← chunk (if cfg.atom_is_static id then 2 else 1)
      let last ← requireSome whole.val.getLast?
      let args ← requireSome (after ("\t.comm\t" ++ cfg.atomTable id ++ ", ") last)
      let s ← requireSome (before (", " ++ toString alignment) args)
      let n ← requireSome (decimal s)
      guard (0 ≤ n && n ≤ 9223372036854775807)
      if h : whole.val = commonLines cfg id n then
        return ⟨[.Init_space n], .inl ⟨n, rfl, by rwa [hc] at hsec, h ▸ whole.property⟩⟩
      else failure
    else
      let pre := objectHeader cfg id sec
      let post := objectEnd cfg id
      let ls := ((← get).lines.drop pre.length).takeWhile (fun l => !l.startsWith "\t.type\t")
      let whole ← chunk (pre.length + ls.length + post.length)
      if h : whole.val = pre ++ ls ++ post then
        match hi : initializers cfg names id ls with
        | none => failure
        | some data =>
          guard (!data.isEmpty)
          if sec == ".bss" then
            guard (data.all fun d => match d with | .Init_space _ => true | _ => false)
          return ⟨data, .inr ⟨sec, ls, hsec, hc, hi, h ▸ whole.property⟩⟩
      else failure

private abbrev Global := Ident × Globdef Asm.fundef Unit

private def Located (cfg : Config) (names : Symbols) (src : List String) : Global → Prop
  | (id, .Gfun (.Internal f)) => FunctionAt cfg names src id f
  | (id, .Gvar v) => v.gvar_init ≠ [] → ObjectAt cfg names src id v.gvar_init
  | _ => True

private def readDecl (cfg : Config) (names : Symbols) (entry : Ident × Decl) :
    Reader src { d : Global // Located cfg names src d } := do
  let (id, decl) := entry
  match decl with
  | .ext ef => return ⟨(id, .Gfun (.External ef)), True.intro⟩
  | .body sg hs =>
    let f ← readFunction cfg names id sg hs
    return ⟨(id, .Gfun (.Internal f.val)), f.property⟩
  | .obj ro vol ext =>
    if ext then return ⟨(id, .Gvar ⟨(), [], ro, vol⟩), fun h => False.elim (h rfl)⟩
    let data ← storage cfg names id
    return ⟨(id, .Gvar ⟨(), data.val, ro, vol⟩), fun _ => data.property⟩

private def masks : Reader src Unit := do
  expect "\t.section\t.rodata.cst16,\"aM\",@progbits,16"
  align 16
  expect "__negd_mask:\t.quad   0x8000000000000000, 0"
  expect "__absd_mask:\t.quad   0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF"
  expect "__negs_mask:\t.long   0x80000000, 0, 0, 0"
  expect "__abss_mask:\t.long   0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF"

private def comment (start : String) : Reader src Unit := do
  let line ← pop
  guard (line.startsWith start && !line.endsWith "\\" && !line.contains "\r" && !line.contains '\x00')

def symbols (cfg : Config) (g : Guide) : Symbols :=
  g.decls.map (fun (id, _) => (cfg.atomTable id, id)) ++
    g.helpers.map (fun id => (cfg.atomTable id, id))

private def program (cfg : Config) (g : Guide) :
    Reader src { p : Asm.program // ∀ d ∈ p.prog_defs, Located cfg (symbols cfg g) src d } := do
  guard (cfg.system == "linux" && !cfg.option_g && cfg.asm_supports_cfi)
  let names := g.decls.map (fun (id, _) => (cfg.atomTable id, id))
  guard (names.all fun (s, id) => globalName s && (g.exports.contains id != cfg.atom_is_static id))
  guard (g.helpers.all fun id => cfg.atomTable id == "__compcert_va_saveregs")
  let names := symbols cfg g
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
  return ⟨⟨defs.map Subtype.val, g.exports, g.entry⟩, by
    intro d hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    exact e.property⟩

/-- Interpret x86-64 Linux text in the presence of explicit non-textual
    metadata. The input is the entire file including the last line feed. -/
def decode (cfg : Config) (g : Guide) (s : String) : Option Asm.program :=
  let src := s.splitOn "\n"
  (program cfg g { lines := src, remaining := List.suffix_refl _ }).map fun r => r.1.val

theorem decode_function {cfg : Config} {g : Guide} {s : String} {p : Asm.program}
    (h : decode cfg g s = some p) {id : Ident} {f : Asm.Function}
    (hd : (id, .Gfun (.Internal f)) ∈ p.prog_defs) :
    FunctionAt cfg (symbols cfg g) (s.splitOn "\n") id f := by
  unfold decode at h
  obtain ⟨⟨⟨q, hq⟩, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hq _ hd

theorem decode_object {cfg : Config} {g : Guide} {s : String} {p : Asm.program}
    (h : decode cfg g s = some p) {id : Ident} {v : Globvar Unit}
    (hd : (id, .Gvar v) ∈ p.prog_defs) (hne : v.gvar_init ≠ []) :
    ObjectAt cfg (symbols cfg g) (s.splitOn "\n") id v.gvar_init := by
  unfold decode at h
  obtain ⟨⟨⟨q, hq⟩, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hq _ hd hne

end ELF

export ELF (decode)

end LCC.PrintAsmProof
