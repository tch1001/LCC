/-
  LCC — Lean C Compiler
  Port of `backend/PrintAsmaux.ml` (OCaml, unverified in CompCert too):
  auxiliary functions for the assembly printers, plus the small pieces of
  `backend/Fileinfo.ml` (`.file`/`.loc` directives) and `backend/AisAnnot.ml`
  (AbsInt "ais" annotations) that the x86 printer needs.

  Sources of truth:
    /home/degen2/lcc/backend/PrintAsmaux.ml
    /home/degen2/lcc/backend/Fileinfo.ml
    /home/degen2/lcc/backend/AisAnnot.ml

  Design (no IO anywhere in the printer):
  - OCaml's `fprintf oc ...` becomes `emit : String → PM Unit`, where
    `PM := StateM PState` carries the output buffer plus every piece of
    mutable OCaml state (`next_label`, `current_function_labels`, the literal
    tables, `jumptables`, `need_masks`, `Fileinfo.filename_info`,
    `AisAnnot.ais_annot_list`).
  - Everything CompCert reads from global tables (`Camlcoq.extern_atom`,
    `C2C.atom_*`, `Clflags.option_*`, `Configuration.*`, `Version.*`) is a
    field of `Config`, with defaults matching a fresh `ccomp` invocation.
    The driver supplies the real tables later.
  - Float printing: OCaml's `%.18g` (C `printf`, exact decimal expansion with
    round-half-even) is reimplemented exactly on the Flocq representation, so
    the comments after float literals match `ccomp -S` byte for byte.
-/
import LCC.X86.Asm
import LCC.Common.Memdata
import LCC.Common.Sections
import LCC.Backend.Fileinfo

namespace LCC
namespace PrintAsmaux

/-! ### Sections (shared with `LCC.Common.Sections`)

The section types are those of the `common/Sections.ml` port; the OCaml
constructor names are unchanged, so `Section_text`, `Section_data Init`, ...
read exactly as in the printers. -/

/-- `Sections.initialized`. -/
abbrev Initialized := Sections.Initialized

/-- `Sections.section_name`. -/
abbrev SectionName := Sections.SectionName

/-! ### Printer configuration (replaces CompCert's global tables) -/

/-- `C2C.atom_literal`'s result type (`String_literal` matters for `.ascii`);
    shared with the `C2C` port in `LCC.Common.Sections`. -/
abbrev AtomLiteral := C2C.LiteralStatus

/-- The oracles the OCaml printer reads from global mutable tables.  Every
    field defaults to what a fresh `ccomp` run would answer for an atom
    that was never registered, or to the default of the corresponding
    command-line option. -/
structure Config : Type where
  /-- `Camlcoq.extern_atom`: `"$<n>"` for unregistered atoms. -/
  atomTable : Ident → String := fun id => "$" ++ toString id.toNat
  /-- `C2C.atom_is_static`. -/
  atom_is_static : Ident → Bool := fun _ => false
  /-- `C2C.atom_alignof`. -/
  atom_alignof : Ident → Option Nat := fun _ => none
  /-- `C2C.atom_location` (`Cutil.no_loc = ("", -1)` becomes `none`). -/
  atom_location : Ident → Option (String × Nat) := fun _ => none
  /-- `C2C.atom_is_iso_inline_definition`. -/
  atom_is_iso_inline_definition : Ident → Bool := fun _ => false
  /-- `C2C.atom_literal`. -/
  atom_literal : Ident → AtomLiteral := fun _ => .No_literal
  /-- `C2C.atom_sections` for a function: text, literal and jump-table
      sections.  `none` selects PrintAsm's fallback
      `(Section_text, Section_literal 0, Section_jumptable)`. -/
  fun_sections : Ident → Option (SectionName × SectionName × SectionName) :=
    fun _ => none
  /-- `C2C.atom_sections` for a variable.  `none` selects the default
      described at `PrintAsm.default_var_section` (a `Sections.for_variable`
      look-alike computed from the variable itself). -/
  var_section : Ident → Option SectionName := fun _ => none
  /-- `SelectOp.symbol_is_relocatable` (`@PLT` suffix on calls/jumps). -/
  symbol_is_relocatable : Ident → Bool := fun _ => false
  /-- `Clflags.option_g`. -/
  option_g : Bool := false
  /-- `Clflags.option_S`; enables source comments in assembly output. -/
  option_S : Bool := false
  /-- `Clflags.option_dasm`; also enables source comments. -/
  option_dasm : Bool := false
  /-- `Clflags.option_fcommon` (default `true`). -/
  option_fcommon : Bool := true
  /-- `Clflags.option_falignfunctions`. -/
  option_falignfunctions : Option Nat := none
  /-- `Configuration.asm_supports_cfi`. -/
  asm_supports_cfi : Bool := true
  /-- `Configuration.system` (controls the ELF non-executable-stack note). -/
  system : String := Configuration.system
  /-- `Version.version` (CompCert's `VERSION` file says 3.17). -/
  version : String := "3.17"
  /-- `Version.buildnr`, `Version.tag`, `Version.branch`. -/
  buildnr : String := ""
  tag : String := ""
  branch : String := ""
  /-- `Commandline.argv.(1..)`. -/
  argv : List String := []

/-! ### AisAnnot.t -/

/-- `AisAnnot.t`. -/
inductive AisAnnot : Type where
  | Label (lbl : Nat)
  | String (s : String)
  | Symbol (id : Ident)
  deriving DecidableEq, Repr

/-! ### Printer state and monad -/

/-- All mutable OCaml state of `PrintAsmaux`/`TargetPrinter`/`Fileinfo`/
    `AisAnnot`, plus the output buffer. -/
structure PState : Type where
  cfg : Config := {}
  /-- The output channel `oc`. -/
  buf : String := ""
  /-- `PrintAsmaux.next_label`. -/
  next_label : Nat := 100
  /-- `PrintAsmaux.current_function_labels` (Asm label → asm label number). -/
  current_function_labels : PTree.t Nat := PTree.empty Nat
  /-- `PrintAsmaux.jumptables`, most recent first (as in OCaml). -/
  jumptables : List (Nat × List Asm.label) := []
  /-- `PrintAsmaux.literal32_labels`, most recent first. -/
  literal32_labels : List (Int32 × Nat) := []
  /-- `PrintAsmaux.literal64_labels`, most recent first. -/
  literal64_labels : List (Int64 × Nat) := []
  /-- `PrintAsmaux.current_function_stacksize`. -/
  current_function_stacksize : Int32 := 0
  /-- `PrintAsmaux.current_function_sig`. -/
  current_function_sig : Signature := ⟨[], .Xvoid, cc_default⟩
  /-- `TargetPrinter.Target.need_masks`. -/
  need_masks : Bool := false
  /-- `Fileinfo.filename_info` (file → number), most recent first. -/
  filename_info : List (String × Nat) := []
  /-- Per-binding immutable `Printlines` cursors, aligned with
      `filename_info`. -/
  filebuf_info : List (String × Option Printlines.Filebuf) := []
  /-- Source contents supplied at the pure printer boundary.  The newest
      binding wins, as with OCaml's filename table. -/
  source_files : List (String × String) := []
  /-- `Fileinfo.last_file`, used by the Diab `.d2file` renderer. -/
  last_file : String := ""
  /-- `AisAnnot.ais_annot_list`, most recent first. -/
  ais_annot_list : List (List AisAnnot) := []

/-- The printer monad: OCaml's `out_channel` + global refs. -/
abbrev PM := StateM PState

/-- `fprintf oc "%s"`: append to the output buffer. -/
def emit (s : String) : PM Unit :=
  modify fun st => { st with buf := st.buf ++ s }

/-- Read the configuration. -/
def getCfg : PM Config := do return (← get).cfg

/-- `Camlcoq.extern_atom`. -/
def extern_atom (id : Ident) : PM String := do return (← getCfg).atomTable id

/-! ### On-the-fly label renaming -/

/-- `PrintAsmaux.new_label`. -/
def new_label : PM Nat :=
  modifyGet fun st => (st.next_label, { st with next_label := st.next_label + 1 })

/-- `PrintAsmaux.transl_label`. -/
def transl_label (lbl : Asm.label) : PM Nat := do
  match PTree.get lbl (← get).current_function_labels with
  | some l => return l
  | none =>
    let l ← new_label
    modify fun st =>
      { st with current_function_labels := PTree.set lbl l st.current_function_labels }
    return l

/-- `PrintAsmaux.elf_label`: `.L<n>`. -/
def elf_label (lbl : Nat) : String := ".L" ++ toString lbl

/-! ### Literals -/

/-- `PrintAsmaux.label_constant` for the 32-bit table. -/
def label_literal32 (bf : Int32) : PM Nat := do
  match (← get).literal32_labels.lookup bf with
  | some l => return l
  | none =>
    let l ← new_label
    modify fun st => { st with literal32_labels := (bf, l) :: st.literal32_labels }
    return l

/-- `PrintAsmaux.label_constant` for the 64-bit table. -/
def label_literal64 (n : Int64) : PM Nat := do
  match (← get).literal64_labels.lookup n with
  | some l => return l
  | none =>
    let l ← new_label
    modify fun st => { st with literal64_labels := (n, l) :: st.literal64_labels }
    return l

/-- `PrintAsmaux.iter_literal32`: literals sorted by label (ascending).
    Labels are allocated in increasing order, so reversing the
    most-recent-first list gives the sorted order. -/
def iter_literal32 (f : Int32 → Nat → PM Unit) : PM Unit := do
  for (n, lbl) in (← get).literal32_labels.reverse do f n lbl

/-- `PrintAsmaux.iter_literal64`. -/
def iter_literal64 (f : Int64 → Nat → PM Unit) : PM Unit := do
  for (n, lbl) in (← get).literal64_labels.reverse do f n lbl

/-- `PrintAsmaux.reset_literals`. -/
def reset_literals : PM Unit :=
  modify fun st => { st with literal32_labels := [], literal64_labels := [] }

/-! ### Symbol names and fun/var info -/

/-- `PrintAsmaux.elf_symbol`. -/
def elf_symbol (symb : Ident) : PM String := extern_atom symb

/-- `PrintAsmaux.elf_symbol_offset`. -/
def elf_symbol_offset (symb : Ident) (ofs : Ptrofs) : PM String := do
  let s ← elf_symbol symb
  let ofs := I64.signed ofs
  return if ofs ≠ 0 then s ++ " + " ++ toString ofs else s

/-- `PrintAsmaux.elf_print_fun_info`. -/
def elf_print_fun_info (name : Ident) : PM Unit := do
  let s ← elf_symbol name
  emit s!"\t.type\t{s}, @function\n"
  emit s!"\t.size\t{s}, . - {s}\n"

/-- `PrintAsmaux.elf_print_var_info`. -/
def elf_print_var_info (name : Ident) : PM Unit := do
  let s ← elf_symbol name
  emit s!"\t.type\t{s}, @object\n"
  emit s!"\t.size\t{s}, . - {s}\n"

/-! ### `.cfi` directives -/

/-- `PrintAsmaux.cfi_startproc`. -/
def cfi_startproc : PM Unit := do
  if (← getCfg).asm_supports_cfi then emit "\t.cfi_startproc\n"

/-- `PrintAsmaux.cfi_endproc`. -/
def cfi_endproc : PM Unit := do
  if (← getCfg).asm_supports_cfi then emit "\t.cfi_endproc\n"

/-- `PrintAsmaux.cfi_adjust`. -/
def cfi_adjust (delta : Int32) : PM Unit := do
  if (← getCfg).asm_supports_cfi then
    emit s!"\t.cfi_adjust_cfa_offset\t{I32.signed delta}\n"

/-- `PrintAsmaux.cfi_rel_offset`. -/
def cfi_rel_offset (reg : String) (ofs : Int32) : PM Unit := do
  if (← getCfg).asm_supports_cfi then
    emit s!"\t.cfi_rel_offset\t{reg}, {I32.signed ofs}\n"

/-- `PrintAsmaux.cfi_section`. -/
def cfi_section : PM Unit := do
  if (← getCfg).asm_supports_cfi then emit "\t.cfi_sections\t.debug_frame\n"

/-! ### Basic printing of numbers (OCaml `%ld`, `%Ld`, `%lx`, `%Lx`, `%lu`, `%Lu`) -/

/-- `PrintAsmaux.coqint`: `%ld` of `camlint_of_coqint n` (signed). -/
def coqint (n : Int32) : String := toString (I32.signed n)

/-- `PrintAsmaux.coqint64`: `%Ld` (signed). -/
def coqint64 (n : Int64) : String := toString (I64.signed n)

/-- `PrintAsmaux.ptrofs`: `%Ld` of `camlint64_of_ptrofs n`. -/
def ptrofs (n : Ptrofs) : String := toString (I64.signed n)

/-- OCaml `%lu`: unsigned decimal of an `int32`. -/
def uint32_dec (n : Int32) : String := toString n.toNat

/-- OCaml `%Lu`: unsigned decimal of an `int64`. -/
def uint64_dec (n : Int64) : String := toString n.toNat

/-- OCaml `%lx`: lowercase hex of an `int32` (no `0x`). -/
def hex32 (n : Int32) : String := String.ofList (Nat.toDigits 16 n.toNat)

/-- OCaml `%Lx`: lowercase hex of an `int64` (no `0x`). -/
def hex64 (n : Int64) : String := String.ofList (Nat.toDigits 16 n.toNat)

/-! ### Exact `%.<p>g` float formatting (OCaml `Printf`, i.e. C `printf`)

`camlfloat_of_coqfloat n` is exact, and glibc's `printf("%.18g")` prints the
exactly rounded (round-half-even) 18-significant-digit decimal of the binary
value.  We reproduce that on the Flocq representation `(-1)^s * m * 2^e`. -/

namespace FloatFormat

/-- Digits (most significant first, no leading zero) and the decimal
    exponent `X` of `m * 2^e` (`m > 0`), i.e. value = `d₀.d₁d₂… × 10^X`. -/
def digitsOf (m : Nat) (e : Int) : List Nat × Int :=
  if e ≥ 0 then
    let n := m * 2 ^ e.toNat
    let ds := Nat.toDigits 10 n |>.map fun c => c.toNat - '0'.toNat
    (ds, (ds.length : Int) - 1)
  else
    let k := (-e).toNat
    let n := m * 5 ^ k
    let ds := Nat.toDigits 10 n |>.map fun c => c.toNat - '0'.toNat
    (ds, (ds.length : Int) - 1 - k)

/-- Round a digit list to `p` significant digits, half to even on the exact
    tail.  Returns the kept digits (at most `p`) and the possibly bumped
    exponent. -/
def roundTo (p : Nat) (ds : List Nat) (x : Int) : List Nat × Int :=
  if ds.length ≤ p then (ds, x) else
  let keep := ds.take p
  let rest := ds.drop p
  let up :=
    match rest with
    | [] => false
    | r0 :: rs =>
      if r0 > 5 then true
      else if r0 < 5 then false
      else if rs.any (· ≠ 0) then true
      else (keep.getLast? |>.getD 0) % 2 = 1
  if !up then (keep, x) else
  let n := keep.foldl (fun acc d => acc * 10 + d) 0 + 1
  let ds' := Nat.toDigits 10 n |>.map fun c => c.toNat - '0'.toNat
  if ds'.length > p then (ds'.take p, x + 1) else (ds', x)

/-- Strip trailing zeros (keep at least one digit). -/
def stripZeros (ds : List Nat) : List Nat :=
  match ds.reverse.dropWhile (· = 0) with
  | [] => [0]
  | l => l.reverse

def digitsToString (ds : List Nat) : String :=
  String.ofList (ds.map fun d => Char.ofNat (d + '0'.toNat))

/-- C `%.<p>g` for a nonzero finite value `(-1)^neg * m * 2^e`. -/
def formatG (p : Nat) (neg : Bool) (m : Nat) (e : Int) : String :=
  let p := if p = 0 then 1 else p
  let (ds, x) := digitsOf m e
  let (ds, x) := roundTo p ds x
  let ds := stripZeros ds
  let sign := if neg then "-" else ""
  if (p : Int) > x ∧ x ≥ -4 then
    -- fixed notation
    if x ≥ 0 then
      let ipLen := x.toNat + 1
      let ip := ds.take ipLen ++ List.replicate (ipLen - ds.length) 0
      let fp := ds.drop ipLen
      sign ++ digitsToString ip ++ (if fp.isEmpty then "" else "." ++ digitsToString fp)
    else
      sign ++ "0." ++ String.ofList (List.replicate ((-x).toNat - 1) '0') ++ digitsToString ds
  else
    -- exponential notation
    let d0 := ds.take 1
    let fp := ds.drop 1
    let ex := x.natAbs
    let exs := if ex < 10 then "0" ++ toString ex else toString ex
    sign ++ digitsToString d0 ++ (if fp.isEmpty then "" else "." ++ digitsToString fp)
      ++ "e" ++ (if x < 0 then "-" else "+") ++ exs

/-- C `%.<p>g` of a Flocq binary float (any precision/emax). -/
def formatBinary (p : Nat) {prec emax : Nat} (f : Flocq.BinaryFloat prec emax) : String :=
  match f with
  | .B754_zero s => if s then "-0" else "0"
  | .B754_infinity s => if s then "-inf" else "inf"
  | .B754_nan s _ _ => if s then "-nan" else "nan"
  | .B754_finite s m e _ => formatG p s m.toNat e

/-- OCaml `%F` post-processing (`CamlinternalFormat.add_dot_if_needed` and
    `caml_special_val`): make the `%g` output a valid OCaml float lexeme. -/
def ocamlFloatLexem {prec emax : Nat} (f : Flocq.BinaryFloat prec emax) (s : String) : String :=
  match f with
  | .B754_nan _ _ _ => "nan"
  | .B754_infinity sg => if sg then "neg_infinity" else "infinity"
  | _ =>
    if s.any (fun c => c = '.' || c = 'e' || c = 'E') then s else s ++ "."

end FloatFormat

/-- `sprintf "%.18g" (camlfloat_of_coqfloat n)`. -/
def float_g18 (n : Float) : String := FloatFormat.formatBinary 18 n

/-- `sprintf "%.18g" (camlfloat_of_coqfloat32 n)`. -/
def single_g18 (n : Float32') : String := FloatFormat.formatBinary 18 n

/-- `sprintf "%.15F" (camlfloat_of_coqfloat n)` (used by PrintOp). -/
def float_F15 (n : Float) : String :=
  FloatFormat.ocamlFloatLexem n (FloatFormat.formatBinary 15 n)

/-- `sprintf "%.15F" (camlfloat_of_coqfloat32 n)` (used by PrintOp). -/
def single_F15 (n : Float32') : String :=
  FloatFormat.ocamlFloatLexem n (FloatFormat.formatBinary 15 n)

/-! ### Programmer-supplied annotations (`__builtin_annot`) -/

/-- `PrintAsmaux.annot_arg`. -/
def annot_arg (preg_string : Asm.preg → String) (sp_reg_name : String)
    (atom : Ident → String) : BuiltinArg Asm.preg → String
  | .BA x => preg_string x
  | .BA_int n => coqint n
  | .BA_long n => coqint64 n
  | .BA_float n => float_g18 n
  | .BA_single n => single_g18 n
  | .BA_loadstack chunk ofs =>
    s!"mem({sp_reg_name} + {I32.signed (BitVec.setWidth 32 ofs)}, {size_chunk chunk})"
  | .BA_addrstack ofs =>
    s!"({sp_reg_name} + {I32.signed (BitVec.setWidth 32 ofs)})"
  | .BA_loadglobal chunk id ofs =>
    s!"mem(\"{atom id}\" + {I32.signed (BitVec.setWidth 32 ofs)}, {size_chunk chunk})"
  | .BA_addrglobal id ofs =>
    s!"(\"{atom id}\" + {I32.signed (BitVec.setWidth 32 ofs)})"
  | .BA_splitlong hi lo =>
    s!"({annot_arg preg_string sp_reg_name atom hi} * 0x100000000 + {annot_arg preg_string sp_reg_name atom lo})"
  | .BA_addptr a1 a2 =>
    s!"({annot_arg preg_string sp_reg_name atom a1} + {annot_arg preg_string sp_reg_name atom a2})"

/-- Split a template on `Str.regexp "%%\\|%[1-9][0-9]*"` (`Str.full_split`):
    `Sum.inl` = `Str.Text`, `Sum.inr` = `Str.Delim`. -/
def split_annot_params (s : String) : List (Sum String String) :=
  let rec go (fuel : Nat) (cs : List Char) (text : List Char)
      (acc : List (Sum String String)) : List (Sum String String) :=
    let flush := if text.isEmpty then acc else .inl (String.ofList text.reverse) :: acc
    match fuel with
    | 0 => flush.reverse
    | fuel + 1 =>
      match cs with
      | [] => flush.reverse
      | '%' :: '%' :: rest => go fuel rest [] (.inr "%%" :: flush)
      | '%' :: c :: rest =>
        if '1' ≤ c ∧ c ≤ '9' then
          let digits := (c :: rest).takeWhile Char.isDigit
          let rest' := (c :: rest).dropWhile Char.isDigit
          go fuel rest' [] (.inr (String.ofList ('%' :: digits)) :: flush)
        else go fuel (c :: rest) ('%' :: text) acc
      | c :: rest => go fuel rest (c :: text) acc
  go (s.toList.length + 1) s.toList [] []

/-- `PrintAsmaux.annot_text`. -/
def annot_text (preg_string : Asm.preg → String) (sp_reg_name : String)
    (atom : Ident → String) (txt : String) (args : List (BuiltinArg Asm.preg)) : String :=
  let fragment : Sum String String → String
    | .inl s => s
    | .inr "%%" => "%"
    | .inr s =>
      let n := (s.drop 1).toNat?.getD 0
      match args[n - 1]? with
      | some a => annot_arg preg_string sp_reg_name atom a
      | none => s!"<bad parameter {s}>"
  String.join ((split_annot_params txt).map fragment)

/-! ### Printing of `EF_debug` info -/

/-- Match `Str.regexp "#line:\\(.*\\):\\([1-9][0-9]*\\)$"`: file and line. -/
def match_file_line (txt : String) : Option (String × Nat) :=
  if !txt.startsWith "#line:" then none else
  let body := (txt.drop 6).toString
  let cs := body.toList
  -- `.*` is greedy, so the line number is the suffix after the LAST colon
  let revcs := cs.reverse
  let numRev := revcs.takeWhile Char.isDigit
  match revcs.drop numRev.length with
  | ':' :: fileRev =>
    let num := numRev.reverse
    match num with
    | [] => none
    | d :: _ =>
      if d = '0' then none
      else some (String.ofList fileRev.reverse, (String.ofList num).toNat?.getD 0)
  | _ => none

/-- `PrintAsmaux.print_debug_info`. -/
def print_debug_info (comment : String) (print_line : String → Nat → PM Unit)
    (preg_string : Asm.preg → String) (sp_name : String)
    (kind : Nat) (txt : String) (args : List (BuiltinArg Asm.preg)) : PM Unit := do
  let atom := (← getCfg).atomTable
  let print_debug_args : PM Unit := do
    for a in args do emit (" " ++ annot_arg preg_string sp_name atom a)
  match kind with
  | 1 =>  -- line number
    match match_file_line txt with
    | some (file, line) => print_line file line
    | none => pure ()
  | 2 => pure ()  -- assignment to local variable, not useful
  | 3 =>  -- beginning of live range for local variable
    emit s!"{comment} debug: start live range {txt} ="; print_debug_args; emit "\n"
  | 4 =>  -- end of live range for local variable
    emit s!"{comment} debug: end live range {txt}\n"
  | 5 =>  -- local variable preallocated in stack
    emit s!"{comment} debug: {txt} resides at"; print_debug_args; emit "\n"
  | 6 =>  -- scope annotations
    emit s!"{comment} debug: current scopes"; print_debug_args; emit "\n"
  | _ => pure ()

/-! ### Inline assembly -/

/-- `PrintAsmaux.print_asm_argument`.  `none` stands for OCaml's
    `failwith "bad asm argument"`, caught by the caller. -/
def print_asm_argument (print_preg : Typ → Asm.preg → String) (modifier : String)
    (typ : Typ) : BuiltinArg Asm.preg → Option String
  | .BA r => some (print_preg typ r)
  | .BA_splitlong (.BA hi) (.BA lo) =>
    match modifier with
    | "R" => some (print_preg .Tint hi)
    | "Q" => some (print_preg .Tint lo)
    | _ => some (print_preg .Tint hi ++ ":" ++ print_preg .Tint lo)
  | _ => none

/-- `PrintAsmaux.builtin_arg_of_res` (`assert false` → `none`). -/
def builtin_arg_of_res : BuiltinRes Asm.preg → Option (BuiltinArg Asm.preg)
  | .BR r => some (.BA r)
  | .BR_splitlong (.BR hi) (.BR lo) => some (.BA_splitlong (.BA hi) (.BA lo))
  | _ => none

/-- Split on `Str.regexp "%%\\|%[QR]?[0-9]+"`. -/
def split_asm_params (s : String) : List (Sum String String) :=
  let rec go (fuel : Nat) (cs : List Char) (text : List Char)
      (acc : List (Sum String String)) : List (Sum String String) :=
    let flush := if text.isEmpty then acc else .inl (String.ofList text.reverse) :: acc
    match fuel with
    | 0 => flush.reverse
    | fuel + 1 =>
      match cs with
      | [] => flush.reverse
      | '%' :: '%' :: rest => go fuel rest [] (.inr "%%" :: flush)
      | '%' :: rest =>
        let (modif, rest1) :=
          match rest with
          | 'Q' :: r => (['Q'], r)
          | 'R' :: r => (['R'], r)
          | r => ([], r)
        let digits := rest1.takeWhile Char.isDigit
        if digits.isEmpty then go fuel rest ('%' :: text) acc
        else
          go fuel (rest1.dropWhile Char.isDigit) []
            (.inr (String.ofList ('%' :: modif ++ digits)) :: flush)
      | c :: rest => go fuel rest (c :: text) acc
  go (s.toList.length + 1) s.toList [] []

/-- `PrintAsmaux.print_inline_asm`. -/
def print_inline_asm (print_preg : Typ → Asm.preg → String) (txt : String)
    (sg : Signature) (args : List (BuiltinArg Asm.preg)) (res : BuiltinRes Asm.preg) :
    PM Unit := do
  let (operands, ty_operands) :=
    match sg.sig_res with
    | .Xvoid => (args, proj_sig_args sg)
    | tres =>
      match builtin_arg_of_res res with
      | some a => (a :: args, proj_xtype tres :: proj_sig_args sg)
      | none => (args, proj_sig_args sg)  -- OCaml: assert false
  for frag in split_asm_params txt do
    match frag with
    | .inl s => emit s
    | .inr "%%" => emit "%"
    | .inr s =>
      let body := (s.drop 1).toString
      let (modifier, numStr) :=
        if body.startsWith "Q" ∨ body.startsWith "R" then
          ((body.take 1).toString, (body.drop 1).toString)
        else ("", body)
      let number := numStr.toNat?.getD 0
      match ty_operands[number]?, operands[number]? with
      | some ty, some op =>
        match print_asm_argument print_preg modifier ty op with
        | some out => emit out
        | none => emit s!"<bad parameter {s}>"
      | _, _ => emit s!"<bad parameter {s}>"
  emit "\n"

/-! ### Quoting -/

/-- Three-digit octal, as `Printf "\\%03o"`. -/
def octal3 (n : Nat) : String :=
  let ds := Nat.toDigits 8 n
  String.ofList (List.replicate (3 - ds.length) '0' ++ ds)

/-- `PrintAsmaux.quote_string`: C string literal syntax, enclosed in double
    quotes; `"` and `\` are backslash-escaped, newline/tab as `\n`/`\t`, other
    control characters octal-encoded. -/
def quote_string (s : String) : String :=
  let body := s.foldl (fun (b : String) (c : Char) =>
    if c = '"' ∨ c = '\\' then b ++ "\\" ++ c.toString
    else if c = '\n' then b ++ "\\n"
    else if c = '\t' then b ++ "\\t"
    else if c.toNat < 0x20 then b ++ "\\" ++ octal3 c.toNat
    else b ++ c.toString) ""
  "\"" ++ body ++ "\""

/-- `PrintAsmaux.string_exists`. -/
def string_exists (p : Char → Bool) (s : String) : Bool := s.any p

/-- `PrintAsmaux.quote_argument`. -/
def quote_argument (s : String) : String :=
  if string_exists (fun c => c.toNat < 0x20 ∨ c = ' ' ∨ c = '"') s
  then quote_string s else s

/-- `PrintAsmaux.print_version_and_options`. -/
def print_version_and_options (comment : String) : PM Unit := do
  let cfg ← getCfg
  let version_string :=
    if cfg.buildnr ≠ "" ∧ cfg.tag ≠ "" ∧ cfg.branch ≠ "" then
      s!"Release: {cfg.version}, Build: {cfg.buildnr}, Tag: {cfg.tag}, Branch: {cfg.branch}"
    else cfg.version
  emit s!"{comment} File generated by CompCert {version_string}\n"
  emit s!"{comment} Command line:"
  for a in cfg.argv do emit (" " ++ quote_argument a)
  emit "\n"

/-! ### Section names -/

/-- `PrintAsmaux.variable_section`. -/
def variable_section (sec : String) (bss : Option String := none)
    (reloc : Option String := none) (common : Bool) : Initialized → String
  | .Uninit => if common then "COMM" else bss.getD sec
  | .Init => sec
  | .Init_reloc => reloc.getD sec

/-- `PrintAsmaux.elf_mergeable_literal_section` (`assert false` for other
    sizes: fall back to `sec`). -/
def elf_mergeable_literal_section (sz : Nat) (sec : String) : String :=
  match sz with
  | 0 => sec
  | 4 | 8 | 16 => s!"{sec}.cst{sz},\"aM\",@progbits,{sz}"
  | _ => sec

/-- `PrintAsmaux.elf_mergeable_string_section`. -/
def elf_mergeable_string_section (sz : Nat) (sec : String) : String :=
  match sz with
  | 0 => sec
  | 1 | 2 | 4 => s!"{sec}.str{sz}.{sz},\"aMS\",@progbits,{sz}"
  | _ => sec

/-- `PrintAsmaux.print_nonexec_stack_note`: emit the ELF stack marker only
    for the two systems selected by the OCaml implementation. -/
def print_nonexec_stack_note : PM Unit := do
  match (← getCfg).system with
  | "linux" | "bsd" => emit "\n\t.section .note.GNU-stack,\"\",%progbits\n"
  | _ => pure ()

private def render_nonexec_stack_note (system : String) : String :=
  let (_, st) := print_nonexec_stack_note { cfg := { system := system } }
  st.buf

#guard render_nonexec_stack_note "linux" =
  "\n\t.section .note.GNU-stack,\"\",%progbits\n"
#guard render_nonexec_stack_note "bsd" =
  "\n\t.section .note.GNU-stack,\"\",%progbits\n"
#guard render_nonexec_stack_note "macos" = ""
#guard render_nonexec_stack_note "cygwin" = ""

/-! ### Fileinfo (`backend/Fileinfo.ml`) -/

/-- View the Fileinfo-owned portion of the printer state through the shared
    immutable implementation in `LCC.Backend.Fileinfo`. -/
private def toFileinfoState (st : PState) : Fileinfo.State :=
  { filename_info := st.filename_info
    filebuf_info := st.filebuf_info
    source_files := st.source_files
    last_file := st.last_file
    config :=
      { option_g := st.cfg.option_g
        option_S := st.cfg.option_S
        option_dasm := st.cfg.option_dasm } }

/-- Replace only the Fileinfo-owned portion of `PState`. -/
private def ofFileinfoState (st : PState) (fileinfo : Fileinfo.State) : PState :=
  { st with
    filename_info := fileinfo.filename_info
    filebuf_info := fileinfo.filebuf_info
    source_files := fileinfo.source_files
    last_file := fileinfo.last_file }

/-- `Fileinfo.reset_filenames`. -/
def reset_filenames : PM Unit :=
  modify fun st => ofFileinfoState st (Fileinfo.reset_filenames (toFileinfoState st))

/-- `Fileinfo.close_filenames`.  Immutable buffers are closed by dropping all
    cursors, while caller-supplied source contents remain available. -/
def close_filenames : PM Unit :=
  modify fun st => ofFileinfoState st (Fileinfo.close_filenames (toFileinfoState st))

/-- `Fileinfo.enter_filename`. -/
def enter_filename (f : String) : PM Nat :=
  modifyGet fun st =>
    let (fileinfo, num) := Fileinfo.enter_filename (toFileinfoState st) f
    (num, ofFileinfoState st fileinfo)

/-- `Fileinfo.print_file`: emit the `.file` directive on first use. -/
def print_file (file : String) : PM Nat :=
  modifyGet fun st =>
    let rendered := Fileinfo.print_file (toFileinfoState st) file
    (rendered.number,
      { ofFileinfoState st rendered.state with buf := st.buf ++ rendered.text })

/-- `Fileinfo.print_file_line`: emit GNU directives followed by the requested
    source line when `option_S` or `option_dasm` opened a supplied source. -/
def print_file_line (pref : String) (file : String) (line : Nat) : PM Unit :=
  modify fun st =>
    let rendered := Fileinfo.print_file_line (toFileinfoState st) pref file line
    { ofFileinfoState st rendered.state with buf := st.buf ++ rendered.text }

/-- `Fileinfo.print_file_line_d2`: emit Diab C 5 DWARF2-style directives.

As in the OCaml implementation, a new file is registered without emitting a
GNU `.file` directive, `.d2file` is emitted only when the source file changes,
and `.d2line` is emitted for every enabled non-empty source location. -/
def print_file_line_d2 (pref : String) (file : String) (line : Nat) : PM Unit :=
  modify fun st =>
    let rendered := Fileinfo.print_file_line_d2 (toFileinfoState st) pref file line
    { ofFileinfoState st rendered.state with buf := st.buf ++ rendered.text }

/-! Focused guards for the explicit Fileinfo boundary. -/

#guard
  let action : PM Unit := do
    print_file_line "# " "main.c" 2
    print_file_line "# " "main.c" 1
  let (_, st) := action
    { cfg := { option_g := true, option_S := true }
      source_files := [("main.c", "one\r\ntwo\n")] }
  st.buf =
    "\t.file\t1 \"main.c\"\n\t.loc\t1 2\n# two\n\t.loc\t1 1\n# one \n"

#guard
  let action : PM Unit := do
    print_file_line_d2 "; " "main.c" 1
    print_file_line_d2 "; " "main.c" 1
  let (_, st) := action
    { cfg := { option_g := true, option_dasm := true }
      source_files := [("main.c", "return;\n")] }
  st.buf =
    "\t.d2file\t\"main.c\"\n\t.d2line\t1\n; return;\n\t.d2line\t1\n; return;\n"

#guard
  let action : PM Nat := do
    let _ ← enter_filename "same.c"
    modify fun st => { st with source_files := [] }
    let number ← enter_filename "same.c"
    print_file_line "# " "same.c" 1
    return number
  let (number, st) := action
    { cfg := { option_g := true, option_S := true }
      source_files := [("same.c", "shadowed\n")] }
  number = 2 ∧ st.buf = "\t.loc\t2 1\n"

#guard
  let action : PM Nat := do
    let _ ← enter_filename "main.c"
    reset_filenames
    let number ← enter_filename "main.c"
    close_filenames
    return number
  let (number, st) := action
    { cfg := { option_g := true, option_S := true }
      source_files := [("main.c", "line\n")] }
  number = 1 ∧ st.filename_info = [] ∧ st.filebuf_info = [] ∧ st.last_file = "" ∧
    st.source_files = [("main.c", "line\n")]

#guard
  let (_, st) := print_file_line "# " "main.c" 4
    { cfg := { option_g := true, option_S := true }
      source_files := [("main.c", "one\ntwo\n")] }
  st.buf = "\t.file\t1 \"main.c\"\n\t.loc\t1 4\n" ∧
    st.filebuf_info.head?.bind (fun (file, cursor) =>
      cursor.map fun buf => (file, buf.offset, buf.lineno)) =
        some ("main.c", 0, 1)

/-! ### AisAnnot (`backend/AisAnnot.ml`) -/

namespace AisAnnot

/-- `AisAnnot.offset`. -/
def offset (ofs : Ptrofs) : _root_.String :=
  let o := I32.signed (BitVec.setWidth 32 ofs)
  if o = 0 then "" else s!" + {o}"

/-- `AisAnnot.size_chunk`. -/
def size_chunk_str (c : MemoryChunk) : _root_.String := toString (size_chunk c)

/-- `AisAnnot.addr_global`. -/
def addr_global (id : Ident) (ofs : Ptrofs) : List AisAnnot :=
  [.String "(", .Symbol id, .String s!"{offset ofs})"]

/-- `AisAnnot.warn_lval_arg`: `true` iff the argument is a bad l-value
    parameter (OCaml raises `Bad_parameter`). -/
def bad_lval_arg : BuiltinArg Asm.preg → Bool
  | .BA_int _ | .BA_long _ | .BA_addrstack _ | .BA_addrglobal _ _
  | .BA_splitlong _ _ | .BA_addptr _ _ => true
  | _ => false

/-- `AisAnnot.ais_expr_arg`. -/
def ais_expr_arg (preg_string : Asm.preg → _root_.String) (sp_reg_name : _root_.String) :
    BuiltinArg Asm.preg → List AisAnnot :=
  let preg (r : Asm.preg) := s!"reg(\"{preg_string r}\")"
  let sp := s!"reg(\"{sp_reg_name}\")"
  let simple (s : _root_.String) : List AisAnnot := [.String s]
  let combine (mid : _root_.String) (a1 a2 : List AisAnnot) : List AisAnnot :=
    simple "(" ++ a1 ++ simple mid ++ a2 ++ simple ")"
  let rec ais_arg : BuiltinArg Asm.preg → List AisAnnot
    | .BA x => simple (preg x)
    | .BA_int n => simple (coqint n)
    | .BA_long n => simple (coqint64 n)
    | .BA_float _ | .BA_single _ => []  -- OCaml: assert false
    | .BA_loadstack chunk ofs =>
      simple s!"mem({sp}{offset ofs}, {size_chunk_str chunk})"
    | .BA_addrstack ofs => simple s!"({sp}{offset ofs})"
    | .BA_loadglobal chunk id ofs =>
      [.String "mem(", .Symbol id, .String s!"{offset ofs}, {size_chunk_str chunk})"]
    | .BA_addrglobal id ofs => addr_global id ofs
    | .BA_splitlong hi lo =>
      combine " + " (combine " * " (ais_arg hi) (simple "0x100000000")) (ais_arg lo)
    | .BA_addptr a1 a2 => combine " + " (ais_arg a1) (ais_arg a2)
  ais_arg

/-- Split on `Str.regexp "%%\\|%[el][0-9]+\\|%here\\|\007"`. -/
def split_ais_params (s : _root_.String) : List (Sum _root_.String _root_.String) :=
  let rec go (fuel : Nat) (cs : List Char) (text : List Char)
      (acc : List (Sum _root_.String _root_.String)) : List (Sum _root_.String _root_.String) :=
    let flush := if text.isEmpty then acc else .inl (String.ofList text.reverse) :: acc
    match fuel with
    | 0 => flush.reverse
    | fuel + 1 =>
      match cs with
      | [] => flush.reverse
      | '%' :: '%' :: rest => go fuel rest [] (.inr "%%" :: flush)
      | '%' :: 'h' :: 'e' :: 'r' :: 'e' :: rest => go fuel rest [] (.inr "%here" :: flush)
      | '%' :: t :: rest =>
        if (t = 'e' ∨ t = 'l') ∧ !(rest.takeWhile Char.isDigit).isEmpty then
          let digits := rest.takeWhile Char.isDigit
          go fuel (rest.dropWhile Char.isDigit) []
            (.inr (String.ofList ('%' :: t :: digits)) :: flush)
        else go fuel (t :: rest) ('%' :: text) acc
      | '\x07' :: rest => go fuel rest [] (.inr "\x07" :: flush)
      | c :: rest => go fuel rest (c :: text) acc
  go (s.toList.length + 1) s.toList [] []

/-- The inner `merge` of `AisAnnot.ais_annot_txt`: concatenate adjacent
    `String` fragments, accumulating in reverse order. -/
def merge (acc : List AisAnnot) : List AisAnnot → List AisAnnot
  | [] => acc
  | .String s1 :: .String s2 :: rest => merge acc (.String (s1 ++ s2) :: rest)
  | x :: rest => merge (x :: acc) rest
termination_by l => l.length

/-- `AisAnnot.ais_annot_txt` (without the diagnostics: a bad parameter
    yields `[]`, exactly as the OCaml `Bad_parameter` handler does). -/
def ais_annot_txt (lbl : Nat) (preg_string : Asm.preg → _root_.String) (sp_reg_name : _root_.String)
    (txt : _root_.String) (args : List (BuiltinArg Asm.preg)) : List AisAnnot :=
  let fragment : Sum _root_.String _root_.String → Option (List AisAnnot)
    | .inr "%here" => some [.Label lbl]
    | .inl s => some [.String s]
    | .inr "%%" => some [.String "%"]
    | .inr "\x07" => some [.String "\x07\x00"]
    | .inr s =>
      let typ := ((s.drop 1).take 1).toString
      let n := (s.drop 2).toNat?.getD 0
      match args[n - 1]? with
      | none => none  -- List.nth failure (uncaught in OCaml); treat as bad parameter
      | some arg =>
        if typ = "l" ∧ bad_lval_arg arg then none
        else some (ais_expr_arg preg_string sp_reg_name arg)
  let frags := (split_ais_params txt).map fragment
  let annot : List AisAnnot :=
    if frags.any Option.isNone then [] else frags.flatMap (·.getD [])
  let rev_annot : List AisAnnot :=
    match merge [] annot with
    | [] => []
    | .String s :: rest => AisAnnot.String (s ++ "\n") :: rest
    | rest => AisAnnot.String "\n" :: rest
  rev_annot.reverse

/-- `AisAnnot.add_ais_annot`. -/
def add_ais_annot (lbl : Nat) (preg_string : Asm.preg → _root_.String) (sp_reg_name : _root_.String)
    (txt : _root_.String) (args : List (BuiltinArg Asm.preg)) : PM Unit := do
  let annot := ais_annot_txt lbl preg_string sp_reg_name txt args
  if annot ≠ [] then
    modify fun st => { st with ais_annot_list := annot :: st.ais_annot_list }

/-- `AisAnnot.get_ais_annots`. -/
def get_ais_annots : PM (List (List AisAnnot)) :=
  modifyGet fun st => (st.ais_annot_list.reverse, { st with ais_annot_list := [] })

end AisAnnot

/-! ### `PrintAST.name_of_type` (needed by PrintOp) -/

/-- `PrintAST.name_of_type`. -/
def name_of_type : Typ → String
  | .Tint => "int"
  | .Tfloat => "float"
  | .Tlong => "long"
  | .Tsingle => "single"
  | .Tany32 => "any32"
  | .Tany64 => "any64"

end PrintAsmaux
end LCC
