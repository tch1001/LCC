/-
  LCC — Lean C Compiler
  Port of CompCert `backend/PrintAsm.ml` / `.mli`.

  The OCaml printer writes to an out_channel and consults several process
  global tables.  This port uses the explicit `PrintAsmaux.PM` state and the
  x86 ELF target printer, so rendering is deterministic and the caller owns
  the final string/IO boundary.
-/
import LCC.Backend.PrintAsmaux
import LCC.Cfrontend.PrintCsyntax
import LCC.X86.TargetPrinter

namespace LCC
namespace PrintAsm

open Asm
open Sections
open PrintAsmaux

/-! ## Constants and sections -/

private def splitlong (b : Int64) : Int64 × Int64 :=
  let value := I64.unsigned b
  let low := I64.repr (value % 4294967296)
  let high := I64.repr (value / 4294967296)
  if Archi.big_endian then (high, low) else (low, high)

private def function_sections (cfg : PrintAsmaux.Config) (name : Ident) :
    Sections.SectionName × Sections.SectionName × Sections.SectionName :=
  cfg.fun_sections name |>.getD
    (.Section_text, .Section_literal 0, .Section_jumptable)

private def emit_constants (literalSection : Sections.SectionName) : PM Unit := do
  let st ← get
  if !st.literal64_labels.isEmpty then
    TargetPrinter.«section» (Sections.with_size 8 literalSection)
    TargetPrinter.print_align 8
    for (n, lbl) in st.literal64_labels.reverse do
      let (hi, lo) := splitlong n
      emit s!"{TargetPrinter.label lbl}:\t.long\t0x{hex64 hi}, 0x{hex64 lo}\n"
  if !st.literal32_labels.isEmpty then
    TargetPrinter.«section» (Sections.with_size 4 literalSection)
    TargetPrinter.print_align 4
    for (n, lbl) in st.literal32_labels.reverse do
      emit s!"{TargetPrinter.label lbl}:\t.long\t0x{hex32 n}\n"
  reset_literals

private def print_location (loc : Option (String × Nat)) : PM Unit := do
  match loc with
  | some (file, line) => TargetPrinter.print_file_line file line
  | none => pure ()

/-! ## Functions and initializers -/

private def print_function (name : Ident) (fn : Asm.function) : PM Unit := do
  modify fun st => { st with current_function_labels := PTree.empty Nat }
  let (textSection, literalSection, jumpSection) := function_sections (← getCfg) name
  TargetPrinter.«section» textSection
  let alignment := (← getCfg).option_falignfunctions.getD TargetPrinter.default_falignment
  TargetPrinter.print_align alignment
  if !(← getCfg).atom_is_static name then
    emit s!"\t.globl\t{← TargetPrinter.symbol name}\n"
  TargetPrinter.print_optional_fun_info
  let debug := (← getCfg).option_g
  let (start, finish) ←
    if debug then
      let s ← new_label
      let e ← new_label
      pure (some s, some e)
    else
      pure (none, none)
  match start with
  | some label => emit s!"{TargetPrinter.label label}:\n"
  | none => pure ()
  emit s!"{← TargetPrinter.symbol name}:\n"
  print_location ((← getCfg).atom_location name)
  cfi_startproc
  TargetPrinter.print_instructions fn
  cfi_endproc
  match finish with
  | some label => emit s!"{TargetPrinter.label label}:\n"
  | none => pure ()
  TargetPrinter.print_fun_info name
  emit_constants literalSection
  TargetPrinter.print_jumptable jumpSection

private def print_init : InitData → PM Unit
  | .Init_int8 n => emit s!"\t.byte\t{coqint n}\n"
  | .Init_int16 n => emit s!"\t.short\t{coqint n}\n"
  | .Init_int32 n => emit s!"\t.long\t{coqint n}\n"
  | .Init_int64 n =>
      let (hi, lo) := splitlong n
      emit s!"\t.long\t0x{hex64 hi}, 0x{hex64 lo}\n"
  | .Init_float32 n =>
      emit s!"\t.long\t0x{hex32 (Float32'.to_bits n)} {TargetPrinter.comment} {single_g18 n}\n"
  | .Init_float64 n =>
      let (hi, lo) := splitlong (Float.to_bits n)
      emit s!"\t.long\t0x{hex64 hi}, 0x{hex64 lo} {TargetPrinter.comment} {float_g18 n}\n"
  | .Init_space n =>
      if n > 0 then emit s!"\t.space\t{n}\n" else pure ()
  | .Init_addrof symb ofs => do
      let value ← elf_symbol_offset symb ofs
      emit s!"\t{TargetPrinter.address}\t{value}\n"

private def print_init_data (name : Ident) (data : List InitData) : PM Unit := do
  if ((← getCfg).atom_literal name = .String_literal) then
    match PrintCsyntax.string_of_init data with
    | some text => emit s!"\t.ascii\t\"{text}\"\n"
    | none => for init in data do print_init init
  else
    for init in data do print_init init

private def print_var (name : Ident) (v : Globvar Unit) : PM Unit := do
  if v.gvar_init.isEmpty then
    pure ()
  else
    let sec := (← getCfg).var_section name |>.getD (.Section_data .Init)
    let align := (← getCfg).atom_alignof name |>.getD 8
    let nameSec ← TargetPrinter.name_of_section sec
    if nameSec = "COMM" then
      match v.gvar_init with
      | [.Init_space size] => TargetPrinter.print_comm_symb size name align
      | _ => TargetPrinter.assert_false "COMM variable without a single Init_space"
    else
      emit s!"{nameSec}\n"
      TargetPrinter.print_align align
      if !(← getCfg).atom_is_static name then
        emit s!"\t.globl\t{← TargetPrinter.symbol name}\n"
      emit s!"{← TargetPrinter.symbol name}:\n"
      print_init_data name v.gvar_init
      TargetPrinter.print_var_info name

private def print_globdef (entry : Ident × Globdef Asm.fundef Unit) : PM Unit := do
  let (name, definition) := entry
  match definition with
  | .Gfun (.Internal fn) =>
      if !(← getCfg).atom_is_iso_inline_definition name then
        print_function name fn
  | .Gfun (.External _) => pure ()
  | .Gvar v => print_var name v

/-! ## AIS annotation section -/

private def print_ais_annotations : PM Unit := do
  let annots ← PrintAsmaux.AisAnnot.get_ais_annots
  if annots != [] then
    TargetPrinter.«section» .Section_ais_annotation
    for annot in annots do
      for part in annot do
        match part with
        | .Label lbl =>
            emit s!"\t.byte 7,{if Archi.ptr64 then 8 else 4}\n"
            emit s!"\t{TargetPrinter.address} {TargetPrinter.label lbl}\n"
        | .Symbol symb =>
            emit s!"\t.byte 7,{if Archi.ptr64 then 8 else 4}\n"
            emit s!"\t{TargetPrinter.address} {← TargetPrinter.symbol symb}\n"
        | .String text => emit s!"\t.ascii {quote_string text}\n"

/-! ## Whole-program rendering -/

/-- Optional hook for the DWARF generator, kept outside this pure printer. -/
abbrev DebugHook := PM Unit

/-- Render an assembly program using an optional debug-emission hook. -/
def print_program_with (debugHook : Option DebugHook) (p : Asm.program) : PM Unit := do
  reset_filenames
  print_version_and_options TargetPrinter.comment
  TargetPrinter.print_prologue
  for entry in p.prog_defs do print_globdef entry
  TargetPrinter.print_epilogue
  print_ais_annotations
  print_nonexec_stack_note
  if (← getCfg).option_g then
    match debugHook with
    | some hook => hook
    | none => pure ()
  close_filenames

/-- Source-compatible pure printer entry point without a debug hook. -/
def print_program (p : Asm.program) : PM Unit :=
  print_program_with none p

/-- Run the printer and return its output, leaving file IO to the caller. -/
def renderProgram (cfg : PrintAsmaux.Config := {}) (p : Asm.program) : String :=
  let (_, state) := print_program p { cfg := cfg }
  state.buf

end PrintAsm
end LCC
