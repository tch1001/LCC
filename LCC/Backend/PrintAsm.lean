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
      emit s!"{← TargetPrinter.configured_label lbl}:\t.long\t0x{hex64 hi}, 0x{hex64 lo}\n"
  if !st.literal32_labels.isEmpty then
    TargetPrinter.«section» (Sections.with_size 4 literalSection)
    TargetPrinter.print_align 4
    for (n, lbl) in st.literal32_labels.reverse do
      emit s!"{← TargetPrinter.configured_label lbl}:\t.long\t0x{hex32 n}\n"
  reset_literals

private def print_location (loc : Option (String × Nat)) : PM Unit := do
  match loc with
  | some (file, line) => TargetPrinter.print_file_line file line
  | none => pure ()

/-- The target-specific spelling of a symbol plus a signed pointer offset.
    This is local to `PrintAsm` in the OCaml source: importantly, it calls
    `Target.symbol`, not the ELF-only `PrintAsmaux.elf_symbol_offset`. -/
private def symbol_offset (symbol : Ident → PM String) (symb : Ident)
    (ofs : Ptrofs) : PM String := do
  let name ← symbol symb
  let offset := I64.signed ofs
  return if offset ≠ 0 then name ++ " + " ++ toString offset else name

/-! ## Functions and initializers -/

private def print_function (name : Ident) (fn : Asm.function) : PM Unit := do
  modify fun st => { st with current_function_labels := PTree.empty Nat }
  let (textSection, literalSection, jumpSection) := function_sections (← getCfg) name
  TargetPrinter.«section» textSection
  let alignment := (← getCfg).option_falignfunctions.getD TargetPrinter.default_falignment
  TargetPrinter.print_align alignment
  if !(← getCfg).atom_is_static name then
    emit s!"\t.globl {← TargetPrinter.symbol name}\n"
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
  | some label => emit s!"{← TargetPrinter.configured_label label}:\n"
  | none => pure ()
  emit s!"{← TargetPrinter.symbol name}:\n"
  print_location ((← getCfg).atom_location name)
  cfi_startproc
  TargetPrinter.print_instructions fn
  cfi_endproc
  match finish with
  | some label => emit s!"{← TargetPrinter.configured_label label}:\n"
  | none => pure ()
  TargetPrinter.print_fun_info name
  emit_constants literalSection
  TargetPrinter.print_jumptable jumpSection

private def print_init_with (symbol : Ident → PM String) : InitData → PM Unit
  | .Init_int8 n => emit s!"\t.byte\t{coqint n}\n"
  | .Init_int16 n => emit s!"\t.short\t{coqint n}\n"
  | .Init_int32 n => emit s!"\t.long\t{coqint n}\n"
  | .Init_int64 n =>
      let (hi, lo) := splitlong n
      emit s!"\t.long\t0x{hex64 hi}, 0x{hex64 lo}\n"
  | .Init_float32 n =>
      do emit s!"\t.long\t0x{hex32 (Float32'.to_bits n)} {← TargetPrinter.configured_comment} {single_g18 n}\n"
  | .Init_float64 n =>
      let (hi, lo) := splitlong (Float.to_bits n)
      do emit s!"\t.long\t0x{hex64 hi}, 0x{hex64 lo} {← TargetPrinter.configured_comment} {float_g18 n}\n"
  | .Init_space n =>
      if n > 0 then emit s!"\t.space\t{n}\n" else pure ()
  | .Init_addrof symb ofs => do
      let value ← symbol_offset symbol symb ofs
      emit s!"\t{TargetPrinter.address}\t{value}\n"

private def print_init : InitData → PM Unit :=
  print_init_with TargetPrinter.symbol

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
      emit s!"\t{nameSec}\n"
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

/-! ## Debugger-facing print metadata

The OCaml printer sends three events to `Debug`: printed symbols, function
address labels, and the translation of source labels.  The ordinary printer
above deliberately has no mutable debug dependency, so this companion trace
is returned as a value.  A caller can fold it into its chosen explicit debug
state before emitting DWARF.
-/

structure FunctionAddress : Type where
  name : Ident
  sectionName : Sections.SectionName
  high : Int
  low : Int

structure LabelAddress : Type where
  function : Ident
  source : Pos
  printed : Int

structure DebugMetadata : Type where
  symbols : List Ident := []
  functions : List FunctionAddress := []
  labels : List LabelAddress := []
  fileNumbers : List (String × Nat) := []

private abbrev TracePM := StateM (PState × DebugMetadata)

private def liftPM {α : Type} (action : PM α) : TracePM α := fun state =>
  let (value, printerState) := action state.1
  (value, (printerState, state.2))

private def recordSymbol (name : Ident) : TracePM Unit :=
  modify fun (printerState, metadata) =>
    (printerState, { metadata with symbols := name :: metadata.symbols })

private def trace_function (name : Ident) (fn : Asm.function) : TracePM Unit := do
  let before ← get
  let cfg := before.1.cfg
  let textSection := (function_sections cfg name).1
  recordSymbol name
  liftPM (print_function name fn)
  let after ← get
  let metadata :=
    if cfg.option_g then
      let start := before.1.next_label
      let labels := PTree.elements after.1.current_function_labels
      let addresses := labels.map fun (source, printed) =>
        { function := name
          source := source
          printed := Int.ofNat printed }
      { after.2 with
          functions :=
            { name := name, sectionName := textSection
              high := Int.ofNat (start + 1), low := Int.ofNat start } ::
              after.2.functions
          labels := addresses ++ after.2.labels }
    else
      after.2
  set (after.1, metadata)

private def trace_var (name : Ident) (v : Globvar Unit) : TracePM Unit := do
  if v.gvar_init.isEmpty then
    pure ()
  else
    recordSymbol name
    liftPM (print_var name v)

private def trace_globdef (entry : Ident × Globdef Asm.fundef Unit) : TracePM Unit := do
  let (name, definition) := entry
  match definition with
  | .Gfun (.Internal fn) =>
      if !(← liftPM getCfg).atom_is_iso_inline_definition name then
        trace_function name fn
  | .Gfun (.External _) => pure ()
  | .Gvar v => trace_var name v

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
            emit s!"\t{TargetPrinter.address} {← TargetPrinter.configured_label lbl}\n"
        | .Symbol symb =>
            emit s!"\t.byte 7,{if Archi.ptr64 then 8 else 4}\n"
            emit s!"\t{TargetPrinter.address} {← TargetPrinter.symbol symb}\n"
        | .String text => emit s!"\t.ascii {quote_string text}\n"

/-! ## Whole-program rendering -/

/-- Optional hook for the DWARF generator, kept outside this pure printer. -/
abbrev DebugHook := PM Unit

/-- Source-shaped debug-generation hook.  The OCaml `print_program` passes
    `Debug.generate_debug_info` both its local `atom_to_s` callback and the
    target spelling of `Section_text`; this hook makes those two arguments
    explicit without changing the existing already-generated `DebugHook`
    boundary. -/
abbrev DebugGenerationHook := (Ident → String) → String → PM Unit

/-- The two target-sensitive arguments supplied to
    `Debug.generate_debug_info` by `PrintAsm.print_program`.

    `Config` stores the function triple and variable singleton views of
    `C2C.atom_sections` separately.  A configured function text section takes
    precedence, then a configured variable section, and an atom absent from
    both views uses `Section_text`, matching the source's empty-list case. -/
private def debug_generation_arguments : PM ((Ident → String) × String) := do
  let cfg ← getCfg
  let target ← TargetPrinter.configured_system
  let renderSection := target.name_of_section cfg.option_fcommon
  let atomToSection := fun name =>
    let selectedSection :=
      match cfg.fun_sections name with
      | some (text, _, _) => text
      | none => cfg.var_section name |>.getD .Section_text
    match selectedSection with
    | .Section_user sectionName _ _ => sectionName
    | selectedSection => renderSection selectedSection
  return (atomToSection, renderSection .Section_text)

/-- Emit the source files collected by CompCert's debug implementation.
    `Target.print_epilogue_core` deliberately leaves the final `.text` switch
    to this boundary so the `.file` directives occur in the same position as
    the OCaml `Debug.compute_gnu_file_enum` callback. -/
private def print_gnu_files (files : List String) : PM Unit := do
  for file in files do
    let _ ← print_file file

/-- Render an assembly program with the source files known to the GNU debug
    collector and an optional source-shaped debug-generation hook. -/
def print_program_with_debug_generation (files : List String)
    (debugHook : Option DebugGenerationHook)
    (p : Asm.program) : PM Unit := do
  reset_filenames
  print_version_and_options (← TargetPrinter.configured_comment)
  TargetPrinter.print_prologue
  for entry in p.prog_defs do print_globdef entry
  TargetPrinter.print_epilogue_core
  if (← getCfg).option_g then
    print_gnu_files files
    TargetPrinter.«section» .Section_text
  print_ais_annotations
  print_nonexec_stack_note
  if (← getCfg).option_g then
    match debugHook with
    | some hook =>
        let (atomToSection, textSection) ← debug_generation_arguments
        hook atomToSection textSection
    | none => pure ()
  close_filenames

/-- Render an assembly program with an optional already-generated debug hook
    and the source files known to the GNU debug collector. -/
def print_program_with_files (files : List String) (debugHook : Option DebugHook)
    (p : Asm.program) : PM Unit :=
  let generationHook := debugHook.map fun hook _ _ => hook
  print_program_with_debug_generation files generationHook p

/-- Render an assembly program using an optional debug-emission hook. -/
def print_program_with (debugHook : Option DebugHook) (p : Asm.program) : PM Unit :=
  print_program_with_files [] debugHook p

/-! Run the complete printer while collecting the debugger events emitted by
the OCaml implementation.  The optional hook is still run after the assembly
body, exactly where `PrintAsm.print_program` emits DWARF. -/
private def print_program_with_metadata (files : List String)
    (debugHook : Option DebugHook) (p : Asm.program) :
    TracePM Unit := do
  liftPM reset_filenames
  liftPM (TargetPrinter.configured_comment >>= print_version_and_options)
  liftPM TargetPrinter.print_prologue
  for entry in p.prog_defs do trace_globdef entry
  liftPM TargetPrinter.print_epilogue_core
  if (← liftPM getCfg).option_g then
    liftPM (print_gnu_files files)
    liftPM (TargetPrinter.«section» .Section_text)
  liftPM print_ais_annotations
  liftPM print_nonexec_stack_note
  if (← liftPM getCfg).option_g then
    match debugHook with
    | some hook => liftPM hook
    | none => pure ()
  modify fun state => (state.1, { state.2 with fileNumbers := state.1.filename_info })
  liftPM close_filenames

/-! Pure adapter returning both assembly text and the metadata needed by an
explicit debug-information collector. -/
def renderProgramWithMetadata (cfg : PrintAsmaux.Config := {})
    (debugHook : Option DebugHook) (p : Asm.program) : String × DebugMetadata :=
  let (_, state) := print_program_with_metadata [] debugHook p ({ cfg := cfg }, {})
  (state.1.buf, state.2)

/-- Retain the actual first-use `.file` table before printer cleanup. -/
def renderProgramWithFilesAndMetadata (cfg : PrintAsmaux.Config)
    (files : List String) (debugHook : Option DebugHook) (program : Asm.program) :
    String × DebugMetadata :=
  let (_, state) := print_program_with_metadata files debugHook program ({ cfg }, {})
  (state.1.buf, state.2)

private def metadataSmokeProgram : Asm.program :=
  { prog_defs :=
      [(Pos.xH, .Gfun (.Internal
        { fn_sig := signature_main, fn_code := [.Plabel Pos.xH] }))]
    prog_public := [Pos.xH]
    prog_main := Pos.xH }

#guard (renderProgramWithMetadata { option_g := true } none metadataSmokeProgram).2.symbols =
  [Pos.xH]
#guard (renderProgramWithMetadata { option_g := true } none metadataSmokeProgram).2.functions.length = 1
#guard (renderProgramWithMetadata { option_g := true } none metadataSmokeProgram).2.labels.length = 1

#guard
  let metadata := (renderProgramWithFilesAndMetadata
    { option_g := true, atom_location := fun _ => some ("z.c", 3) }
    ["a.h", "z.c"] none metadataSmokeProgram).2
  (metadata.fileNumbers.find? (fun entry => entry.1 == "z.c")).map Prod.snd == some 1 &&
    (metadata.fileNumbers.find? (fun entry => entry.1 == "a.h")).map Prod.snd == some 2

/-- Source-compatible pure printer entry point without a debug hook. -/
def print_program (p : Asm.program) : PM Unit :=
  print_program_with none p

/-- Run the printer and return its output, leaving file IO to the caller. -/
def renderProgram (cfg : PrintAsmaux.Config := {}) (p : Asm.program) : String :=
  let (_, state) := print_program p { cfg := cfg }
  state.buf

/-- A body rewrite that leaves the real instruction-printer action unchanged
    is invisible to the complete renderer, including label and literal state. -/
theorem renderProgram_congr (cfg : PrintAsmaux.Config) (p : Asm.program)
    (f : Asm.Function → Asm.Function)
    (h : ∀ fn, TargetPrinter.print_instructions (f fn) = TargetPrinter.print_instructions fn) :
    renderProgram cfg (transform_program (transf_fundef f) p) = renderProgram cfg p := by
  have hf (id : Ident) (fn : Asm.Function) : print_function id (f fn) = print_function id fn := by
    simp only [print_function, h]
  have hd (d : Ident × Globdef Asm.fundef Unit) :
      print_globdef (transform_program_globdef (transf_fundef f) d) = print_globdef d := by
    rcases d with ⟨id, (fd | v)⟩
    · cases fd <;> simp only [transform_program_globdef, transf_fundef, print_globdef, hf]
    · rfl
  simp only [renderProgram, print_program, print_program_with, print_program_with_files,
    print_program_with_debug_generation, transform_program, List.forIn_map, hd]

/-- Run the printer with caller-supplied source contents.

    `sources` replaces the filesystem reads performed by `Fileinfo.ml` when
    `option_S` or `option_dasm` is enabled.  Bindings are ordered newest first,
    so the first entry for a filename wins. -/
def renderProgramWithSources (cfg : PrintAsmaux.Config := {})
    (sources : List (String × String)) (p : Asm.program) : String :=
  let (_, state) := print_program p { cfg := cfg, source_files := sources }
  state.buf

/-- Run the printer with GNU debug source files and return its output. -/
def renderProgramWithFiles (cfg : PrintAsmaux.Config := {}) (files : List String)
    (debugHook : Option DebugHook) (p : Asm.program) : String :=
  let (_, state) := print_program_with_files files debugHook p { cfg := cfg }
  state.buf

/-- Run the printer with the source-shaped debug-generation callback used by
    `PrintAsm.print_program` and return its output. -/
def renderProgramWithDebugGeneration (cfg : PrintAsmaux.Config := {})
    (files : List String) (debugHook : Option DebugGenerationHook)
    (p : Asm.program) : String :=
  let (_, state) := print_program_with_debug_generation files debugHook p { cfg := cfg }
  state.buf

#guard (renderProgramWithFiles { option_g := true } ["source.c"] none metadataSmokeProgram).contains
  "\t.file\t1 \"source.c\"\n"

private def sourceLineSmokeConfig (optionS optionDasm : Bool) : PrintAsmaux.Config :=
  { atomTable := fun _ => "source_fn"
    atom_location := fun _ => some ("source.c", 2)
    option_g := true
    option_S := optionS
    option_dasm := optionDasm }

private def sourceLineSmokeOutput : String :=
  renderProgramWithSources (sourceLineSmokeConfig true false)
    [("source.c", "first line\nnewest binding\n"),
     ("source.c", "first line\nolder binding\n")]
    metadataSmokeProgram

/- `PrintAsm.ml` prints the function location before `cfi_startproc`, while
   `Fileinfo.ml` prints first-use `.file`, `.loc`, then the source comment. -/
#guard sourceLineSmokeOutput.contains
  "source_fn:\n\t.file\t1 \"source.c\"\n\t.loc\t1 2\n#newest binding\n\t.cfi_startproc\n"
#guard !sourceLineSmokeOutput.contains "older binding"

/- A failed OCaml source-file open suppresses only `Printlines.copy`; the
   location directives and their position before CFI remain unchanged. -/
#guard (renderProgramWithSources (sourceLineSmokeConfig true false) []
    metadataSmokeProgram).contains
  "source_fn:\n\t.file\t1 \"source.c\"\n\t.loc\t1 2\n\t.cfi_startproc\n"

/- `option_dasm` opens the same source-line cursor as `option_S`.  The active
   x86 target still uses GNU `.loc`; Diab targets select `print_file_line_d2`
   in their own target printer. -/
#guard (renderProgramWithSources (sourceLineSmokeConfig false true)
    [("source.c", "first line\ndasm source\n")] metadataSmokeProgram).contains
  "\t.loc\t1 2\n#dasm source\n\t.cfi_startproc\n"

private def renderInitWith (symbol : Ident → PM String) (cfg : PrintAsmaux.Config)
    (init : InitData) : String :=
  let (_, state) := print_init_with symbol init { cfg := cfg }
  state.buf

#guard renderInitWith TargetPrinter.MacOS_System.symbol
    { atomTable := fun _ => "target" }
    (.Init_addrof Pos.xH (I64.repr (-8))) =
  "\t.quad\t_target + -8\n"

private def emptySmokeProgram : Asm.program :=
  { prog_defs := [], prog_public := [], prog_main := Pos.xH }

private def debugSectionFunction : Ident := Pos.xH
private def debugSectionVariable : Ident := Pos.xO Pos.xH
private def debugSectionMissing : Ident := Pos.xI Pos.xH

private def debugGenerationSmokeConfig (enabled : Bool) : PrintAsmaux.Config :=
  { option_g := enabled
    fun_sections := fun name =>
      if name == debugSectionFunction then
        some (.Section_user "custom_text" false true,
          .Section_literal 0, .Section_jumptable)
      else none
    var_section := fun name =>
      if name == debugSectionVariable then some (.Section_data .Init) else none }

private def debugGenerationSmokeHook : DebugGenerationHook :=
  fun atomToSection textSection => do
    let label ← new_label
    emit s!"# debug hook {atomToSection debugSectionFunction}|{atomToSection debugSectionVariable}|{atomToSection debugSectionMissing}|{textSection}|{label}\n"
    let _ ← print_file "hook.c"

private def debugGenerationSmokeState : PState :=
  let (_, state) :=
    print_program_with_debug_generation ["collector.c"] (some debugGenerationSmokeHook)
      emptySmokeProgram
      { cfg := debugGenerationSmokeConfig true
        source_files := [("hook.c", "hook source\n")] }
  state

/- The callback arguments reproduce `PrintAsm.ml`'s local `atom_to_s` cases:
   raw user-section name, target-rendered standard section, and `.text`
   fallback.  Hook effects occur after GNU file enumeration and survive the
   final `Fileinfo.close_filenames`, while the file cursors are closed. -/
#guard debugGenerationSmokeState.buf.endsWith
  "# debug hook custom_text|.data|.text|.text|100\n\t.file\t2 \"hook.c\"\n"
#guard debugGenerationSmokeState.next_label = 101
#guard debugGenerationSmokeState.filename_info = []
#guard debugGenerationSmokeState.filebuf_info = []
#guard debugGenerationSmokeState.source_files = [("hook.c", "hook source\n")]

/- `Clflags.option_g` gates both `Debug.generate_debug_info` and its effects. -/
#guard !(renderProgramWithDebugGeneration (debugGenerationSmokeConfig false) []
    (some debugGenerationSmokeHook) emptySmokeProgram).contains "# debug hook"

#guard (renderProgram { system := "linux" } emptySmokeProgram).contains
  "\t.section .note.GNU-stack,\"\",%progbits\n"
#guard !(renderProgram { system := "macos" } emptySmokeProgram).contains
  ".note.GNU-stack"

end PrintAsm
end LCC
