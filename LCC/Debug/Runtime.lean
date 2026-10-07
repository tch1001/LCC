/-
  LCC — Lean C Compiler
  Pure runtime bridge from the retained C2C debug collector to x86 assembly
  expansion, DWARF generation, and assembly emission.

  CompCert keeps the atom tables, debug collector, assembly expander, and
  printer state in process-global mutable references.  Lean retains the C2C
  state explicitly; this module derives the corresponding printer callbacks
  and threads its collector through the existing debug-aware expansion and
  emission adapters.
-/
import LCC.Cfrontend.C2C
import LCC.Debug.DebugToAsm
import LCC.Driver.DebugInit
import LCC.Driver.Version
import LCC.X86.Asmexpand

namespace LCC
namespace Debug
namespace Runtime

/-- Select the relocation predicate read by the x86 backend and printer from
    the retained C2C declaration table. -/
def symbolIsRelocatable (system : String) (flags : Clflags)
    (declAtom : LCC.C2C.AtomTable) : Ident → Bool :=
  match system with
  | "macos" => LCC.C2C.atom_is_external flags declAtom
  | "cygwin" =>
      if Archi.ptr64 then LCC.C2C.atom_is_external flags declAtom
      else fun _ => false
  | _ => LCC.C2C.atom_needs_GOT_access flags declAtom

/-- Recover the function-section triple expected by `PrintAsm` from C2C's
    source-shaped section list. -/
def functionSections (declAtom : LCC.C2C.AtomTable) (id : Ident) :
    Option (Sections.SectionName × Sections.SectionName × Sections.SectionName) :=
  match LCC.C2C.atom_sections declAtom id with
  | [text, literal, jumptable] => some (text, literal, jumptable)
  | _ => none

/-- Recover the variable section expected by `PrintAsm` from C2C's
    source-shaped singleton section list. -/
def variableSection (declAtom : LCC.C2C.AtomTable) (id : Ident) :
    Option Sections.SectionName :=
  match LCC.C2C.atom_sections declAtom id with
  | [sectionName] => some sectionName
  | _ => none

/-- Bind a printer configuration to one completed C2C state.

    `atoms` is explicit because assembly expansion can intern target helper
    names after C2C.  Callers that have no such post-C2C names can pass
    `frontend.atoms`; the executable pipeline should pass its extended printer
    table. -/
def printerConfig (frontend : Cfrontend.C2C.State) (atoms : Atoms.Table)
    (base : PrintAsmaux.Config := {}) : PrintAsmaux.Config :=
  { base with
    atomTable := Atoms.extern_atom atoms
    atom_is_static := LCC.C2C.atom_is_static frontend.decl_atom
    atom_alignof := LCC.C2C.atom_alignof frontend.decl_atom
    atom_location := fun id =>
      let (file, line) := Cfrontend.C2C.atom_location frontend.decl_atom id
      if file == "" && line == -1 then none else some (file, line.toNat)
    atom_is_iso_inline_definition :=
      LCC.C2C.atom_is_iso_inline_definition frontend.decl_atom
    atom_literal := Cfrontend.C2C.atom_literal frontend.decl_atom
    fun_sections := functionSections frontend.decl_atom
    var_section := variableSection frontend.decl_atom
    symbol_is_relocatable :=
      symbolIsRelocatable base.system frontend.flags frontend.decl_atom
    option_g := frontend.flags.option_g
    option_S := frontend.flags.option_S
    option_dasm := frontend.flags.option_dasm
    option_fcommon := frontend.flags.option_fcommon
    option_falignfunctions := frontend.flags.option_falignfunctions }

/-- Bind the assembly/DWARF printer settings to a completed C2C state. -/
def assemblyConfig (frontend : Cfrontend.C2C.State) (atoms : Atoms.Table)
    (base : PrintAsmAdapter.Config := {}) : PrintAsmAdapter.Config :=
  { base with
    asm := printerConfig frontend atoms base.asm
    dwarfVersion := Int.ofNat frontend.flags.option_gdwarf }

private def evalPrinter {α : Type} (config : PrintAsmAdapter.Config)
    (action : PrintAsmaux.PM α) : α :=
  (action { cfg := config.asm }).1

private def renderedSectionName (config : PrintAsmAdapter.Config)
    (sectionName : Sections.SectionName) : String :=
  match sectionName with
  | .Section_user name _ _ => name
  | _ => evalPrinter config (TargetPrinter.name_of_section sectionName)

/-- Reconstruct `PrintAsm.print_program`'s local `atom_to_s` callback from the
    bound printer configuration. -/
def sectionOfAtom (config : PrintAsmAdapter.Config) (atom : Ident) : String :=
  let sectionName :=
    match config.asm.fun_sections atom with
    | some (text, _, _) => text
    | none => config.asm.var_section atom |>.getD .Section_text
  renderedSectionName config sectionName

/-- Target spelling of the default text section supplied as the variable
    section to CompCert's debug generator. -/
def textSection (config : PrintAsmAdapter.Config) : String :=
  renderedSectionName config .Section_text

/-- Collector naming callbacks derived from the same assembly configuration
    that prints the program. -/
def naming (config : PrintAsmAdapter.Config) : DebugInformationAdapter.Naming :=
  { sectionOfAtom := sectionOfAtom config
    atomName := config.asm.atomTable }

private def fileNumberAux (file : String) : List String → Nat → Option Int
  | [], _ => none
  | current :: rest, number =>
      if current == file then some (Int.ofNat number)
      else fileNumberAux file rest (number + 1)

/-- Collector-only enumeration; actual `.file` numbers also depend on first
    use in function bodies and are recovered by the final metadata render. -/
def gnuFileNumber (files : List String) (file : String) : Option Int :=
  fileNumberAux file files 1

/-- Preliminary collector locations. `DebugToAsm.renderGnuProgram` replaces
    these with the actual printer table before generating any DWARF entries. -/
def gnuTarget (state : DebugInformation.State) (target : Dwarfgen.Target) :
    Dwarfgen.Target :=
  { target with
    gnu_file_loc := fun (file, line) =>
      (gnuFileNumber state.all_files file).map fun number =>
        .Gnu_file_loc number line }

/-- Source files whose contents an IO caller may preload for `-S`/`-dasm`
    source comments. Missing files can be omitted from the resulting bindings;
    `.file`, `.loc`, and DWARF metadata remain independent of source copying. -/
def sourceFilesToLoad (frontend : Cfrontend.C2C.State) : List String :=
  if frontend.flags.option_g &&
      (frontend.flags.option_S || frontend.flags.option_dasm) then
    DebugInformationAdapter.sourceFileNames frontend.debugState
  else
    []

/-- Inputs that cannot be recovered from the C2C collector or assembly
    printer.  They remain explicit rather than being filled with target
    guesses. -/
structure GenerationConfig : Type where
  implementation : DebugInit.Implementation
  dwarf : Dwarfgen.Configuration
  target : Dwarfgen.Target

/-- `Dwarfgen.prod_name` and target services for the fixed x86-64 C model. -/
def generationConfig (flags : Clflags) (config : Configuration.Config)
    (cwd : String) (state : DebugInformation.State) : GenerationConfig :=
  let version := if Version.buildnr != "" && Version.tag != "" && Version.branch != "" then
      s!"Release: {Version.version}, Build: {Version.buildnr}, Tag: {Version.tag}, Branch:{Version.branch}"
    else Version.version
  let fileLocation := fun (file, line) =>
    (gnuFileNumber state.all_files file).map fun number =>
      DwarfTypes.file_loc.Gnu_file_loc number line
  { implementation := DebugInit.init flags config.gnuToolchain
    dwarf :=
      { char_signed := Cparser.Machine.config.char_signed
        sizeof_ikind := fun kind => Int.ofNat (Cparser.Cutil.sizeof_ikind kind)
        sizeof_fkind := fun kind => Int.ofNat (Cparser.Cutil.sizeof_fkind kind)
        sizeof_size_t := Int.ofNat Cparser.Machine.config.sizeof_size_t
        size_t_ikind := Cparser.Cutil.size_t_ikind ()
        enum_ikind := Cparser.Cutil.enum_ikind
        type_name := Cparser.Cprint.printType {}
        system := config.system
        cwd
        product_name := s!"AbsInt Angewandte Informatik GmbH:CompCert Version {version}:({config.arch},{config.system},{config.abi},{config.model})"
        option_gdepth := Int.ofNat flags.option_gdepth
        option_gdwarf := Int.ofNat flags.option_gdwarf
        stack_offset := fun offset => I32.repr (POfs.unsigned offset) }
    target :=
      { file_loc := fileLocation
        gnu_file_loc := fileLocation
        diab_file_number := DebugInformation.diab_file_loc state
        string_entry := DwarfTypes.string_const.Simple_string } }

/-- Emit an already-expanded assembly program from its post-expansion
    collector, with optional source contents for assembly comments. GNU file
    locations are bound here; Diab consumes only the real target-epilogue
    tables already present in `state`. -/
def renderExpandedProgramWithSources (generation : GenerationConfig)
    (assembly : PrintAsmAdapter.Config) (state : DebugInformation.State)
    (sources : List (String × String)) (program : Asm.program) : Except String String :=
  match generation.implementation with
  | .none => .ok (PrintAsm.renderProgramWithSources assembly.asm sources program)
  | .gnu =>
      DebugToAsm.renderGnuProgramWithSources assembly generation.dwarf
        (gnuTarget state generation.target) state (naming assembly)
        (textSection assembly) sources program
  | .diab =>
      DebugToAsm.renderDiabProgram assembly generation.dwarf generation.target
        state (naming assembly) (textSection assembly) program

/-- Emit an already-expanded program without source-copy contents. -/
def renderExpandedProgram (generation : GenerationConfig)
    (assembly : PrintAsmAdapter.Config) (state : DebugInformation.State)
    (program : Asm.program) : Except String String :=
  renderExpandedProgramWithSources generation assembly state [] program

/-- Failures from the two independent runtime phases. -/
inductive Error : Type where
  | expansion (messages : Errmsg)
  | generation (message : String)

/-- Carry the retained C2C collector through debug-aware x86 expansion and
    then generate and print debug assembly from the resulting real scope,
    live-range, stack-location, symbol, function-range, and label events. -/
def expandAndRenderWithSources [CompilerOptions] [Asmexpandaux.InternStringOracle]
    (generation : GenerationConfig) (frontend : Cfrontend.C2C.State)
    (printerAtoms : Atoms.Table) (base : PrintAsmAdapter.Config)
    (sources : List (String × String)) (program : Asm.program) : Except Error String :=
  match Asmexpand.expand_programWithDebug program frontend.debugState
      frontend.debugImplementation with
  | .error messages => .error (.expansion messages)
  | .ok expanded =>
      match renderExpandedProgramWithSources generation
          (assemblyConfig frontend printerAtoms base)
          expanded.debugState sources expanded.program with
      | .error message => .error (.generation message)
      | .ok output => .ok output

/-- Expand and render without source-copy contents. -/
def expandAndRender [CompilerOptions] [Asmexpandaux.InternStringOracle]
    (generation : GenerationConfig) (frontend : Cfrontend.C2C.State)
    (printerAtoms : Atoms.Table) (base : PrintAsmAdapter.Config)
    (program : Asm.program) : Except Error String :=
  expandAndRenderWithSources generation frontend printerAtoms base [] program

private def guardAtomTable : Ident × Atoms.Table :=
  Atoms.intern_string {} "runtime_entry"

private def guardFrontend : Cfrontend.C2C.State :=
  { flags :=
      { option_g := true
        option_S := true
        option_dasm := true
        option_gdwarf := 2 }
    atoms := guardAtomTable.2 }

#guard
  let config := printerConfig guardFrontend guardAtomTable.2
  config.atomTable guardAtomTable.1 == "runtime_entry" &&
    config.option_g && config.option_S && config.option_dasm

#guard
  let config := assemblyConfig guardFrontend guardAtomTable.2
  config.dwarfVersion == 2 &&
    sectionOfAtom config guardAtomTable.1 == ".text" &&
    (naming config).atomName guardAtomTable.1 == "runtime_entry"

#guard gnuFileNumber ["a.c", "main.c", "z.c"] "main.c" == some 2
#guard gnuFileNumber ["a.c", "main.c", "z.c"] "missing.c" == none

#guard
  sourceFilesToLoad
    { flags := { option_g := true, option_S := true }
      debugState :=
        { DebugInformation.initial_state with all_files := ["a.c", "b.c"] } } ==
    ["a.c", "b.c"]

#guard
  sourceFilesToLoad
    { flags := { option_g := true }
      debugState :=
        { DebugInformation.initial_state with all_files := ["a.c", "b.c"] } } == []

#guard
  sourceFilesToLoad
    { flags := { option_S := true }
      debugState :=
        { DebugInformation.initial_state with all_files := ["a.c", "b.c"] } } == []

end Runtime
end Debug
end LCC
