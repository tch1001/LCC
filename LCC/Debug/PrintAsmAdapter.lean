/-
  LCC — Lean C Compiler
  Pure adapter between the x86 assembly printer and the DWARF text printer.

  The collector/generator still supplies `debug_entries`; this module supplies
  the target spelling and turns those entries into the `PrintAsm.DebugHook`
  boundary.  No mutable debug table or filesystem operation is introduced.
-/
import LCC.Backend.PrintAsm
import LCC.Debug.DwarfPrinter
import LCC.Debug.DwarfTypes

namespace LCC
namespace Debug
namespace PrintAsmAdapter

open DwarfTypes

/-- Target-specific settings needed by the pure DWARF-to-assembly adapter. -/
structure Config : Type where
  asm : PrintAsmaux.Config := {}
  dwarfVersion : Int := 2
  verbose : Bool := false
  pointerSize : Int := if Archi.ptr64 then 8 else 4

/-- Evaluate a target-selection callback under the assembly configuration.
    These callbacks only read configuration when used by the DWARF adapter. -/
private def evalTarget {α : Type} (cfg : PrintAsmaux.Config)
    (action : PrintAsmaux.PM α) : α :=
  (action { cfg := cfg }).1

/-- Platform-selected x86 DWARF spelling derived from the assembly printer
    configuration. -/
def target (cfg : Config) : DwarfPrinter.Target :=
  { label := fun address =>
      evalTarget cfg.asm (TargetPrinter.configured_label address.toNat)
    sectionName := fun sec => evalTarget cfg.asm (TargetPrinter.name_of_section sec)
    symbol := fun atom => evalTarget cfg.asm (TargetPrinter.symbol atom)
    comment := evalTarget cfg.asm TargetPrinter.configured_comment
    address := TargetPrinter.address
    pointerSize := cfg.pointerSize
    dwarfVersion := cfg.dwarfVersion
    verbose := cfg.verbose }

/-- Convert already-generated DWARF entries into the assembly printer hook. -/
def debugHook (cfg : Config) (entries : DwarfTypes.debug_entries) : PrintAsm.DebugHook := do
  let state ← get
  let (_, printed) := (DwarfPrinter.printDebugM entries).run
    { target := target cfg, nextLabel := Int.ofNat state.next_label }
  set { state with
    buf := state.buf ++ printed.output
    next_label := printed.nextLabel.toNat }

/-- Render an assembly program with optional already-generated DWARF entries. -/
def renderProgramWithDebug (cfg : Config) (program : Asm.program)
    (entries : Option DwarfTypes.debug_entries) : String :=
  let hook := entries.map (debugHook cfg)
  let (_, state) := (PrintAsm.print_program_with hook program) { cfg := cfg.asm }
  state.buf

/-- Render GNU debug output while preserving the collector's `.file`
    enumeration at the target epilogue boundary. -/
def renderProgramWithDebugFilesAndSources (cfg : Config) (files : List String)
    (sources : List (String × String))
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : String :=
  let hook := entries.map (debugHook cfg)
  let (_, state) := PrintAsm.print_program_with_files files hook program
    { cfg := cfg.asm, source_files := sources }
  state.buf

/-- Render GNU debug output without preloaded source-copy contents. -/
def renderProgramWithDebugFiles (cfg : Config) (files : List String)
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : String :=
  renderProgramWithDebugFilesAndSources cfg files [] program entries

/-- Effectful form exposing the actual hook connection to callers that need to
    compose additional assembly output before taking the final buffer. -/
def printProgramWithDebug (cfg : Config) (program : Asm.program)
    (entries : Option DwarfTypes.debug_entries) : PrintAsmaux.PM Unit :=
  PrintAsm.print_program_with (entries.map (debugHook cfg)) program

/-- Effectful GNU-debug form with explicit source-file enumeration. -/
def printProgramWithDebugFilesAndSources (cfg : Config) (files : List String)
    (sources : List (String × String))
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : PrintAsmaux.PM Unit := do
  modify fun state => { state with source_files := sources }
  PrintAsm.print_program_with_files files (entries.map (debugHook cfg)) program

/-- Effectful GNU-debug form without preloaded source-copy contents. -/
def printProgramWithDebugFiles (cfg : Config) (files : List String)
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : PrintAsmaux.PM Unit :=
  printProgramWithDebugFilesAndSources cfg files [] program entries

#guard (target {}).pointerSize == 8

#guard
  let elf := target
    { asm := { system := "linux", atomTable := fun _ => "entry" } }
  elf.label 17 == ".L17" &&
    elf.sectionName (.Section_debug_info none) ==
      ".section\t.debug_info,\"\",@progbits" &&
    elf.symbol Pos.xH == "entry" && elf.comment == "#"

#guard
  let macos := target
    { asm := { system := "macos", atomTable := fun _ => "entry" } }
  macos.label 17 == "L17" &&
    macos.sectionName (.Section_debug_info none) ==
      ".section\t__DWARF,__debug_info,regular,debug" &&
    macos.symbol Pos.xH == "_entry" && macos.comment == "##"

#guard
  let cygwin := target
    { asm := { system := "cygwin", atomTable := fun _ => "entry" } }
  cygwin.label 17 == "L17" &&
    cygwin.sectionName (.Section_debug_info none) == ".section\t.debug_info,\"dr\"" &&
    cygwin.symbol Pos.xH == "entry" && cygwin.comment == "#"

private def sourceCopyProgram : Asm.program :=
  { prog_defs :=
      [(Pos.xH, .Gfun (.Internal { fn_sig := signature_main, fn_code := [] }))]
    prog_public := [Pos.xH]
    prog_main := Pos.xH }

#guard
  let cfg : Config :=
    { asm :=
        { atomTable := fun _ => "f"
          atom_location := fun _ => some ("short.c", 2)
          option_g := true
          option_S := true } }
  (renderProgramWithDebugFilesAndSources cfg ["short.c"]
    [("short.c", "int f(void) {\n  return 0;\n}\n")]
    sourceCopyProgram none).contains
      "f:\n\t.file\t1 \"short.c\"\n\t.loc\t1 2\n#  return 0;\n\t.cfi_startproc\n"

end PrintAsmAdapter
end Debug
end LCC
