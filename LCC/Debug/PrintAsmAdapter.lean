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

/-- x86 ELF DWARF spelling derived from the assembly printer configuration. -/
def target (cfg : Config) : DwarfPrinter.Target :=
  { label := fun address => TargetPrinter.label address.toNat
    sectionName := fun sec =>
      TargetPrinter.ELF_System.name_of_section cfg.asm.option_fcommon sec
    symbol := cfg.asm.atomTable
    comment := TargetPrinter.comment
    address := TargetPrinter.address
    pointerSize := cfg.pointerSize
    dwarfVersion := cfg.dwarfVersion
    verbose := cfg.verbose }

/-- Convert already-generated DWARF entries into the assembly printer hook. -/
def debugHook (cfg : Config) (entries : DwarfTypes.debug_entries) : PrintAsm.DebugHook :=
  PrintAsmaux.emit (DwarfPrinter.print_debug (target cfg) entries)

/-- Render an assembly program with optional already-generated DWARF entries. -/
def renderProgramWithDebug (cfg : Config) (program : Asm.program)
    (entries : Option DwarfTypes.debug_entries) : String :=
  let hook := entries.map (debugHook cfg)
  let (_, state) := (PrintAsm.print_program_with hook program) { cfg := cfg.asm }
  state.buf

/-- Render GNU debug output while preserving the collector's `.file`
    enumeration at the target epilogue boundary. -/
def renderProgramWithDebugFiles (cfg : Config) (files : List String)
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : String :=
  let hook := entries.map (debugHook cfg)
  PrintAsm.renderProgramWithFiles cfg.asm files hook program

/-- Effectful form exposing the actual hook connection to callers that need to
    compose additional assembly output before taking the final buffer. -/
def printProgramWithDebug (cfg : Config) (program : Asm.program)
    (entries : Option DwarfTypes.debug_entries) : PrintAsmaux.PM Unit :=
  PrintAsm.print_program_with (entries.map (debugHook cfg)) program

/-- Effectful GNU-debug form with explicit source-file enumeration. -/
def printProgramWithDebugFiles (cfg : Config) (files : List String)
    (program : Asm.program) (entries : Option DwarfTypes.debug_entries) : PrintAsmaux.PM Unit :=
  PrintAsm.print_program_with_files files (entries.map (debugHook cfg)) program

#guard (target {}).pointerSize == 8

end PrintAsmAdapter
end Debug
end LCC
