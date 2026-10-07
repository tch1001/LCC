/-
  LCC — Lean C Compiler
  End-to-end pure debug-to-assembly adapter.

  This module composes the explicit collector state, DWARF generator,
  DwarfPrinter, and PrintAsm hook without reintroducing the OCaml global refs.
-/
import LCC.Backend.PrintAsm
import LCC.Debug.DebugInformationAdapter
import LCC.Debug.PrintAsmAdapter

namespace LCC
namespace Debug
namespace DebugToAsm

open DebugInformation
open DebugInformationAdapter
open Dwarfgen

private def markPrintedSymbols (naming : DebugInformationAdapter.Naming)
    (state : DebugInformation.State) (metadata : PrintAsm.DebugMetadata) :
    DebugInformation.State :=
  metadata.symbols.foldl
    (fun state atom => DebugInformation.symbol_printed (naming.atomName atom) state)
    state

private def applyGnuMetadata (naming : DebugInformationAdapter.Naming)
    (state : DebugInformation.State) (metadata : PrintAsm.DebugMetadata) :
    DebugInformation.State :=
  let state := markPrintedSymbols naming state metadata
  let state := metadata.functions.reverse.foldl
    (fun state function =>
      DebugInformation.gnu_add_fun_addr function.name function.sectionName
        (function.high, function.low) state)
    state
  metadata.labels.foldl
    (fun state label =>
      DebugInformation.add_label label.function label.source label.printed state)
    state

private def applyDiabMetadata (naming : DebugInformationAdapter.Naming)
    (state : DebugInformation.State) (metadata : PrintAsm.DebugMetadata) :
    DebugInformation.State :=
  let state := markPrintedSymbols naming state metadata
  let state := metadata.functions.reverse.foldl
    (fun state function =>
      DebugInformation.diab_add_fun_addr function.name function.sectionName
        (function.high, function.low) state)
    state
  metadata.labels.foldl
    (fun state label =>
      DebugInformation.add_label label.function label.source label.printed state)
    state

private def renderGenerated (asmConfig : PrintAsmAdapter.Config)
    (files : Option (List String))
    (sources : List (String × String))
    (program : Asm.program)
    (generated : Except String (DwarfTypes.debug_entries × Dwarfgen.State)) :
    Except String String :=
  match generated with
  | .error message => .error message
  | .ok (entries, _) =>
      match files with
      | some files =>
          .ok (PrintAsmAdapter.renderProgramWithDebugFilesAndSources
            asmConfig files sources program (some entries))
      | none => .ok (PrintAsmAdapter.renderProgramWithDebug asmConfig program (some entries))

/-- Generate GNU DWARF data from the explicit collector and render the whole
    x86 assembly program with caller-supplied source-copy contents, preserving
    generator failures as `Except` errors. -/
def renderGnuProgramWithSources (asmConfig : PrintAsmAdapter.Config)
    (dwarfConfig : Dwarfgen.Configuration) (dwarfTarget : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : DebugInformationAdapter.Naming)
    (variableSection : String) (sources : List (String × String))
    (program : Asm.program) : Except String String :=
  if !asmConfig.asm.option_g then
    .ok (PrintAsm.renderProgramWithSources asmConfig.asm sources program)
  else
    let (_, metadata) := PrintAsm.renderProgramWithFilesAndMetadata
      asmConfig.asm state.all_files none program
    let fileLocation := fun (file, line) =>
      (metadata.fileNumbers.find? (fun entry => entry.1 == file)).map fun entry =>
        DwarfTypes.file_loc.Gnu_file_loc (Int.ofNat entry.2) line
    let dwarfTarget := { dwarfTarget with
      file_loc := fileLocation, gnu_file_loc := fileLocation }
    let state := applyGnuMetadata naming state metadata
    renderGenerated asmConfig (some state.all_files) sources program
      (DebugInformationAdapter.runGnu dwarfConfig dwarfTarget state naming variableSection)

/-- Generate GNU DWARF data without preloaded source-copy contents. -/
def renderGnuProgram (asmConfig : PrintAsmAdapter.Config)
    (dwarfConfig : Dwarfgen.Configuration) (dwarfTarget : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : DebugInformationAdapter.Naming)
    (variableSection : String) (program : Asm.program) : Except String String :=
  renderGnuProgramWithSources asmConfig dwarfConfig dwarfTarget state naming
    variableSection [] program

/-- Diab counterpart of `renderGnuProgram`. -/
def renderDiabProgram (asmConfig : PrintAsmAdapter.Config)
    (dwarfConfig : Dwarfgen.Configuration) (dwarfTarget : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : DebugInformationAdapter.Naming)
    (variableSection : String) (program : Asm.program) : Except String String :=
  if !asmConfig.asm.option_g then
    .ok (PrintAsm.renderProgram asmConfig.asm program)
  else
    let (_, metadata) := PrintAsm.renderProgramWithMetadata asmConfig.asm none program
    let state := applyDiabMetadata naming state metadata
    renderGenerated asmConfig none [] program
      (DebugInformationAdapter.runDiab dwarfConfig dwarfTarget state naming variableSection)

end DebugToAsm
end Debug
end LCC
