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

private def renderGenerated (asmConfig : PrintAsmAdapter.Config)
    (program : Asm.program)
    (generated : Except String (DwarfTypes.debug_entries × Dwarfgen.State)) :
    Except String String :=
  match generated with
  | .error message => .error message
  | .ok (entries, _) =>
      .ok (PrintAsmAdapter.renderProgramWithDebug asmConfig program (some entries))

/-- Generate GNU DWARF data from the explicit collector and render the whole
    x86 assembly program, preserving generator failures as `Except` errors. -/
def renderGnuProgram (asmConfig : PrintAsmAdapter.Config)
    (dwarfConfig : Dwarfgen.Configuration) (dwarfTarget : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : DebugInformationAdapter.Naming)
    (variableSection : String) (program : Asm.program) : Except String String :=
  renderGenerated asmConfig program
    (DebugInformationAdapter.runGnu dwarfConfig dwarfTarget state naming variableSection)

/-- Diab counterpart of `renderGnuProgram`. -/
def renderDiabProgram (asmConfig : PrintAsmAdapter.Config)
    (dwarfConfig : Dwarfgen.Configuration) (dwarfTarget : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : DebugInformationAdapter.Naming)
    (variableSection : String) (program : Asm.program) : Except String String :=
  renderGenerated asmConfig program
    (DebugInformationAdapter.runDiab dwarfConfig dwarfTarget state naming variableSection)

end DebugToAsm
end Debug
end LCC
