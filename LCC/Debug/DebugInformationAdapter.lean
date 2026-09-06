/-
  LCC — Lean C Compiler
  Adapter from the persistent DebugInformation collector to Dwarfgen.

  CompCert's OCaml implementation shares mutable tables between these
  modules.  Lean keeps the boundary explicit: callers provide the atom-to-
  section/name functions, while this adapter exposes the collector state as
  Dwarfgen's read-only Information record.
-/
import LCC.Debug.DebugInformation
import LCC.Debug.Dwarfgen

namespace LCC
namespace Debug
namespace DebugInformationAdapter

open DwarfTypes

structure Naming : Type where
  sectionOfAtom : Ident → String
  atomName : Ident → String
  localEntryFuel : Nat := 0

def information (state : DebugInformation.State) (naming : Naming) :
    Dwarfgen.Information :=
  { file_name := state.file_name
    types := state.types
    definitions := state.definitions
    get_type := fun id => DebugInformation.get_type state id
    variable_location := fun varAtom funAtom =>
      DebugInformation.variable_location state varAtom funAtom
    translate_label := fun funAtom label =>
      DebugInformation.translate_label state funAtom label
    get_scope_ranges := fun id => DebugInformation.get_scope_ranges state id
    get_local_variable := fun id => DebugInformation.get_local_variable state id
    local_entry_fuel :=
      if naming.localEntryFuel = 0 then state.local_variables.length + 1
      else naming.localEntryFuel
    section_start := fun name => DebugInformation.section_start state name
    section_end := fun name => DebugInformation.section_end state name
    section_starts := state.compilation_section_start
    diab_additional_section := fun name =>
      DebugInformation.diab_additional_section state name
    section_of_atom := naming.sectionOfAtom
    atom_name := naming.atomName
    is_symbol_printed := fun name => DebugInformation.is_symbol_printed state name }

/-! A direct state-to-generator runner keeps the generator's explicit error
    result and counter state visible to callers. -/

def runDiab (config : Dwarfgen.Configuration) (target : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : Naming)
    (variableSection : String) :
    Except String (DwarfTypes.debug_entries × Dwarfgen.State) :=
  Dwarfgen.run
    (Dwarfgen.gen_diab_debug_info config target (information state naming)
      naming.sectionOfAtom variableSection)

def runGnu (config : Dwarfgen.Configuration) (target : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : Naming)
    (variableSection : String) :
    Except String (DwarfTypes.debug_entries × Dwarfgen.State) :=
  Dwarfgen.run
    (Dwarfgen.gen_gnu_debug_info config target (information state naming)
      naming.sectionOfAtom variableSection)

#guard (information DebugInformation.initial_state
  { sectionOfAtom := fun _ => ""
    atomName := fun _ => "" }).file_name == ""

end DebugInformationAdapter
end Debug
end LCC
