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

/-- Structural recursion bound for the mutually recursive local-entry walk.
    Each table entry can consume one step in `collect_local_entries` and one
    step in `local_to_entry`; the final extra step also covers an empty tail. -/
def localEntryFuelBound (state : DebugInformation.State) : Nat :=
  2 * state.local_variables.length + 1

/-- Source files observed by the collector, in its stable enumeration order.
    IO callers can use this list to preload optional source-copy contents
    without exposing filesystem effects to the collector or DWARF generator. -/
def sourceFileNames (state : DebugInformation.State) : List String :=
  state.all_files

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
      if naming.localEntryFuel = 0 then localEntryFuelBound state
      else naming.localEntryFuel
    section_start := fun name => DebugInformation.section_start state name
    section_end := fun name => DebugInformation.section_end state name
    section_starts := state.compilation_section_start
    diab_additional_section := fun name =>
      DebugInformation.diab_additional_section state name
    section_of_atom := naming.sectionOfAtom
    atom_name := naming.atomName
    is_symbol_printed := fun name => DebugInformation.is_symbol_printed state name }

/-- Bind the Diab source-file numbering callback to the collector table.

    In CompCert, `Dwarfgen.diab_file_loc` reads
    `DebugInformation.diab_file_loc` directly.  The remaining target services
    stay explicit, but file numbers must come from the same state snapshot as
    definitions, scopes, and address translations. -/
def targetWithState (state : DebugInformation.State) (target : Dwarfgen.Target) :
    Dwarfgen.Target :=
  { target with
    diab_file_number := fun sectionName fileName =>
      DebugInformation.diab_file_loc state sectionName fileName }

/-! A direct state-to-generator runner keeps the generator's explicit error
    result and counter state visible to callers. -/

/-- `Dwarfgen` shares `DebugInformation.next_id` with the source collector. -/
def generatorState (state : DebugInformation.State) : Dwarfgen.State :=
  { next_id := state.next_id }

#guard (generatorState { DebugInformation.initial_state with next_id := 42 }).next_id == 42

def runDiab (config : Dwarfgen.Configuration) (target : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : Naming)
    (variableSection : String) :
    Except String (DwarfTypes.debug_entries × Dwarfgen.State) :=
  Dwarfgen.run
    (Dwarfgen.gen_diab_debug_info config (targetWithState state target)
      (information state naming)
      naming.sectionOfAtom variableSection)
    (generatorState state)

def runGnu (config : Dwarfgen.Configuration) (target : Dwarfgen.Target)
    (state : DebugInformation.State) (naming : Naming)
    (variableSection : String) :
    Except String (DwarfTypes.debug_entries × Dwarfgen.State) :=
  Dwarfgen.run
    (Dwarfgen.gen_gnu_debug_info config target (information state naming)
      naming.sectionOfAtom variableSection)
    (generatorState state)

#guard (information DebugInformation.initial_state
  { sectionOfAtom := fun _ => ""
    atomName := fun _ => "" }).file_name == ""

#guard
  let state : DebugInformation.State :=
    { DebugInformation.initial_state with
      local_variables :=
        [(1, .Scope { scope_variables := [2] }),
         (2, .Scope { scope_variables := [3] }),
         (3, .LocalVariable
           { lvar_name := "x", lvar_atom := none
             lvar_file_loc := ("bound.c", 1), lvar_type := 1
             lvar_static := false })] }
  localEntryFuelBound state == 7 &&
    (information state
      { sectionOfAtom := fun _ => ".text"
        atomName := fun _ => "f" }).local_entry_fuel == 7 &&
    (information state
      { sectionOfAtom := fun _ => ".text"
        atomName := fun _ => "f"
        localEntryFuel := 4 }).local_entry_fuel == 4

private def guardTarget : Dwarfgen.Target :=
  { file_loc := fun _ => none
    diab_file_number := fun _ _ => some 99
    gnu_file_loc := fun _ => none
    string_entry := DwarfTypes.string_const.Simple_string }

#guard
  let state : DebugInformation.State :=
    { DebugInformation.initial_state with
      file_numbers := [((".text", "main.c"), 7)] }
  let target := targetWithState state guardTarget
  target.diab_file_number ".text" "main.c" == some 7 &&
    target.diab_file_number ".text" "missing.c" == none

#guard
  let state : DebugInformation.State :=
    { DebugInformation.initial_state with
      label_translation := [((Pos.xH, Pos.xH), 113)]
      scope_ranges :=
        [(5, [{ start_addr := some Pos.xH, end_addr := some Pos.xH }])] }
  let info := information state
    { sectionOfAtom := fun _ => ".text"
      atomName := fun _ => "main" }
  info.translate_label Pos.xH Pos.xH == some 113 &&
    ((info.get_scope_ranges 5).bind List.head?).map
      (fun range => (range.start_addr, range.end_addr)) ==
        some (some Pos.xH, some Pos.xH)

private def guardFunction : Ident := Pos.xH
private def guardVariable : Ident := Pos.xO Pos.xH
private def guardOuterLabel : Pos := Pos.xI Pos.xH
private def guardInnerLabel : Pos := Pos.xO (Pos.xO Pos.xH)

#guard
  let state : DebugInformation.State :=
    { DebugInformation.initial_state with
      all_files := ["first.c", "second.c"]
      local_variables :=
        [(10, .Scope { scope_variables := [11, 12] }),
         (11, .LocalVariable
           { lvar_name := "x", lvar_atom := some guardVariable
             lvar_file_loc := ("first.c", 4), lvar_type := 1
             lvar_static := false }),
         (12, .Scope { scope_variables := [13] }),
         (13, .LocalVariable
           { lvar_name := "q", lvar_atom := none
             lvar_file_loc := ("second.c", 9), lvar_type := 1
             lvar_static := false })]
      var_locations :=
        [((guardFunction, guardVariable),
          .RangeLoc
            [{ range_start := some guardOuterLabel
               range_end := some guardInnerLabel
               var_loc := (7, .BA 0) }])]
      label_translation :=
        [((guardFunction, guardOuterLabel), 21),
         ((guardFunction, guardInnerLabel), 34)]
      scope_ranges :=
        [(12,
          [{ start_addr := some guardOuterLabel
             end_addr := some guardInnerLabel }])] }
  let info := information state
    { sectionOfAtom := fun _ => ".text"
      atomName := fun _ => "f" }
  sourceFileNames state == ["first.c", "second.c"] &&
    (match info.get_local_variable 10, info.get_local_variable 12,
        info.variable_location guardFunction guardVariable with
      | some (.Scope outer), some (.Scope inner), some (.RangeLoc [range]) =>
          outer.scope_variables == [11, 12] &&
            inner.scope_variables == [13] &&
            range.range_start == some guardOuterLabel &&
            range.range_end == some guardInnerLabel
      | _, _, _ => false) &&
    info.translate_label guardFunction guardOuterLabel == some 21 &&
    info.translate_label guardFunction guardInnerLabel == some 34

end DebugInformationAdapter
end Debug
end LCC
