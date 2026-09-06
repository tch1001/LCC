/-
  LCC — Lean C Compiler
  Port of CompCert `debug/Debug.ml` and `debug/Debug.mli`.

  The OCaml module is the typed seam between the compiler and a selected
  debug-information implementation.  Its implementation record contains
  callbacks for DWARF bookkeeping and is held in a mutable global reference.
  Lean keeps the same callback types where the surrounding port already has
  the corresponding types, but threads the selected implementation through
  `StateT` instead of using a process-global reference.

  `DwarfTypes.debug_entries` has not yet been ported elsewhere in LCC.  The
  opaque `DebugEntries` type preserves the type of `generate_debug_info`
  without inventing a representation for the eventual DWARF data.
-/
import LCC.Common.AST
import LCC.Common.Sections
import LCC.Cparser.C
import LCC.Cparser.Env

namespace LCC
namespace Debug

open C

/-! ## The not-yet-ported DWARF result type -/

/--
  Placeholder for CompCert `DwarfTypes.debug_entries`.

  This is intentionally opaque: the callback remains statically typed, while
  construction and consumption stay in the future `DwarfTypes` port rather
  than being silently replaced by an unrelated Lean representation.
-/
opaque DebugEntries : Type := Unit

/-- Source-compatible lower-case alias for `DwarfTypes.debug_entries`. -/
abbrev debug_entries := DebugEntries

/-! ## The implementation callback record -/

/--
  CompCert `Debug.implem`.

  `C.ident` is the source-language identifier, while `Ident`/`Pos` is the
  atom type used by the verified compiler AST.  This distinction is present
  in the OCaml interface as well (`ident` versus `atom`).
-/
structure Implem : Type where
  init : String → Unit
  atom_global : C.ident → Ident → Unit
  set_composite_size : C.ident → Ident → C.struct_or_union → Option Int → Unit
  set_member_atom : Ident → String → Ident → Unit
  set_member_offset : Ident → Ident → Int → Unit
  set_bitfield_offset : Ident → Ident → (bit_ofs : Int) → (byte_ofs : Int) → (size : Int) → Unit
  insert_global_declaration : Cparser.Env.t → C.globdecl → Unit
  add_fun_addr : Ident → Sections.SectionName → Int × Int → Unit
  generate_debug_info : (Ident → String) → String → Option DebugEntries
  all_files_iter : (String → Unit) → Unit
  insert_local_declaration : C.storage → C.ident → C.typ → C.location → Unit
  atom_local_variable : C.ident → Ident → Unit
  enter_scope : Int → Int → Int → Unit
  enter_function_scope : Int → Int → Unit
  add_lvar_scope : Int → C.ident → Int → Unit
  open_scope : Ident → Int → Pos → Unit
  close_scope : Ident → Int → Pos → Unit
  start_live_range : (Ident × Ident) → Pos → Int × BuiltinArg Int → Unit
  end_live_range : (Ident × Ident) → Pos → Unit
  stack_variable : (Ident × Ident) → Int × BuiltinArg Int → Unit
  add_label : Ident → Pos → Int → Unit
  atom_parameter : C.ident → C.ident → Ident → Unit
  compute_diab_file_enum : (Sections.SectionName → Int) → (String → Int) → (Unit → Unit) → Unit
  compute_gnu_file_enum : (String → Unit) → Unit
  exists_section : Sections.SectionName → Bool
  remove_unused : C.ident → Unit
  remove_unused_function : C.ident → Unit
  symbol_printed : String → Unit
  add_diab_info : Sections.SectionName → Int → Int → Int → Unit

/-- Lower-case source spelling retained as an alias for the record type. -/
abbrev implem := Implem

/-- CompCert's complete default implementation: every callback is a no-op,
    except `exists_section`, which conservatively answers `true`. -/
def default_implem : Implem where
  init := fun _ => ()
  atom_global := fun _ _ => ()
  set_composite_size := fun _ _ _ _ => ()
  set_member_atom := fun _ _ _ => ()
  set_member_offset := fun _ _ _ => ()
  set_bitfield_offset := fun _ _ _ _ _ => ()
  insert_global_declaration := fun _ _ => ()
  add_fun_addr := fun _ _ _ => ()
  generate_debug_info := fun _ _ => none
  all_files_iter := fun _ => ()
  insert_local_declaration := fun _ _ _ _ => ()
  atom_local_variable := fun _ _ => ()
  enter_scope := fun _ _ _ => ()
  enter_function_scope := fun _ _ => ()
  add_lvar_scope := fun _ _ _ => ()
  open_scope := fun _ _ _ => ()
  close_scope := fun _ _ _ => ()
  start_live_range := fun _ _ _ => ()
  end_live_range := fun _ _ => ()
  stack_variable := fun _ _ => ()
  add_label := fun _ _ _ => ()
  atom_parameter := fun _ _ _ => ()
  compute_diab_file_enum := fun _ _ _ => ()
  compute_gnu_file_enum := fun _ => ()
  exists_section := fun _ => true
  remove_unused := fun _ => ()
  remove_unused_function := fun _ => ()
  symbol_printed := fun _ => ()
  add_diab_info := fun _ _ _ _ => ()

instance : Inhabited Implem := ⟨default_implem⟩

/-! ## Explicit implementation state -/

/-- Explicit replacement for OCaml's `implem : implem ref`. -/
structure State : Type where
  implem : Implem := default_implem

def default_state : State := {}

instance : Inhabited State := ⟨default_state⟩

/-- Install a selected debug backend in the explicit state. -/
def set_implementation (impl : Implem) : State → State :=
  fun state => { state with implem := impl }

/-- State-passing API corresponding to the source module's forwarding
    functions.  Callback functions themselves keep the source's `unit`
    return type; their selected implementation is carried explicitly in the
    state. -/
abbrev M (α : Type) : Type := StateT State Id α

/-- Run a forwarding computation from an explicit implementation state. -/
def run (action : M α) (state : State := default_state) : α × State :=
  action.run state

/-- Read the currently selected implementation. -/
def current (state : State) : Implem := state.implem

/-- Change the selected implementation inside the forwarding monad. -/
def install (impl : Implem) : M Unit :=
  modify fun state => set_implementation impl state

private def forward (f : Implem → α) : M α := do
  let state ← get
  return f state.implem

/-! ## Forwarding API -/

def init_compile_unit (name : String) : M Unit :=
  forward fun impl => impl.init name

def atom_global (id : C.ident) (atom : Ident) : M Unit :=
  forward fun impl => impl.atom_global id atom

def set_composite_size (id : C.ident) (atom : Ident)
    (su : C.struct_or_union) (size : Option Int) : M Unit :=
  forward fun impl => impl.set_composite_size id atom su size

def set_member_atom (str_id : Ident) (field : String) (fld_id : Ident) : M Unit :=
  forward fun impl => impl.set_member_atom str_id field fld_id

def set_member_offset (str_id fld_id : Ident) (off : Int) : M Unit :=
  forward fun impl => impl.set_member_offset str_id fld_id off

def set_bitfield_offset (str_id fld_id : Ident)
    (bit_ofs byte_ofs size : Int) : M Unit :=
  forward fun impl => impl.set_bitfield_offset str_id fld_id bit_ofs byte_ofs size

def insert_global_declaration (env : Cparser.Env.t) (dec : C.globdecl) : M Unit :=
  forward fun impl => impl.insert_global_declaration env dec

def add_fun_addr (atom : Ident) (section_name : Sections.SectionName)
    (address : Int × Int) : M Unit :=
  forward fun impl => impl.add_fun_addr atom section_name address

def generate_debug_info (fun_atom : Ident → String) (var_name : String) : M (Option DebugEntries) :=
  forward fun impl => impl.generate_debug_info fun_atom var_name

def all_files_iter (f : String → Unit) : M Unit :=
  forward fun impl => impl.all_files_iter f

def insert_local_declaration (storage : C.storage) (id : C.ident)
    (ty : C.typ) (loc : C.location) : M Unit :=
  forward fun impl => impl.insert_local_declaration storage id ty loc

def atom_local_variable (id : C.ident) (atom : Ident) : M Unit :=
  forward fun impl => impl.atom_local_variable id atom

def enter_scope (parent_id id scope_id : Int) : M Unit :=
  forward fun impl => impl.enter_scope parent_id id scope_id

def enter_function_scope (function_id scope_id : Int) : M Unit :=
  forward fun impl => impl.enter_function_scope function_id scope_id

def add_lvar_scope (function_id : Int) (variable_id : C.ident) (scope_id : Int) : M Unit :=
  forward fun impl => impl.add_lvar_scope function_id variable_id scope_id

def open_scope (atom : Ident) (scope_id : Int) (label : Pos) : M Unit :=
  forward fun impl => impl.open_scope atom scope_id label

def close_scope (atom : Ident) (scope_id : Int) (label : Pos) : M Unit :=
  forward fun impl => impl.close_scope atom scope_id label

def start_live_range (atom : Ident × Ident) (label : Pos)
    (location : Int × BuiltinArg Int) : M Unit :=
  forward fun impl => impl.start_live_range atom label location

def end_live_range (atom : Ident × Ident) (label : Pos) : M Unit :=
  forward fun impl => impl.end_live_range atom label

def stack_variable (atom : Ident × Ident) (location : Int × BuiltinArg Int) : M Unit :=
  forward fun impl => impl.stack_variable atom location

def add_label (atom : Ident) (label : Pos) (source_label : Int) : M Unit :=
  forward fun impl => impl.add_label atom label source_label

def atom_parameter (function_id parameter_id : C.ident) (atom : Ident) : M Unit :=
  forward fun impl => impl.atom_parameter function_id parameter_id atom

def compute_diab_file_enum (end_label : Sections.SectionName → Int)
    (entry_label : String → Int) (line_entry : Unit → Unit) : M Unit :=
  forward fun impl => impl.compute_diab_file_enum end_label entry_label line_entry

def compute_gnu_file_enum (f : String → Unit) : M Unit :=
  forward fun impl => impl.compute_gnu_file_enum f

def exists_section (section_name : Sections.SectionName) : M Bool :=
  forward fun impl => impl.exists_section section_name

def remove_unused (id : C.ident) : M Unit :=
  forward fun impl => impl.remove_unused id

def remove_unused_function (id : C.ident) : M Unit :=
  forward fun impl => impl.remove_unused_function id

def symbol_printed (symbol : String) : M Unit :=
  forward fun impl => impl.symbol_printed symbol

def add_diab_info (section_name : Sections.SectionName) (line_start debug_info low_pc : Int) : M Unit :=
  forward fun impl => impl.add_diab_info section_name line_start debug_info low_pc

end Debug
end LCC
