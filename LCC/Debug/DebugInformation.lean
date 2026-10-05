/-
  LCC — Lean C Compiler
  Port of CompCert `debug/DebugInformation.ml` and `.mli`.

  The OCaml implementation stores the compiler-unit state in process-global
  refs and hash tables.  This port keeps the same information and update
  rules, but makes the state an explicit persistent value.  A source lookup
  that raised `Not_found` is exposed as `Option`; this keeps malformed or
  incomplete compiler units total without adding an unproved
  assumption.

  The OCaml module obtains the target's builtin typedef table and C printer
  through other mutable modules.  Those are explicit in `Dependencies`, so
  this isolated port does not fabricate a global builtin environment.
-/
import LCC.Common.AST
import LCC.Common.Sections
import LCC.Cparser.C
import LCC.Cparser.Cprint
import LCC.Cparser.Cutil
import LCC.Cparser.Env
import LCC.Debug.DebugTypes
import LCC.Debug.DwarfTypes

namespace LCC
namespace Debug
namespace DebugInformation

open C
open Cparser
open Cparser.Cutil
open DebugTypes
open Sections

/-! ## Persistent association tables -/

private def lookup [BEq α] (key : α) : List (α × β) → Option β
  | [] => none
  | (key', value) :: rest => if key == key' then some value else lookup key rest

private def add [BEq α] (key : α) (value : β) (table : List (α × β)) : List (α × β) :=
  (key, value) :: table

private def replace [BEq α] (key : α) (value : β) (table : List (α × β)) : List (α × β) :=
  (key, value) :: table.filter (fun entry => entry.1 != key)

private def remove [BEq α] (key : α) (table : List (α × β)) : List (α × β) :=
  table.filter (fun entry => entry.1 != key)

private def member [BEq α] (key : α) : List α → Bool
  | [] => false
  | x :: xs => key == x || member key xs

private def add_member [BEq α] (key : α) (xs : List α) : List α :=
  if member key xs then xs else key :: xs

/-- `Set.Make(String).add`, represented as an ordered duplicate-free list.
    Keeping the order here preserves the traversal order of the OCaml source
    for GNU file directives and Diab file-number allocation. -/
private def add_file_member (file : String) : List String → List String
  | [] => [file]
  | current :: rest =>
      if file == current then current :: rest
      else if file < current then file :: current :: rest
      else current :: add_file_member file rest

private def list_replace (condition : α → Bool) (f : α → α) : List α → List α
  | [] => []
  | x :: xs => (if condition x then f x else x) :: list_replace condition f xs

private def stamp (id : C.ident) : Int := Int.ofNat id.stamp

/-! ## Explicit external dependencies -/

/-- Dependencies which the original module read from mutable compiler tables. -/
structure Dependencies : Type where
  builtin_typedefs : List (String × C.typ) := []
  type_printer : C.typ → String := fun ty =>
    Cprint.typ { Cprint.defaultConfig with printDebugIdents := true } ty

def default_dependencies : Dependencies := {}

/-! ## State -/

/-- All mutable OCaml tables in `DebugInformation.ml`, represented persistently. -/
structure State : Type where
  next_id : Int := 0
  file_name : String := ""
  all_files : List String := []
  types : List (Int × debug_types) := []
  lookup_types : List (String × Int) := []
  definitions : List (Int × definition_type) := []
  stamp_to_definition : List (Int × Int) := []
  name_to_definition : List (String × Int) := []
  atom_to_definition : List (Ident × Int) := []
  local_variables : List (Int × local_information) := []
  stamp_to_local : List (Int × Int) := []
  scope_to_local : List ((Int × Int) × Int) := []
  atom_to_scope : List ((Ident × Int) × Int) := []
  var_locations : List ((Ident × Ident) × var_location) := []
  scope_ranges : List (Int × List scope_range) := []
  label_translation : List ((Ident × Pos) × Int) := []
  compilation_section_start : List (String × Int) := []
  compilation_section_end : List (String × Int) := []
  diab_additional : List (String × (Int × Int × SectionName)) := []
  file_numbers : List ((String × String) × Int) := []
  printed_symbols : List String := []
  dependencies : Dependencies := default_dependencies

def initial_state (dependencies : Dependencies := default_dependencies) : State :=
  { dependencies := dependencies }

instance : Inhabited State := ⟨initial_state⟩

/-! ## Source-compatible pure queries -/

def typ_to_string (ty : C.typ) : String :=
  default_dependencies.type_printer ty

def typ_to_string_with (dependencies : Dependencies) (ty : C.typ) : String :=
  dependencies.type_printer ty

def next_id (state : State) : Int × State :=
  (state.next_id, { state with next_id := state.next_id + 1 })

def get_type (state : State) (id : Int) : Option debug_types :=
  lookup id state.types

def fold_types (f : Int → debug_types → α → α) (initial : α) (state : State) : α :=
  state.types.foldl (fun acc entry => f entry.1 entry.2 acc) initial

def is_symbol_printed (state : State) (id : String) : Bool :=
  member id state.printed_symbols

def variable_location (state : State) (var function : Ident) : Option var_location :=
  lookup (var, function) state.var_locations

def translate_label (state : State) (function : Ident) (label : Pos) : Option Int :=
  lookup (function, label) state.label_translation

def get_scope_ranges (state : State) (id : Int) : Option (List scope_range) :=
  lookup id state.scope_ranges

def get_local_variable (state : State) (id : Int) : Option local_information :=
  lookup id state.local_variables

def diab_file_loc (state : State) (file line : String) : Option Int :=
  lookup (file, line) state.file_numbers

def section_start (state : State) (name : String) : Option Int :=
  lookup name state.compilation_section_start

def fold_section_start (f : String → Int → α → α) (initial : α) (state : State) : α :=
  state.compilation_section_start.foldl (fun acc entry => f entry.1 entry.2 acc) initial

def section_end (state : State) (name : String) : Option Int :=
  lookup name state.compilation_section_end

def diab_additional_section (state : State) (name : String) : Option (Int × Int) :=
  match lookup name state.diab_additional with
  | some (line_start, debug_start, _) => some (line_start, debug_start)
  | none => none

def file_name (state : State) : String := state.file_name

def fold_definitions (f : Int → definition_type → α → α) (initial : α) (state : State) : α :=
  state.definitions.foldl (fun acc entry => f entry.1 entry.2 acc) initial

/-! ## Type collection -/

private def stripped (ty : C.typ) : C.typ :=
  strip_attributes_type ty [.AConst, .AVolatile]

private def find_type (state : State) (ty : C.typ) : Option Int :=
  lookup (state.dependencies.type_printer (stripped ty)) state.lookup_types

private def builtin_type (state : State) (id : C.ident) : Option C.typ :=
  (state.dependencies.builtin_typedefs.find? (fun entry => entry.1 == id.name)).map Prod.snd

private def array_shape : List (Option Int) → C.typ → C.typ × List (Option Int)
  | sizes, .TArray child size _ => array_shape (size :: sizes) child
  | sizes, ty => (ty, sizes.reverse)

private def insert_type_entry (type_info : debug_types) (ty : C.typ) (state : State) : Int × State :=
  let id_state := next_id state
  let id := id_state.1
  let state := id_state.2
  let name := state.dependencies.type_printer ty
  (id, { state with
    types := add id type_info state.types
    lookup_types := add name id state.lookup_types })

/- The collector's recursive walk crosses nested C types, function parameter
   lists, and attribute lists.  The generated structural representation is a
   total, conservative bound for all of those finite subterms, so the public
   entry point does not depend on an arbitrary machine-sized constant. -/
private def typFuelSize (ty : C.typ) : Nat :=
  (reprStr ty).length + 1

/- A fuel parameter makes the mutually recursive type/attribute walk total.
   It is initialized from the structural size of the input, so every recursive
   descent through a finite C type has enough fuel without an untrusted
   declaration or non-terminating definition. -/
private def type_aux : Nat → C.typ → State → Int × State
  | 0, _, state => insert_type_entry .Void (.TVoid []) state
  | fuel + 1, ty, state =>
      let ty := stripped ty
      match find_type state ty with
      | some id => (id, state)
      | none =>
          match ty with
          | .TVoid _ => insert_type_entry .Void ty state
          | .TInt kind _ => insert_type_entry (.IntegerType { int_kind := kind }) ty state
          | .TFloat kind _ => insert_type_entry (.FloatType { float_kind := kind }) ty state
          | .TPtr child _ =>
              let (id, state) := attr_aux fuel child state
              insert_type_entry (.PointerType { pts := id }) ty state
          | .TArray child size _ =>
              let (base, sizes) := array_shape [size] child
              let (id, state) := attr_aux fuel base state
              insert_type_entry
                (.ArrayType { arr_type := id, arr_size := sizes.map (Option.map I64.repr) }) ty state
          | .TFun ret params _ _ =>
              let (param_info, state) := match params with
                | none => ([], state)
                | some params =>
                    params.foldl (fun (acc : List parameter_type × State)
                                      (param : C.ident × C.typ) =>
                      let (items, current) := acc
                      let (id, current) := attr_aux fuel param.2 current
                      (items ++ [({ param_type := id, param_name := param.1.name } : parameter_type)], current))
                      ([], state)
              let (return_type, state) :=
                match ret with
                | .TVoid _ => (none, state)
                | _ =>
                    let (id, state) := attr_aux fuel ret state
                    (some id, state)
              insert_type_entry
                (.FunctionType { fun_type_return_type := return_type
                                 fun_type_prototyped := params.isSome
                                 fun_type_params := param_info }) ty state
          | .TNamed id _ =>
              let (target, state) := match builtin_type state id with
                | none => (none, state)
                | some target =>
                    let target_state := attr_aux fuel target state
                    (some target_state.1, target_state.2)
              insert_type_entry
                (.Typedef { td_file_loc := none, td_name := id.name, typ := target }) ty state
          | .TStruct id _ =>
              insert_type_entry
                (.CompositeType { ct_name := id.name, ct_sou := .Struct
                                  ct_file_loc := none, ct_members := []
                                  ct_declaration := true, ct_sizeof := none }) ty state
          | .TUnion id _ =>
              insert_type_entry
                (.CompositeType { ct_name := id.name, ct_sou := .Union
                                  ct_file_loc := none, ct_members := []
                                  ct_declaration := true, ct_sizeof := none }) ty state
          | .TEnum id _ =>
              insert_type_entry
                (.EnumType { enum_name := id.name, enum_byte_size := none
                             enum_file_loc := none, enum_enumerators := [] }) ty state

where
  attr_aux : Nat → C.typ → State → Int × State
  | 0, _, state => insert_type_entry .Void (.TVoid []) state
  | fuel + 1, ty, state =>
      match find_type state ty with
      | some id => (id, state)
      | none =>
          match strip_last_attribute ty with
          | (some .AConst, child) =>
              let (id, state) := attr_aux fuel child state
              insert_type_entry (.ConstType { cst_type := id }) ty state
          | (some .AVolatile, child) =>
              let (id, state) := attr_aux fuel child state
              insert_type_entry (.VolatileType { vol_type := id }) ty state
          | (some .ARestrict, child)
          | (some (.AAlignas _), child)
          | (some (.Attr _ _), child) => attr_aux fuel child state
          | (none, child) => type_aux fuel child state
def insert_type (ty : C.typ) (state : State) : Int × State :=
  type_aux (typFuelSize ty + 1) ty state

private def update_type (id : Int) (f : debug_types → Option debug_types) (state : State) : State :=
  match lookup id state.types with
  | some old =>
      match f old with
      | some new => { state with types := replace id new state.types }
      | none => state
  | none => state

private def gen_comp_typ : C.struct_or_union → C.ident → C.attributes → C.typ
  | .Struct => fun id attrs => .TStruct id attrs
  | .Union => fun id attrs => .TUnion id attrs

private def replace_composite (id : Int) (f : composite_type → composite_type)
    (state : State) : State :=
  update_type id (fun type_info =>
    match type_info with
    | .CompositeType comp => some (.CompositeType (f comp))
    | _ => none) state

private def replace_enum (id : Int) (f : enum_type → enum_type) (state : State) : State :=
  update_type id (fun type_info =>
    match type_info with
    | .EnumType enum => some (.EnumType (f enum))
    | _ => none) state

private def replace_typedef (id : Int) (f : typedef → typedef) (state : State) : State :=
  update_type id (fun type_info =>
    match type_info with
    | .Typedef td => some (.Typedef (f td))
    | _ => none) state

/-! ## Definition and local-variable bookkeeping -/

private def update_definition (id : Int)
    (f : definition_type → Option definition_type) (state : State) : State :=
  match lookup id state.definitions with
  | some old =>
      match f old with
      | some new => { state with definitions := replace id new state.definitions }
      | none => state
  | none => state

private def find_global_variable (state : State) (source_id : Int) :
    Option (Int × global_variable_information) :=
  match lookup source_id state.stamp_to_definition with
  | none => none
  | some id =>
      match lookup id state.definitions with
      | some (.GlobalVariable v) => some (id, v)
      | _ => none

private def find_function_stamp (state : State) (source_id : Int) :
    Option (Int × function_information) :=
  match lookup source_id state.stamp_to_definition with
  | none => none
  | some id =>
      match lookup id state.definitions with
      | some (.Function function) => some (id, function)
      | _ => none

private def find_function_atom (state : State) (atom : Ident) :
    Option (Int × function_information) :=
  match lookup atom state.atom_to_definition with
  | none => none
  | some id =>
      match lookup id state.definitions with
      | some (.Function function) => some (id, function)
      | _ => none

private def find_local_stamp (state : State) (source_id : Int) :
    Option (Int × local_variable_information) :=
  match lookup source_id state.stamp_to_local with
  | none => none
  | some id =>
      match lookup id state.local_variables with
      | some (.LocalVariable v) => some (id, v)
      | _ => none

private def find_scope (state : State) (function_id scope_id : Int) :
    Option (Int × scope_information) :=
  match lookup (function_id, scope_id) state.scope_to_local with
  | none => none
  | some id =>
      match lookup id state.local_variables with
      | some (.Scope scope) => some (id, scope)
      | _ => none

private def add_file (file : String) (state : State) : State :=
  { state with all_files := add_file_member file state.all_files }

#guard
  let state := add_file "m.c" (add_file "z.c" (add_file "a.c" initial_state))
  (add_file "m.c" state).all_files == ["a.c", "m.c", "z.c"]

private def replace_global_variable (id : Int) (v : global_variable_information)
    (state : State) : State :=
  update_definition id (fun _ => some (.GlobalVariable v)) state

private def replace_function (id : Int) (function : function_information)
    (state : State) : State :=
  update_definition id (fun _ => some (.Function function)) state

private def replace_local_variable (id : Int) (v : local_variable_information)
    (state : State) : State :=
  match lookup id state.local_variables with
  | some (.LocalVariable _) =>
      { state with local_variables := replace id (.LocalVariable v) state.local_variables }
  | _ => state

private def replace_scope (id : Int) (scope : scope_information) (state : State) : State :=
  match lookup id state.local_variables with
  | some (.Scope _) =>
      { state with local_variables := replace id (.Scope scope) state.local_variables }
  | _ => state

private def alloc_definition (definition : definition_type) (source_id : Int)
    (state : State) : State :=
  let id_state := next_id state
  let id := id_state.1
  let state := id_state.2
  { state with
    definitions := add id definition state.definitions
    stamp_to_definition := add source_id id state.stamp_to_definition }

private def alloc_local (information : local_information) (source_id : Int)
    (state : State) : State :=
  let id_state := next_id state
  let id := id_state.1
  let state := id_state.2
  { state with
    local_variables := add id information state.local_variables
    stamp_to_local := add source_id id state.stamp_to_local }

private def member_has_atom (atom : Ident) (field : composite_field) : Bool :=
  match field.cfd_atom with
  | some field_atom => field_atom == atom
  | none => false

def remove_unused (id : C.ident) (state : State) : State :=
  match lookup (stamp id) state.stamp_to_definition with
  | none => state
  | some debug_id =>
      match lookup debug_id state.definitions with
      | some (.Function _) => state
      | some _ =>
          { state with
            definitions := remove debug_id state.definitions
            stamp_to_definition := remove (stamp id) state.stamp_to_definition }
      | none => state

def remove_unused_function (id : C.ident) (state : State) : State :=
  match lookup (stamp id) state.stamp_to_definition with
  | none => state
  | some debug_id =>
      { state with
        definitions := remove debug_id state.definitions
        stamp_to_definition := remove (stamp id) state.stamp_to_definition }

/-! ## Global declarations -/

def insert_global_declaration (env : Env.t) (dec : C.globdecl) (state : State) : State :=
  let state := add_file dec.gloc.1 state
  match dec.gdesc with
  | .Gdecl declaration =>
      if !is_function_type env declaration.ty then
        match lookup (stamp declaration.id) state.stamp_to_definition with
        | none =>
            let at_decl := match declaration.sto, declaration.init with
              | .Storage_extern, none => true
              | _, _ => false
            let external := match declaration.sto with
              | .Storage_extern => true
              | .Storage_static => false
              | _ => true
            let type_state := insert_type declaration.ty state
            let type_id := type_state.1
            let state := type_state.2
            alloc_definition
              (.GlobalVariable
                { gvar_name := declaration.id.name
                  gvar_atom := none
                  gvar_file_loc := dec.gloc
                  gvar_declaration := at_decl
                  gvar_external := external
                  gvar_type := type_id })
              (stamp declaration.id) state
        | some _ =>
            if declaration.init.isSome || declaration.sto != .Storage_extern then
              match find_global_variable state (stamp declaration.id) with
              | some (debug_id, v) =>
                  replace_global_variable debug_id { v with gvar_declaration := false } state
              | none => state
            else state
      else
        let id_state := match lookup declaration.id.name state.name_to_definition with
          | some id => (id, state)
          | none =>
              let fresh := next_id state
              (fresh.1, { fresh.2 with
                name_to_definition := add declaration.id.name fresh.1 state.name_to_definition })
        { id_state.2 with
          stamp_to_definition := add (stamp declaration.id) id_state.1 id_state.2.stamp_to_definition }
  | .Gfundef function =>
      let (return_type, state) := match function.fd_ret with
        | .TVoid _ => (none, state)
        | _ =>
            let type_state := insert_type function.fd_ret state
            (some type_state.1, type_state.2)
      let (parameters, state) := function.fd_params.foldl
        (fun (acc : List parameter_information × State) (parameter : C.ident × C.typ) =>
          let (parameters, state) := acc
          let type_state := insert_type parameter.2 state
          (parameters ++ [{ parameter_name := parameter.1.name
                            parameter_ident := stamp parameter.1
                            parameter_atom := none
                            parameter_type := type_state.1 }], type_state.2))
        ([], state)
      let external := function.fd_storage != .Storage_static
      let info : function_information :=
        { fun_name := function.fd_name.name
          fun_atom := none
          fun_file_loc := dec.gloc
          fun_external := external
          fun_return_type := return_type
          fun_vararg := function.fd_vararg
          fun_parameter := parameters
          fun_low_pc := none
          fun_high_pc := none
          fun_scope := none }
      let id_state := match lookup function.fd_name.name state.name_to_definition with
        | some id => (id, state)
        | none =>
            let fresh := next_id state
            (fresh.1, { fresh.2 with
              name_to_definition := add function.fd_name.name fresh.1 state.name_to_definition })
      { id_state.2 with
        stamp_to_definition := add (stamp function.fd_name) id_state.1 id_state.2.stamp_to_definition
        definitions := add id_state.1 (.Function info) id_state.2.definitions }
  | .Gcompositedecl su id attrs =>
      let type_state := insert_type (gen_comp_typ su id attrs) state
      let state := type_state.2
      match find_type state (gen_comp_typ su id []) with
      | some debug_id =>
          replace_composite debug_id (fun comp =>
            if comp.ct_file_loc.isNone then { comp with ct_file_loc := some dec.gloc } else comp) state
      | none => state
  | .Gcompositedef su id attrs fields =>
      let type_state := insert_type (gen_comp_typ su id attrs) state
      let state := type_state.2
      match find_type state (gen_comp_typ su id []) with
      | none => state
      | some debug_id =>
          let fields := fields.filter (fun field => field.fld_name != "")
          let (debug_fields, state) := fields.foldl
            (fun (acc : List composite_field × State) (field : C.field) =>
              let (fields, state) := acc
              let type_state := insert_type field.fld_typ state
              (fields ++ [{ cfd_name := field.fld_name
                            cfd_atom := none
                            cfd_anon := field.fld_anonymous
                            cfd_typ := type_state.1
                            cfd_bit_size := field.fld_bitfield
                            cfd_bit_offset := none
                            cfd_byte_offset := none
                            cfd_byte_size := none }], type_state.2))
            ([], state)
          replace_composite debug_id (fun comp =>
            { comp with
              ct_file_loc := if comp.ct_file_loc.isNone then some dec.gloc else comp.ct_file_loc
              ct_members := debug_fields
              ct_declaration := false }) state
  | .Gtypedef id ty =>
      let named_state := insert_type (.TNamed id []) state
      let type_state := insert_type ty named_state.2
      match find_type type_state.2 (.TNamed id []) with
      | some debug_id =>
          replace_typedef debug_id
            (fun typedef => { typedef with td_file_loc := some dec.gloc, typ := some type_state.1 })
            type_state.2
      | none => type_state.2
  | .Genumdef id attrs items =>
      let type_state := insert_type (.TEnum id attrs) state
      match find_type type_state.2 (.TEnum id []) with
      | none => type_state.2
      | some debug_id =>
          let enumerators := items.map (fun item : C.enumerator =>
            ({ e_name := item.1.name, e_const := I64.repr item.2.1 } : DebugTypes.enumerator))
          replace_enum debug_id
            (fun enum => { enum with enum_file_loc := some dec.gloc, enum_enumerators := enumerators })
            type_state.2
  | .Gpragma _ => state

private def global_declaration_flags (storage : C.storage) (initializer : Option C.init) :
    Option (Bool × Bool) :=
  let source_id : C.ident := { name := "g", stamp := 1 }
  let declaration : C.globdecl :=
    { gdesc := .Gdecl (.mk storage source_id (.TInt .IInt []) initializer)
      gloc := ("test.c", 1) }
  let state := insert_global_declaration Env.empty declaration initial_state
  (find_global_variable state (stamp source_id)).map fun entry =>
    (entry.2.gvar_declaration, entry.2.gvar_external)

#guard global_declaration_flags .Storage_extern (some default) = some (false, true)
#guard global_declaration_flags .Storage_extern none = some (true, true)
#guard global_declaration_flags .Storage_static (some default) = some (false, false)
#guard global_declaration_flags .Storage_default (some default) = some (false, true)

/-! ## Atoms, fields, functions, locals, and scopes -/

def set_member_atom (str_id : Ident) (field_name : String) (field_id : Ident)
    (state : State) : State :=
  match lookup str_id state.atom_to_definition with
  | none => state
  | some debug_id =>
      replace_composite debug_id (fun comp =>
        { comp with ct_members := (list_replace
            (fun field => field.cfd_name == field_name)
            (fun field => { field with cfd_atom := some field_id }) comp.ct_members) }) state

def set_member_offset (str_id field_id : Ident) (offset : Int) (state : State) : State :=
  match lookup str_id state.atom_to_definition with
  | none => state
  | some debug_id =>
      replace_composite debug_id (fun comp =>
        { comp with ct_members := (list_replace
            (member_has_atom field_id)
            (fun field => { field with cfd_byte_offset := some offset }) comp.ct_members) }) state

def set_composite_size (composite : C.ident) (intern_name : Ident)
    (sou : C.struct_or_union) (size : Option Int) (state : State) : State :=
  match find_type state (gen_comp_typ sou composite []) with
  | none => state
  | some debug_id =>
      replace_composite debug_id (fun comp => { comp with ct_sizeof := size })
        { state with atom_to_definition := add intern_name debug_id state.atom_to_definition }

def set_bitfield_offset (str_id field_id : Ident) (bit_ofs byte_ofs size : Int)
    (state : State) : State :=
  match lookup str_id state.atom_to_definition with
  | none => state
  | some debug_id =>
      replace_composite debug_id (fun comp =>
        { comp with ct_members := (list_replace
            (member_has_atom field_id)
            (fun field =>
              { cfd_name := field.cfd_name
                cfd_atom := field.cfd_atom
                cfd_anon := field.cfd_anon
                cfd_typ := field.cfd_typ
                cfd_bit_size := field.cfd_bit_size
                cfd_bit_offset := some bit_ofs
                cfd_byte_offset := some byte_ofs
                cfd_byte_size := some size }) comp.ct_members) }) state

def atom_global (id : C.ident) (atom : Ident) (state : State) : State :=
  match find_function_stamp state (stamp id), find_global_variable state (stamp id) with
  | some (debug_id, function), _ =>
      let atom_scopes := state.scope_to_local.foldl
        (fun table entry =>
          if entry.1.1 == stamp id then add (atom, entry.1.2) entry.2 table else table)
        state.atom_to_scope
      { replace_function debug_id { function with fun_atom := some atom } state with
        atom_to_definition := add atom debug_id state.atom_to_definition
        atom_to_scope := atom_scopes }
  | none, some (debug_id, v) =>
      replace_global_variable debug_id { v with gvar_atom := some atom } state
  | none, none => state

def atom_parameter (function_id parameter_id : C.ident) (atom : Ident)
    (state : State) : State :=
  match find_function_stamp state (stamp function_id) with
  | none => state
  | some (debug_id, function) =>
      let parameters := list_replace
        (fun parameter => parameter.parameter_ident == stamp parameter_id)
        (fun parameter => { parameter with parameter_atom := some atom }) function.fun_parameter
      replace_function debug_id { function with fun_parameter := parameters } state

def add_fun_addr (atom : Ident) (address : Int × Int) (state : State) : State :=
  match find_function_atom state atom with
  | some (debug_id, function) =>
      replace_function debug_id
        { function with fun_high_pc := some address.1, fun_low_pc := some address.2 } state
  | none => state

def atom_local_variable (id : C.ident) (atom : Ident) (state : State) : State :=
  match find_local_stamp state (stamp id) with
  | some (debug_id, v) =>
      replace_local_variable debug_id { v with lvar_atom := some atom } state
  | none => state

def add_lvar_scope (function_id : Int) (variable_id : C.ident) (scope_id : Int)
    (state : State) : State :=
  match find_scope state function_id scope_id, find_local_stamp state (stamp variable_id) with
  | some (debug_id, scope), some (variable_id, _) =>
      replace_scope debug_id { scope with scope_variables := variable_id :: scope.scope_variables } state
  | _, _ => state

def insert_local_declaration (storage : C.storage) (id : C.ident) (ty : C.typ)
    (loc : C.location) (state : State) : State :=
  let type_state := insert_type ty (add_file loc.1 state)
  let v : local_variable_information :=
    { lvar_name := id.name
      lvar_atom := none
      lvar_file_loc := loc
      lvar_type := type_state.1
      lvar_static := storage == .Storage_static }
  alloc_local (.LocalVariable v) (stamp id) type_state.2

private def new_scope (function_id scope_id : Int) (state : State) : Int × State :=
  let id_state := next_id state
  let id := id_state.1
  let state := id_state.2
  (id, { state with
    local_variables := add id (.Scope { scope_variables := [] }) state.local_variables
    scope_to_local := add (function_id, scope_id) id state.scope_to_local })

def enter_function_scope (function_id scope_id : Int) (state : State) : State :=
  let scope_state := new_scope function_id scope_id state
  match find_function_stamp scope_state.2 function_id with
  | some (debug_id, function) =>
      replace_function debug_id { function with fun_scope := some scope_state.1 } scope_state.2
  | none => scope_state.2

def enter_scope (function_id parent_id scope_id : Int) (state : State) : State :=
  let scope_state := new_scope function_id scope_id state
  match find_scope scope_state.2 function_id parent_id with
  | some (debug_id, scope) =>
      replace_scope debug_id
        { scope with scope_variables := scope_state.1 :: scope.scope_variables } scope_state.2
  | none => scope_state.2

/-! ## Source locations and linker sections -/

def add_label (atom : Ident) (label : Pos) (source_label : Int) (state : State) : State :=
  { state with label_translation := add (atom, label) source_label state.label_translation }

def open_scope (atom : Ident) (scope_id : Int) (label : Pos) (state : State) : State :=
  match lookup (atom, scope_id) state.atom_to_scope with
  | none => state
  | some debug_id =>
      let old_ranges := (lookup debug_id state.scope_ranges).getD []
      let range : scope_range := { start_addr := some label, end_addr := none }
      { state with scope_ranges := replace debug_id (range :: old_ranges) state.scope_ranges }

def close_scope (atom : Ident) (scope_id : Int) (label : Pos) (state : State) : State :=
  match lookup (atom, scope_id) state.atom_to_scope with
  | none => state
  | some debug_id =>
      match (lookup debug_id state.scope_ranges).getD [] with
      | [] => state
      | range :: rest =>
          let ranges := if range.start_addr == some label then rest
            else { range with end_addr := some label } :: rest
          { state with scope_ranges := replace debug_id ranges state.scope_ranges }

def start_live_range (function var : Ident) (label : Pos)
    (location : Int × BuiltinArg Int) (state : State) : State :=
  match lookup (function, var) state.var_locations with
  | some (.FunctionLoc _) => state
  | some (.RangeLoc ranges) =>
      let range : var_range :=
        { range_start := some label, range_end := none, var_loc := location }
      { state with var_locations := (replace (function, var)
          (.RangeLoc (range :: ranges)) state.var_locations) }
  | none =>
      let range : var_range :=
        { range_start := some label, range_end := none, var_loc := location }
      { state with var_locations := (add (function, var)
          (.RangeLoc [range]) state.var_locations) }

def end_live_range (function var : Ident) (label : Pos) (state : State) : State :=
  match lookup (function, var) state.var_locations with
  | some (.RangeLoc (range :: rest)) =>
      if range.range_end.isNone then
        { state with var_locations := (replace (function, var)
            (.RangeLoc ({ range with range_end := some label } :: rest)) state.var_locations) }
      else state
  | _ => state

def stack_variable (function var : Ident) (location : Int × BuiltinArg Int)
    (state : State) : State :=
  { state with var_locations := add (function, var) (.FunctionLoc location) state.var_locations }

private def section_to_string : SectionName → String
  | .Section_user name _ _ => name
  | _ => ".text"

def add_diab_info (sec : SectionName) (addr1 add2 addr3 : Int) (state : State) : State :=
  let name := section_to_string sec
  { state with
    compilation_section_start := add name addr3 state.compilation_section_start
    diab_additional := add name (addr1, add2, sec) state.diab_additional }

def diab_add_fun_addr (atom : Ident) (_section : SectionName) (address : Int × Int)
    (state : State) : State :=
  add_fun_addr atom address state

def gnu_add_fun_addr (atom : Ident) (sec : SectionName) (address : Int × Int)
    (state : State) : State :=
  let name := section_to_string sec
  let state := if (lookup name state.compilation_section_start).isNone then
      { state with compilation_section_start := add name address.2 state.compilation_section_start }
    else state
  add_fun_addr atom address
    { state with compilation_section_end := replace name address.1 state.compilation_section_end }

def exists_section (sec : SectionName) (state : State) : Bool :=
  (lookup (section_to_string sec) state.compilation_section_start).isSome

def compute_diab_file_enum (end_label : SectionName → Int) (entry_label : String → Int)
    (line_end : Unit → Unit) (state : State) : State :=
  state.diab_additional.foldl (fun state entry =>
    let sec := entry.1
    let section_name := entry.2.2.2
    let state := { state with compilation_section_end :=
      (add sec (end_label section_name) state.compilation_section_end) }
    let state := state.all_files.foldl (fun state file =>
      { state with file_numbers := add (sec, file) (entry_label file) state.file_numbers }) state
    let _ := line_end ()
    state) state

def compute_gnu_file_enum (f : String → Unit) (state : State) : State :=
  let _ := state.all_files.map f
  state

def all_files_iter (f : String → Unit) (state : State) : State :=
  let _ := state.all_files.map f
  state

def symbol_printed (id : String) (state : State) : State :=
  { state with printed_symbols := add_member id state.printed_symbols }

def init (name : String) (state : State) : State :=
  { next_id := 0
    file_name := name
    all_files := [name]
    types := []
    lookup_types := []
    definitions := []
    stamp_to_definition := []
    name_to_definition := []
    atom_to_definition := []
    local_variables := []
    stamp_to_local := []
    scope_to_local := []
    atom_to_scope := []
    var_locations := []
    scope_ranges := []
    label_translation := []
    compilation_section_start := []
    compilation_section_end := []
    diab_additional := []
    file_numbers := []
    printed_symbols := []
    dependencies := state.dependencies }

/-! ## Explicit implementation record -/

/-- A state-passing action.  This is the explicit-state counterpart of the
    callback functions in `Debug.implem`; no callback closes over a mutable
    table. -/
abbrev M (α : Type) := State → α × State

def run (action : M α) (state : State := initial_state) : α × State := action state

private def update (f : State → State) : M Unit :=
  fun state => ((), f state)

private def query (f : State → α) : M α :=
  fun state => (f state, state)

/-- State-passing implementation of the complete collector interface. -/
structure Implem : Type where
  init : String → M Unit
  atom_global : C.ident → Ident → M Unit
  set_composite_size : C.ident → Ident → C.struct_or_union → Option Int → M Unit
  set_member_atom : Ident → String → Ident → M Unit
  set_member_offset : Ident → Ident → Int → M Unit
  set_bitfield_offset : Ident → Ident → Int → Int → Int → M Unit
  insert_global_declaration : Env.t → C.globdecl → M Unit
  add_fun_addr : Ident → SectionName → Int × Int → M Unit
  generate_debug_info : (Ident → String) → String → M (Option DwarfTypes.debug_entries)
  all_files_iter : (String → Unit) → M Unit
  insert_local_declaration : C.storage → C.ident → C.typ → C.location → M Unit
  atom_local_variable : C.ident → Ident → M Unit
  enter_scope : Int → Int → Int → M Unit
  enter_function_scope : Int → Int → M Unit
  add_lvar_scope : Int → C.ident → Int → M Unit
  open_scope : Ident → Int → Pos → M Unit
  close_scope : Ident → Int → Pos → M Unit
  start_live_range : Ident × Ident → Pos → Int × BuiltinArg Int → M Unit
  end_live_range : Ident × Ident → Pos → M Unit
  stack_variable : Ident × Ident → Int × BuiltinArg Int → M Unit
  add_label : Ident → Pos → Int → M Unit
  atom_parameter : C.ident → C.ident → Ident → M Unit
  compute_diab_file_enum : (SectionName → Int) → (String → Int) → (Unit → Unit) → M Unit
  compute_gnu_file_enum : (String → Unit) → M Unit
  exists_section : SectionName → M Bool
  remove_unused : C.ident → M Unit
  remove_unused_function : C.ident → M Unit
  symbol_printed : String → M Unit
  add_diab_info : SectionName → Int → Int → Int → M Unit

abbrev implem := Implem

/- The source `default_debug` leaves DWARF generation, function-address
  callbacks, and Diab section callbacks disabled; the collection callbacks
  update the explicit state exactly as in the OCaml record. -/
def default_debug : Implem where
  init := fun name => update (DebugInformation.init name)
  atom_global := fun id atom => update (atom_global id atom)
  set_composite_size := fun id atom su size => update (set_composite_size id atom su size)
  set_member_atom := fun str_id field fld_id => update (set_member_atom str_id field fld_id)
  set_member_offset := fun str_id fld_id offset => update (set_member_offset str_id fld_id offset)
  set_bitfield_offset := fun str_id fld_id bit_ofs byte_ofs size =>
    update (set_bitfield_offset str_id fld_id bit_ofs byte_ofs size)
  insert_global_declaration := fun env dec => update (insert_global_declaration env dec)
  add_fun_addr := fun _ _ _ => update id
  generate_debug_info := fun _ _ => query (fun _ => none)
  all_files_iter := fun f => update (all_files_iter f)
  insert_local_declaration := fun storage id ty loc =>
    update (insert_local_declaration storage id ty loc)
  atom_local_variable := fun id atom => update (atom_local_variable id atom)
  enter_scope := fun function_id parent_id scope_id =>
    update (enter_scope function_id parent_id scope_id)
  enter_function_scope := fun function_id scope_id => update (enter_function_scope function_id scope_id)
  add_lvar_scope := fun function_id variable_id scope_id =>
    update (add_lvar_scope function_id variable_id scope_id)
  open_scope := fun atom scope_id label => update (open_scope atom scope_id label)
  close_scope := fun atom scope_id label => update (close_scope atom scope_id label)
  start_live_range := fun (function, var) label location =>
    update (start_live_range function var label location)
  end_live_range := fun (function, var) label => update (end_live_range function var label)
  stack_variable := fun (function, var) location =>
    update (stack_variable function var location)
  add_label := fun atom label source_label => update (add_label atom label source_label)
  atom_parameter := fun function_id parameter_id atom =>
    update (atom_parameter function_id parameter_id atom)
  compute_diab_file_enum := fun end_label entry_label line_end =>
    update (compute_diab_file_enum end_label entry_label line_end)
  compute_gnu_file_enum := fun f => update (compute_gnu_file_enum f)
  exists_section := fun sec => query (exists_section sec)
  remove_unused := fun id => update (remove_unused id)
  remove_unused_function := fun id => update (remove_unused_function id)
  symbol_printed := fun symbol => update (symbol_printed symbol)
  add_diab_info := fun _sec _line_start _debug_info _low_pc =>
    update (fun state => state)

end DebugInformation
end Debug
end LCC
