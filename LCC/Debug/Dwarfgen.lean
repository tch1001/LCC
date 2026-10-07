/-
  LCC — Lean C Compiler
  Port of CompCert `debug/Dwarfgen.ml`.

  The OCaml generator consumes the mutable tables maintained by
  `DebugInformation`.  Lean exposes the required read-only surface as
  `Information`; `DebugInformationAdapter` supplies the persistent-state
  adapter without recreating mutable global tables.

  All counters, the subrange-type cache, the current section base, and the
  GNU string table are explicit in `State`.  Missing table entries and target
  services are reported through `Except String`; no assertion or invented
  value is used.
-/
import LCC.Common.AST
import LCC.Common.Sections
import LCC.Cparser.C
import LCC.Debug.DebugTypes
import LCC.Debug.DwarfTypes
import LCC.Debug.DwarfUtil

namespace LCC
namespace Debug
namespace Dwarfgen

open C
open DwarfTypes
open DebugTypes
open DwarfUtil

/-! ## Explicit boundaries for the missing DebugInformation and target code -/

/-- Target-dependent conversion of source file locations and strings. -/
structure Target : Type where
  file_loc : C.location → Option DwarfTypes.file_loc
  diab_file_number : String → String → Option Int
  gnu_file_loc : C.location → Option DwarfTypes.file_loc
  string_entry : String → DwarfTypes.string_const

/-- Configuration and target callbacks used by the source generator. -/
structure Configuration : Type where
  char_signed : Bool
  sizeof_ikind : C.ikind → Int
  sizeof_fkind : C.fkind → Int
  sizeof_size_t : Int
  size_t_ikind : C.ikind
  enum_ikind : C.ikind
  type_name : C.typ → String
  system : String
  cwd : String
  product_name : String
  option_gdepth : Int
  option_gdwarf : Int
  /-- Convert a target stack offset to the DWARF `Int32` representation. -/
  stack_offset : Ptrofs → Int32

/--
  Read-only shape of the tables consumed from CompCert's
  `DebugInformation`.  Lists are used for the two fold operations so the
  eventual mutable-table port can preserve its own enumeration policy.
 -/
structure Information : Type where
  file_name : String
  types : List (reference × debug_types)
  definitions : List (reference × definition_type)
  get_type : reference → Option debug_types
  variable_location : DwarfTypes.atom → DwarfTypes.atom → Option var_location
  translate_label : DwarfTypes.atom → DwarfTypes.positive → Option Int
  get_scope_ranges : reference → Option (List scope_range)
  get_local_variable : reference → Option local_information
  /-- A finite bound supplied by the table adapter for nested local scopes. -/
  local_entry_fuel : Nat
  section_start : String → Option Int
  section_end : String → Option Int
  section_starts : List (String × Int)
  diab_additional_section : String → Option (Int × Int)
  section_of_atom : DwarfTypes.atom → String
  atom_name : DwarfTypes.atom → String
  is_symbol_printed : String → Bool

/-- Explicit state replacing the OCaml refs in `Dwarfgenaux` and its wrappers. -/
structure State : Type where
  next_id : Int := 0
  subrange_type : Option Int := none
  current_section_start : Option Int := none
  gnu_string_table : List (String × Int) := []

abbrev GenM (α : Type) := StateT State (Except String) α

def initial_state : State := {}

def run (action : GenM α) (state : State := initial_state) :
    Except String (α × State) :=
  action.run state

private def fail {α : Type} (message : String) : GenM α :=
  throw message

private def require {α : Type} (value : Option α) (message : String) : GenM α :=
  match value with
  | some value => pure value
  | none => fail message

private def next_id : GenM Int :=
  modifyGet fun state =>
    (state.next_id, { state with next_id := state.next_id + 1 })

private def get_subrange_type : GenM Int := do
  let state ← get
  match state.subrange_type with
  | some id => pure id
  | none =>
      let id ← next_id
      modify fun state => { state with subrange_type := some id }
      pure id

private def set_current_section_start (value : Option Int) : GenM Unit :=
  modify fun state => { state with current_section_start := value }

private def get_current_section_start : GenM (Option Int) :=
  return (← get).current_section_start

/-! ## Small pure helpers -/

private def get_opt {α : Type} (value : Option α) (what : String) : GenM α :=
  require value ("Dwarfgen: missing " ++ what)

private def mem_int (value : Int) (values : List Int) : Bool :=
  values.contains value

private def add_int (value : Int) (values : List Int) : List Int × Bool :=
  if mem_int value values then (values, false) else (value :: values, true)

private def mmap {α β : Type} (f : α → GenM β) : List α → GenM (List β)
  | [] => pure []
  | head :: tail => do
      let head' ← f head
      let tail' ← mmap f tail
      pure (head' :: tail')

private def mmap_opt {α β : Type} (f : α → GenM (Option β)) :
    List α → GenM (List β)
  | [] => pure []
  | head :: tail => do
      let head' ← f head
      let tail' ← mmap_opt f tail
      pure (match head' with | some value => value :: tail' | none => tail')

private def list_lookup {α β : Type} [DecidableEq α]
    (key : α) (entries : List (α × β)) : Option β :=
  match entries with
  | [] => none
  | (key', value) :: rest => if key = key' then some value else list_lookup key rest

private def list_insert {α β : Type} [DecidableEq α]
    (key : α) (value : β) (entries : List (α × β)) : List (α × β) :=
  (key, value) :: entries.filter (fun entry => entry.1 ≠ key)

private def unique_strings : List String → List String
  | [] => []
  | head :: tail =>
      let rest := unique_strings tail
      if rest.contains head then rest else head :: rest

/-! ## Accumulated types, locations, and range tables -/

structure Accumulator : Type where
  typs : List Int
  locs : List location_entry
  ranges : Int × dw_ranges

def empty_accumulator : Accumulator :=
  { typs := [], locs := [], ranges := (0, []) }

private def up_typs (acc : Accumulator) (ty : Int) : Accumulator :=
  let (typs, _) := add_int ty acc.typs
  { acc with typs := typs }

private def up_locs (acc : Accumulator) (locs : List location_entry) : Accumulator :=
  { acc with locs := locs ++ acc.locs }

private def up_ranges (acc : Accumulator) (range : range_entry) : dw_range × Accumulator :=
  let (offset, old_ranges) := acc.ranges
  (.Offset offset,
    { acc with ranges := (offset + 1, (offset, range) :: old_ranges) })

/-! ## String encoders -/

structure Encoder : Type where
  file_loc : C.location → Option DwarfTypes.file_loc
  string_entry : String → GenM DwarfTypes.string_const

private def simple_encoder (target : Target) : Encoder :=
  { file_loc := target.file_loc
    string_entry := fun value => pure (target.string_entry value) }

private def gnu_string_entry (config : Configuration) (value : String) : GenM string_const := do
  if (value.length < 4 && config.system ≠ "macos") || config.system = "cygwin" then
    pure (.Simple_string value)
  else
    let state ← get
    match list_lookup value state.gnu_string_table with
    | some offset => pure (.Offset_string offset value)
    | none =>
        let id ← next_id
        modify fun state =>
          { state with gnu_string_table :=
              list_insert value id state.gnu_string_table }
        pure (.Offset_string id value)

private def gnu_encoder (config : Configuration) (target : Target) : Encoder :=
  { file_loc := target.gnu_file_loc
    string_entry := gnu_string_entry config }

/-! ## Type entries -/

private def encoding_of_ikind (config : Configuration) : C.ikind → encoding
  | .IBool => .DW_ATE_boolean
  | .IChar => if config.char_signed then .DW_ATE_signed_char else .DW_ATE_unsigned_char
  | .IInt | .ILong | .ILongLong | .IShort | .ISChar => .DW_ATE_signed
  | _ => .DW_ATE_unsigned

private def int_type_to_entry (config : Configuration) (encoder : Encoder)
    (id : Int) (info : int_type) : GenM dw_entry := do
  let name ← encoder.string_entry (config.type_name (.TInt info.int_kind []))
  pure <| new_entry id (.DW_TAG_base_type
    { base_type_byte_size := config.sizeof_ikind info.int_kind
      base_type_encoding := some (encoding_of_ikind config info.int_kind)
      base_type_name := name })

private def float_type_to_entry (config : Configuration) (encoder : Encoder)
    (id : Int) (info : float_type) : GenM dw_entry := do
  let name ← encoder.string_entry (config.type_name (.TFloat info.float_kind []))
  pure <| new_entry id (.DW_TAG_base_type
    { base_type_byte_size := config.sizeof_fkind info.float_kind
      base_type_encoding := some .DW_ATE_float
      base_type_name := name })

private def void_to_entry (encoder : Encoder) (id : Int) : GenM dw_entry := do
  let name ← encoder.string_entry "void"
  pure <| new_entry id (.DW_TAG_base_type
    { base_type_byte_size := 0
      base_type_encoding := none
      base_type_name := name })

private def file_loc_opt (encoder : Encoder) (loc : Option C.location) :
    GenM (Option DwarfTypes.file_loc) :=
  match loc with
  | none => pure none
  | some loc => pure (encoder.file_loc loc)

private def typedef_to_entry (encoder : Encoder) (id : Int) (info : typedef) :
    GenM dw_entry := do
  let typ ← get_opt info.typ "typedef target type"
  let name ← encoder.string_entry info.td_name
  let loc ← file_loc_opt encoder info.td_file_loc
  pure <| new_entry id (.DW_TAG_typedef
    { typedef_file_loc := loc, typedef_name := name, typedef_type := typ })

private def pointer_to_entry (id : Int) (info : ptr_type) : GenM dw_entry :=
  pure <| new_entry id (.DW_TAG_pointer_type { pointer_type := info.pts })

private def array_to_entry (id : Int) (info : array_type) : GenM dw_entry := do
  let children ← mmap (fun size => do
    let upper := match size with
      | none => none
      | some value =>
          if value.toInt = 0 then none
          else some (.BoundConst (value.toInt - 1))
    let subrange ← get_subrange_type
    let child_id ← next_id
    pure <| new_entry child_id (.DW_TAG_subrange_type
      { subrange_type := subrange, subrange_upper_bound := upper })) info.arr_size
  pure <| add_children (new_entry id (.DW_TAG_array_type
    { array_type := info.arr_type })) children

private def const_to_entry (id : Int) (info : const_type) : GenM dw_entry :=
  pure <| new_entry id (.DW_TAG_const_type { const_type := info.cst_type })

private def volatile_to_entry (id : Int) (info : volatile_type) : GenM dw_entry :=
  pure <| new_entry id (.DW_TAG_volatile_type { volatile_type := info.vol_type })

private def enum_to_entry (config : Configuration) (encoder : Encoder)
    (id : Int) (info : enum_type) : GenM dw_entry := do
  let children ← mmap (fun enumerator => do
    let name ← encoder.string_entry enumerator.e_name
    let child_id ← next_id
    pure <| new_entry child_id (.DW_TAG_enumerator
      { enumerator_value := enumerator.e_const.toInt
        enumerator_name := name })) info.enum_enumerators
  let loc ← file_loc_opt encoder info.enum_file_loc
  let name ← encoder.string_entry info.enum_name
  let entry := new_entry id (.DW_TAG_enumeration_type
    { enumeration_file_loc := loc
      enumeration_byte_size := config.sizeof_ikind config.enum_ikind
      enumeration_declaration := some false
      enumeration_name := name })
  pure (add_children entry children)

private def function_type_to_entry (id : Int)
    (info : function_type) : GenM dw_entry := do
  let children ← if !info.fun_type_prototyped then
      let child_id ← next_id
      pure [new_entry child_id (.DW_TAG_unspecified_parameter
        { unspecified_parameter_artificial := none })]
    else
      mmap (fun parameter => do
        let child_id ← next_id
        pure <| new_entry child_id (.DW_TAG_formal_parameter
          { formal_parameter_artificial := none
            formal_parameter_name := none
            formal_parameter_type := parameter.param_type
            formal_parameter_variable_parameter := none
            formal_parameter_location := none })) info.fun_type_params
  pure <| add_children (new_entry id (.DW_TAG_subroutine_type
    { subroutine_type := info.fun_type_return_type
      subroutine_prototyped := info.fun_type_prototyped })) children

private def member_to_entry (encoder : Encoder) (member : composite_field) :
    GenM dw_entry := do
  let name ← if member.cfd_anon then pure none else
    some <$> encoder.string_entry member.cfd_name
  let location := member.cfd_byte_offset.map (fun offset =>
    .DataLocBlock (.DW_OP_plus_uconst offset))
  let child_id ← next_id
  pure <| new_entry child_id (.DW_TAG_member
    { member_byte_size := member.cfd_byte_size
      member_bit_offset := member.cfd_bit_offset
      member_bit_size := member.cfd_bit_size
      member_data_member_location := location
      member_declaration := none
      member_name := name
      member_type := member.cfd_typ })

private def struct_to_entry (encoder : Encoder) (id : Int)
    (info : composite_type) : GenM dw_entry := do
  let loc ← file_loc_opt encoder info.ct_file_loc
  let name ← if info.ct_name = "" then pure none else
    some <$> encoder.string_entry info.ct_name
  let children ← mmap (member_to_entry encoder) info.ct_members
  let entry := new_entry id (.DW_TAG_structure_type
    { structure_file_loc := loc
      structure_byte_size := info.ct_sizeof
      structure_declaration := if info.ct_declaration then some true else none
      structure_name := name })
  pure (add_children entry children)

private def union_to_entry (encoder : Encoder) (id : Int)
    (info : composite_type) : GenM dw_entry := do
  let loc ← file_loc_opt encoder info.ct_file_loc
  let name ← if info.ct_name = "" then pure none else
    some <$> encoder.string_entry info.ct_name
  let children ← mmap (member_to_entry encoder) info.ct_members
  let entry := new_entry id (.DW_TAG_union_type
    { union_file_loc := loc
      union_byte_size := info.ct_sizeof
      union_declaration := if info.ct_declaration then some true else none
      union_name := name })
  pure (add_children entry children)

private def composite_to_entry (encoder : Encoder) (id : Int)
    (info : composite_type) : GenM dw_entry :=
  match info.ct_sou with
  | .Struct => struct_to_entry encoder id info
  | .Union => union_to_entry encoder id info

private def infotype_to_entry (config : Configuration) (encoder : Encoder)
    (id : Int) : debug_types → GenM dw_entry
  | .IntegerType info => int_type_to_entry config encoder id info
  | .FloatType info => float_type_to_entry config encoder id info
  | .PointerType info => pointer_to_entry id info
  | .ArrayType info => array_to_entry id info
  | .CompositeType info => composite_to_entry encoder id info
  | .EnumType info => enum_to_entry config encoder id info
  | .FunctionType info => function_type_to_entry id info
  | .Typedef info => typedef_to_entry encoder id info
  | .ConstType info => const_to_entry id info
  | .VolatileType info => volatile_to_entry id info
  | .Void => void_to_entry encoder id

private def needs_types (info : Information) (id : Int) (needed : List Int) :
    GenM (List Int × Bool) := do
  let add_type (value : Int) (values : List Int) : List Int × Bool :=
    add_int value values
  let typ ← get_opt (info.get_type id) "debug type"
  match typ with
  | .IntegerType _ | .FloatType _ | .Void | .EnumType _ => pure (needed, false)
  | .Typedef value => do
      let target ← get_opt value.typ "typedef target type"
      pure (add_type target needed)
  | .PointerType value => pure (add_type value.pts needed)
  | .ArrayType value => pure (add_type value.arr_type needed)
  | .ConstType value => pure (add_type value.cst_type needed)
  | .VolatileType value => pure (add_type value.vol_type needed)
  | .FunctionType value =>
      let initial := match value.fun_type_return_type with
        | none => (needed, false)
        | some return_type => add_type return_type needed
      let result := value.fun_type_params.foldl
        (fun (values, changed) parameter =>
          let (values', changed') := add_type parameter.param_type values
          (values', changed || changed')) initial
      pure result
  | .CompositeType value =>
      pure <| value.ct_members.foldl
        (fun (values, changed) member =>
          let (values', changed') := add_type member.cfd_typ values
          (values', changed' || changed)) (needed, false)

private def close_types (info : Information) : Nat → List Int →
    GenM (List Int)
  | 0, needed => pure needed
  | fuel + 1, needed => do
      let (needed', changed) ← needed.foldlM
        (fun (values, changed) id => do
          let (values', changed') ← needs_types info id values
          pure (values', changed || changed')) (needed, false)
      if changed then close_types info fuel needed' else pure needed'

private def gen_types (config : Configuration) (info : Information)
    (encoder : Encoder) (needed : List Int) : GenM (List dw_entry) := do
  let closed ← close_types info (info.types.length + 1) needed
  let selected := info.types.filter (fun (id, _) => mem_int id closed)
  let result ← mmap (fun (id, typ) => infotype_to_entry config encoder id typ) selected
  let state ← get
  match state.subrange_type with
  | none => pure result
  | some id => do
      let name ← encoder.string_entry "sizetype"
      let size_entry := new_entry id (.DW_TAG_base_type
        { base_type_byte_size := config.sizeof_size_t
          base_type_encoding := some (encoding_of_ikind config config.size_t_ikind)
          base_type_name := name })
      pure (size_entry :: result)

/-! ## Definitions, locations, and lexical ranges -/

private def global_variable_to_entry (info : Information) (encoder : Encoder)
    (acc : Accumulator) (id : Int)
    (value : global_variable_information) : GenM (dw_entry × Accumulator) := do
  let location := match value.gvar_atom with
    | some a =>
        if info.is_symbol_printed (info.atom_name a) then some (.LocSymbol a) else none
    | none => none
  let file_loc ← require (encoder.file_loc value.gvar_file_loc)
    "global variable source location"
  let name ← encoder.string_entry value.gvar_name
  let entry := new_entry id (.DW_TAG_variable
    { variable_file_loc := file_loc
      variable_declaration := some value.gvar_declaration
      variable_external := some value.gvar_external
      variable_name := name
      variable_type := value.gvar_type
      variable_location := location })
  pure (entry, up_typs acc value.gvar_type)

private def gen_splitlong (op_hi op_lo : List location_expression) :
    List location_expression :=
  .DW_OP_piece 4 :: op_hi ++ (.DW_OP_piece 4 :: op_lo)

private def translate_function_loc (config : Configuration) (register : Int)
    : BuiltinArg Int → GenM (Option location_value × List location_entry)
  | .BA_addrstack offset =>
      pure (some (.LocSimple (.DW_OP_bregx register (config.stack_offset offset))), [])
  | .BA_splitlong (.BA_addrstack high) (.BA_addrstack low) =>
      let high' := config.stack_offset high
      let low' := config.stack_offset low
      if low'.toInt = high'.toInt + 4 then
        pure (some (.LocSimple (.DW_OP_bregx register high')), [])
      else
        let op_high := [.DW_OP_bregx register high']
        let op_low := [.DW_OP_bregx register low']
        pure (some (.LocList (gen_splitlong op_high op_low)), [])
  | _ => pure (none, [])

private def range_entry_loc (config : Configuration) (stack_pointer : Int)
    (location : BuiltinArg Int) : GenM location_value :=
  let rec aux : BuiltinArg Int → GenM (List location_expression)
    | .BA register => pure [.DW_OP_reg register]
    | .BA_addrstack offset =>
        pure [.DW_OP_bregx stack_pointer (config.stack_offset offset)]
    | .BA_splitlong high low => do
        let high' ← aux high
        let low' ← aux low
        pure (gen_splitlong high' low')
    | _ => fail "Dwarfgen: unsupported variable location expression"
  do
    let expressions ← aux location
    match expressions with
    | [] => fail "Dwarfgen: empty variable location expression"
    | [expression] => pure (.LocSimple expression)
    | expression :: rest => pure (.LocList (expression :: rest))

private def location_entry (config : Configuration) (info : Information)
    (function_id : DwarfTypes.atom) (variable_atom : DwarfTypes.atom) : GenM
    (Option location_value × List location_entry) := do
  if config.option_gdepth > 2 then
    match info.variable_location function_id variable_atom with
    | none => pure (none, [])
    | some (.FunctionLoc (register, loc_value)) =>
        translate_function_loc config register loc_value
    | some (.RangeLoc ranges) => do
        let translated ← mmap (fun range => do
          let high ← get_opt range.range_start "variable range start"
          let low ← get_opt range.range_end "variable range end"
          let high' ← get_opt (info.translate_label function_id high)
            "translated variable range start"
          let low' ← get_opt (info.translate_label function_id low)
            "translated variable range end"
          let (stack_pointer, builtin_location) := range.var_loc
          let value ← range_entry_loc config stack_pointer builtin_location
          pure (high', low', value)) ranges
        let id ← next_id
        let section_start ← get_current_section_start
        pure (some (.LocRef id),
          [{ loc := translated.reverse, loc_id := id, loc_sec_begin := section_start }])
  else
    pure (none, [])

private def function_parameter_to_entry (config : Configuration) (info : Information)
    (encoder : Encoder) (acc : Accumulator) (function_id : DwarfTypes.atom)
    (parameter : parameter_information) : GenM (dw_entry × Accumulator) := do
  let (location_value, location_list) ← match parameter.parameter_atom with
    | none => pure (none, [])
    | some a => location_entry config info function_id a
  let name ← if parameter.parameter_name = "" then pure none else
    some <$> encoder.string_entry parameter.parameter_name
  let child_id ← next_id
  let entry := new_entry child_id (.DW_TAG_formal_parameter
    { formal_parameter_artificial := none
      formal_parameter_name := name
      formal_parameter_type := parameter.parameter_type
      formal_parameter_variable_parameter := none
      formal_parameter_location := location_value })
  pure (entry, up_locs (up_typs acc parameter.parameter_type) location_list)

private def translate_scope_range_endpoints
    (translate : DwarfTypes.positive → Option Int)
    (start_addr end_addr : Option DwarfTypes.positive) : Option (Int × Int) := do
  let low ← start_addr
  let high ← end_addr
  let low' ← translate low
  let high' ← translate high
  pure (low', high')

#guard
  translate_scope_range_endpoints (fun _ => some 1) (some Pos.xH) none == none

#guard
  translate_scope_range_endpoints
    (fun label => if label == Pos.xH then some 4 else some 9)
    (some Pos.xH) (some (Pos.xO Pos.xH)) == some (4, 9)

private def scope_range (config : Configuration) (info : Information)
    (function_id : DwarfTypes.atom) (scope_id : Int) (acc : Accumulator) :
    GenM (dw_range × Accumulator) := do
  match info.get_scope_ranges scope_id with
  | none => pure (.Empty, acc)
  | some [] => pure (.Empty, acc)
  | some ranges =>
      let labels (start_addr end_addr : Option DwarfTypes.positive) : Option (Int × Int) :=
        translate_scope_range_endpoints (info.translate_label function_id) start_addr end_addr
      match ranges with
      | [] => pure (.Empty, acc)
      | [range] =>
          match labels range.start_addr range.end_addr with
          | none => pure (.Empty, acc)
          | some (low, high) => pure (.Pc_pair low high, acc)
      | first :: rest =>
          if config.option_gdwarf > 2 then
            let translated : Option (List (Int × Int)) :=
              ranges.mapM (fun range => labels range.start_addr range.end_addr)
            match translated with
            | none => pure (.Empty, acc)
            | some translated => do
                let range_entry := match (← get_current_section_start) with
                  | none => .AddressRange translated
                  | some start => .OffsetRange start translated
                let (offset, acc') := up_ranges acc range_entry
                pure (offset, acc')
          else
            let last := (rest.reverse).head?.getD first
            match labels last.start_addr first.end_addr with
            | none => pure (.Empty, acc)
            | some (low, high) => pure (.Pc_pair low high, acc)

private def local_variable_to_entry (config : Configuration) (info : Information)
    (encoder : Encoder) (function_id : DwarfTypes.atom) (acc : Accumulator)
    (value : local_variable_information) (id : Int) :
    GenM (Option dw_entry × Accumulator) := do
  match value.lvar_atom with
  | none => pure (none, acc)
  | some a => do
      let (location_value, location_list) ← location_entry config info function_id a
      let file_loc ← require (encoder.file_loc value.lvar_file_loc)
        "local variable source location"
      let name ← encoder.string_entry value.lvar_name
      let entry := new_entry id (.DW_TAG_variable
        { variable_file_loc := file_loc
          variable_declaration := none
          variable_external := none
          variable_name := name
          variable_type := value.lvar_type
          variable_location := location_value })
      pure (some entry, up_locs (up_typs acc value.lvar_type) location_list)

mutual
  private def local_to_entry : Nat → Configuration → Information → Encoder →
      DwarfTypes.atom → Accumulator → Int →
      GenM (Option dw_entry × Accumulator)
    | 0, _, _, _, _, _, _ => fail "Dwarfgen: local-scope recursion bound exhausted"
    | fuel + 1, config, info, encoder, function_id, acc, id => do
        let local_info ← get_opt (info.get_local_variable id) "local debug entry"
        match local_info with
        | .LocalVariable value =>
            local_variable_to_entry config info encoder function_id acc value id
        | .Scope value => do
            let (range, acc') ← scope_range config info function_id id acc
            let (variables, final_acc) ← collect_local_entries fuel config info encoder
              function_id acc' value.scope_variables
            let entry := new_entry id (.DW_TAG_lexical_block
              { lexical_block_range := range })
            pure (some (add_children entry variables), final_acc)
  private def collect_local_entries :
      Nat → Configuration → Information → Encoder → DwarfTypes.atom →
      Accumulator → List Int → GenM (List dw_entry × Accumulator)
    | _, _, _, _, _, acc, [] => pure ([], acc)
    | 0, _, _, _, _, _, _ :: _ =>
        fail "Dwarfgen: local-scope recursion bound exhausted"
    | fuel + 1, config, info, encoder, function_id, acc, id :: rest => do
        let (entry, acc') ← local_to_entry fuel config info encoder function_id acc id
        let (tail, final_acc) ← collect_local_entries fuel config info encoder
          function_id acc' rest
        pure (match entry with
          | some value => (value :: tail, final_acc)
          | none => (tail, final_acc))
end

private def collect_parameters (config : Configuration) (info : Information)
    (encoder : Encoder) (function_id : DwarfTypes.atom) (acc : Accumulator) :
    List parameter_information → GenM (List dw_entry × Accumulator)
  | [] => pure ([], acc)
  | parameter :: rest => do
      let (entry, acc') ← function_parameter_to_entry config info encoder acc function_id parameter
      let (tail, final_acc) ← collect_parameters config info encoder function_id acc' rest
      pure (entry :: tail, final_acc)

private def function_scope_to_entries (config : Configuration) (info : Information)
    (encoder : Encoder) (function_id : DwarfTypes.atom) (acc : Accumulator)
    (scope : Option Int) : GenM (List dw_entry × Accumulator) :=
  match scope with
  | none => pure ([], acc)
  | some scope_id => do
      let local_info ← get_opt (info.get_local_variable scope_id) "function scope"
      match local_info with
      | .Scope scope_info => do
          collect_local_entries info.local_entry_fuel config info encoder function_id acc
            scope_info.scope_variables
      | .LocalVariable _ => fail "Dwarfgen: function scope is not a scope entry"

private def function_to_entry (config : Configuration) (info : Information)
    (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (acc : Accumulator) (id : Int) (value : function_information) :
    GenM (dw_entry × Accumulator) := do
  let range := match value.fun_low_pc, value.fun_high_pc with
    | some low, some high => .Pc_pair low high
    | _, _ => .Empty
  let file_loc ← require (encoder.file_loc value.fun_file_loc)
    "function source location"
  let name ← encoder.string_entry value.fun_name
  let tag : dw_tag_subprogram :=
    { subprogram_file_loc := file_loc
      subprogram_external := some value.fun_external
      subprogram_name := name
      subprogram_prototyped := true
      subprogram_type := value.fun_return_type
      subprogram_range := range }
  let function_atom ← get_opt value.fun_atom "function atom"
  let section_name := section_of_atom function_atom
  set_current_section_start (info.section_start section_name)
  let acc := match value.fun_return_type with
    | some typ => up_typs acc typ
    | none => acc
  let children_acc ← if config.option_gdepth > 1 then do
      let (parameters, parameter_acc) ← collect_parameters config info encoder
        function_atom acc value.fun_parameter
      let (variables, final_acc) ← function_scope_to_entries config info encoder
        function_atom parameter_acc value.fun_scope
      pure (parameters ++ variables, final_acc)
    else pure ([], acc)
  let entry := new_entry id (.DW_TAG_subprogram tag)
  pure (add_children entry children_acc.1, children_acc.2)

private def definition_to_entry (config : Configuration)
    (info : Information) (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (acc : Accumulator) (id : Int) (value : definition_type) :
    GenM (Option (dw_entry × Accumulator)) :=
  match value with
  | .GlobalVariable variable_info =>
      some <$> global_variable_to_entry info encoder acc id variable_info
  | .Function function =>
      if info.is_symbol_printed function.fun_name then
        some <$> function_to_entry config info encoder section_of_atom acc id function
      else pure none

/-! ## Compilation-unit assembly -/

private def add_group (section_name : String)
    (definition : reference × definition_type) :
    List (String × List (reference × definition_type)) →
    List (String × List (reference × definition_type))
  | [] => [(section_name, [definition])]
  | (name, definitions) :: rest =>
      if name = section_name then
        (name, definition :: definitions) :: rest
      else if section_name < name then
        (section_name, [definition]) :: (name, definitions) :: rest
      else
        (name, definitions) :: add_group section_name definition rest

private def definition_section (info : Information) (variable_section : String)
    (definition : definition_type) : GenM String :=
  match definition with
  | .GlobalVariable _ => pure variable_section
  | .Function function => do
      let function_atom ← get_opt function.fun_atom "function atom for section"
      pure (info.section_of_atom function_atom)

private def group_definitions (info : Information) (variable_section : String)
    (definitions : List (reference × definition_type)) :
    GenM (List (String × List (reference × definition_type))) :=
  definitions.foldlM (fun groups (id, definition) => do
    let section_name ← definition_section info variable_section definition
    pure (add_group section_name (id, definition) groups)) []

private def process_definitions_aux (config : Configuration) (info : Information)
    (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (entries : List dw_entry) (acc : Accumulator) :
    List (reference × definition_type) →
    GenM (List dw_entry × Accumulator)
  | [] => pure (entries, acc)
  | (id, definition) :: rest => do
      let generated ← definition_to_entry config info encoder section_of_atom acc id definition
      match generated with
      | none => process_definitions_aux config info encoder section_of_atom entries acc rest
      | some (entry, acc') => do
          process_definitions_aux config info encoder section_of_atom (entry :: entries) acc' rest

private def process_definitions (config : Configuration) (info : Information)
    (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (acc : Accumulator) (definitions : List (reference × definition_type)) :
    GenM (List dw_entry × Accumulator) :=
  process_definitions_aux config info encoder section_of_atom [] acc definitions

private def diab_encoder (target : Target) (section_name : String) : Encoder :=
  { file_loc := fun (file, line) => do
      let file_number ← target.diab_file_number section_name file
      pure (.Diab_file_loc file_number line)
    string_entry := fun value => pure (target.string_entry value) }

private def diab_gen_compilation_section (config : Configuration) (target : Target)
    (info : Information) (section_name : String)
    (definitions : List (reference × definition_type))
    (section_of_atom : DwarfTypes.atom → String) : GenM diab_entry := do
  -- A Dwarfgenaux instance has a fresh subrange cache for each DIAB unit.
  modify fun state => { state with subrange_type := none, current_section_start := none }
  let encoder := diab_encoder target section_name
  let (entries, accumulator) ← process_definitions config info encoder section_of_atom
    empty_accumulator definitions
  let low_pc ← get_opt (info.section_start section_name) "DIAB section start"
  let (line_start, debug_start) ← get_opt
    (info.diab_additional_section section_name) "DIAB additional section labels"
  let high_pc ← get_opt (info.section_end section_name) "DIAB section end"
  let types ← gen_types config info encoder accumulator.typs
  let name := .Simple_string info.file_name
  let directory := .Simple_string config.cwd
  let product := .Simple_string config.product_name
  let compilation_unit := new_entry (← next_id) (.DW_TAG_compile_unit
    { compile_unit_name := name
      compile_unit_range := .Pc_pair low_pc high_pc
      compile_unit_dir := directory
      compile_unit_prod_name := product })
  let root := add_children compilation_unit (types ++ entries)
  pure
    { section_name := section_name
      start_label := debug_start
      line_label := line_start
      diab_entry := root
      diab_locs := accumulator.locs }

private def process_diab_groups (config : Configuration) (target : Target)
    (info : Information) (section_of_atom : DwarfTypes.atom → String)
    : List (String × List (reference × definition_type)) →
    GenM (List diab_entry)
  | [] => pure []
  | (section_name, definitions) :: rest => do
      let entry ← diab_gen_compilation_section config target info section_name
        definitions section_of_atom
      let tail ← process_diab_groups config target info section_of_atom rest
      -- `StringMap.fold` visits ascending keys while the source callback
      -- prepends each generated unit to its accumulator.
      pure (tail ++ [entry])

/-- Pure/stateful port of `gen_diab_debug_info`. -/
def gen_diab_debug_info (config : Configuration) (target : Target)
    (info : Information) (section_of_atom : DwarfTypes.atom → String)
    (variable_section : String) : GenM debug_entries := do
  let groups ← group_definitions info variable_section info.definitions
  let entries ← process_diab_groups config target info section_of_atom groups
  pure (.Diab entries)

private def collect_section_ranges (info : Information) :
    Option (List (Int × Int)) :=
  let rec collect : List (String × Int) → List (Int × Int) →
      Option (List (Int × Int))
    | [], ranges => some ranges
    | (name, low) :: rest, ranges => do
        let high ← info.section_end name
        collect rest ((low, high) :: ranges)
  collect info.section_starts []

private def initial_gnu_range (config : Configuration) (info : Information) :
    dw_range × Accumulator × Option Int :=
  if config.option_gdwarf > 2 then
    match collect_section_ranges info with
    | none => (.Empty, empty_accumulator, none)
    | some [] => (.Empty, empty_accumulator, none)
    | some [(low, high)] => (.Pc_pair low high, empty_accumulator, some low)
    | some ranges =>
        let (offset, accumulator) := up_ranges empty_accumulator (.AddressRange ranges)
        (offset, accumulator, none)
  else
    match info.section_start ".text", info.section_end ".text" with
    | some low, some high => (.Pc_pair low high, empty_accumulator, some low)
    | _, _ => (.Empty, empty_accumulator, none)

private def process_gnu_definitions_aux (config : Configuration) (info : Information)
    (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (variable_section : String) (entries : List dw_entry) (sections : List String)
    (acc : Accumulator) :
    List (reference × definition_type) →
    GenM (List dw_entry × Accumulator × List String)
  | [] => pure (entries, acc, sections)
  | (id, definition) :: rest => do
      let section_name ← definition_section info variable_section definition
      let generated ← definition_to_entry config info encoder section_of_atom acc id definition
      match generated with
      | none => do
          process_gnu_definitions_aux config info encoder section_of_atom variable_section
            entries sections acc rest
      | some (entry, acc') => do
          process_gnu_definitions_aux config info encoder section_of_atom variable_section
            (entry :: entries) (section_name :: sections) acc' rest

private def process_gnu_definitions (config : Configuration) (info : Information)
    (encoder : Encoder) (section_of_atom : DwarfTypes.atom → String)
    (variable_section : String) (acc : Accumulator)
    (definitions : List (reference × definition_type)) :
    GenM (List dw_entry × Accumulator × List String) :=
  process_gnu_definitions_aux config info encoder section_of_atom variable_section [] [] acc
    definitions

/-- Pure/stateful port of `gen_gnu_debug_info`. -/
def gen_gnu_debug_info (config : Configuration) (target : Target)
    (info : Information) (section_of_atom : DwarfTypes.atom → String)
    (variable_section : String) : GenM debug_entries := do
  modify fun state => { state with gnu_string_table := [] }
  let (unit_range, initial_accumulator, _) := initial_gnu_range config info
  let encoder := gnu_encoder config target
  let (entries, accumulator, section_names) ← process_gnu_definitions config info encoder
    section_of_atom variable_section initial_accumulator info.definitions
  let types ← gen_types config info encoder accumulator.typs
  let name ← encoder.string_entry info.file_name
  let directory ← encoder.string_entry config.cwd
  let product ← encoder.string_entry config.product_name
  let compilation_unit := new_entry (← next_id) (.DW_TAG_compile_unit
    { compile_unit_name := name
      compile_unit_range := unit_range
      compile_unit_dir := directory
      compile_unit_prod_name := product })
  let root := add_children compilation_unit (types ++ entries)
  let string_table := (← get).gnu_string_table.map (fun (value, id) => (id, value))
  let unique_sections := unique_strings section_names
  pure (.Gnu
    { string_table := string_table
      range_table := accumulator.ranges.2
      gnu_locs := accumulator.locs
      gnu_entry := root
      several_secs := unique_sections.length > 1 })

end Dwarfgen
end Debug
end LCC
