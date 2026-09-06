/-
  LCC — Lean C Compiler
  Port of CompCert `debug/DwarfTypes.mli`.

  This module contains the typed data model shared by the DWARF generator and
  target-specific printers.  The source interface uses Camlcoq's `atom` and
  `positive`; in LCC those are the existing `Ident`/`Pos` types.  OCaml's
  native `int` is represented by Lean `Int`, while the source `int32` is the
  existing fixed-width `Int32`.
-/
import LCC.Common.AST
import LCC.Common.Sections

namespace LCC
namespace Debug
namespace DwarfTypes

/-! ## Source-compatible aliases for the primitive interface types -/

abbrev atom := Ident
abbrev positive := Pos
abbrev section_name := Sections.SectionName

abbrev constant := Int
abbrev flag := Bool
abbrev reference := Int
abbrev address := Int

/-! ## Basic attribute values -/

inductive encoding : Type where
  | DW_ATE_address
  | DW_ATE_boolean
  | DW_ATE_complex_float
  | DW_ATE_float
  | DW_ATE_signed
  | DW_ATE_signed_char
  | DW_ATE_unsigned
  | DW_ATE_unsigned_char

inductive location_expression : Type where
  | DW_OP_plus_uconst (constant : constant)
  | DW_OP_bregx (constant : constant) (offset : Int32)
  | DW_OP_piece (constant : constant)
  | DW_OP_reg (constant : constant)

inductive location_value : Type where
  | LocSymbol (atom : atom)
  | LocRef (address : address)
  | LocSimple (expression : location_expression)
  | LocList (expressions : List location_expression)

inductive data_location_value : Type where
  | DataLocBlock (expression : location_expression)
  | DataLocRef (reference : reference)

inductive bound_value : Type where
  | BoundConst (constant : constant)
  | BoundRef (reference : reference)

inductive string_const : Type where
  | Simple_string (value : String)
  | Offset_string (reference : reference) (value : String)

inductive file_loc : Type where
  | Diab_file_loc (file : constant) (line : constant)
  | Gnu_file_loc (file : constant) (line : constant)

inductive dw_form : Type where
  | DW_FORM_addr
  | DW_FORM_block2
  | DW_FORM_block4
  | DW_FORM_data2
  | DW_FORM_data4
  | DW_FORM_data8
  | DW_FORM_string
  | DW_FORM_block
  | DW_FORM_block1
  | DW_FORM_data1
  | DW_FORM_flag
  | DW_FORM_sdata
  | DW_FORM_strp
  | DW_FORM_udata
  | DW_FORM_ref_addr
  | DW_FORM_ref1
  | DW_FORM_ref2
  | DW_FORM_ref4
  | DW_FORM_ref8
  | DW_FORM_ref_udata
  | DW_FORM_ref_indirect

inductive dw_range : Type where
  | Pc_pair (low : reference) (high : reference)
  | Offset (constant : constant)
  | Empty

/-! ## Attribute payloads for individual DWARF tags -/

structure dw_tag_array_type : Type where
  array_type : reference

structure dw_tag_base_type : Type where
  base_type_byte_size : constant
  base_type_encoding : Option encoding
  base_type_name : string_const

structure dw_tag_compile_unit : Type where
  compile_unit_name : string_const
  compile_unit_range : dw_range
  compile_unit_dir : string_const
  compile_unit_prod_name : string_const

structure dw_tag_const_type : Type where
  const_type : reference

structure dw_tag_enumeration_type : Type where
  enumeration_file_loc : Option file_loc
  enumeration_byte_size : constant
  enumeration_declaration : Option flag
  enumeration_name : string_const

structure dw_tag_enumerator : Type where
  enumerator_value : constant
  enumerator_name : string_const

structure dw_tag_formal_parameter : Type where
  formal_parameter_artificial : Option flag
  formal_parameter_name : Option string_const
  formal_parameter_type : reference
  formal_parameter_variable_parameter : Option flag
  formal_parameter_location : Option location_value

structure dw_tag_label : Type where
  label_low_pc : address
  label_name : string_const

structure dw_tag_lexical_block : Type where
  lexical_block_range : dw_range

structure dw_tag_member : Type where
  member_byte_size : Option constant
  member_bit_offset : Option constant
  member_bit_size : Option constant
  member_data_member_location : Option data_location_value
  member_declaration : Option flag
  member_name : Option string_const
  member_type : reference

structure dw_tag_pointer_type : Type where
  pointer_type : reference

structure dw_tag_structure_type : Type where
  structure_file_loc : Option file_loc
  structure_byte_size : Option constant
  structure_declaration : Option flag
  structure_name : Option string_const

structure dw_tag_subprogram : Type where
  subprogram_file_loc : file_loc
  subprogram_external : Option flag
  subprogram_name : string_const
  subprogram_prototyped : flag
  subprogram_type : Option reference
  subprogram_range : dw_range

structure dw_tag_subrange_type : Type where
  subrange_type : reference
  subrange_upper_bound : Option bound_value

structure dw_tag_subroutine_type : Type where
  subroutine_type : Option reference
  subroutine_prototyped : flag

structure dw_tag_typedef : Type where
  typedef_file_loc : Option file_loc
  typedef_name : string_const
  typedef_type : reference

structure dw_tag_union_type : Type where
  union_file_loc : Option file_loc
  union_byte_size : Option constant
  union_declaration : Option flag
  union_name : Option string_const

structure dw_tag_unspecified_parameter : Type where
  unspecified_parameter_artificial : Option flag

structure dw_tag_variable : Type where
  variable_file_loc : file_loc
  variable_declaration : Option flag
  variable_external : Option flag
  variable_name : string_const
  variable_type : reference
  variable_location : Option location_value

structure dw_tag_volatile_type : Type where
  volatile_type : reference

inductive dw_tag : Type where
  | DW_TAG_array_type (payload : dw_tag_array_type)
  | DW_TAG_base_type (payload : dw_tag_base_type)
  | DW_TAG_compile_unit (payload : dw_tag_compile_unit)
  | DW_TAG_const_type (payload : dw_tag_const_type)
  | DW_TAG_enumeration_type (payload : dw_tag_enumeration_type)
  | DW_TAG_enumerator (payload : dw_tag_enumerator)
  | DW_TAG_formal_parameter (payload : dw_tag_formal_parameter)
  | DW_TAG_label (payload : dw_tag_label)
  | DW_TAG_lexical_block (payload : dw_tag_lexical_block)
  | DW_TAG_member (payload : dw_tag_member)
  | DW_TAG_pointer_type (payload : dw_tag_pointer_type)
  | DW_TAG_structure_type (payload : dw_tag_structure_type)
  | DW_TAG_subprogram (payload : dw_tag_subprogram)
  | DW_TAG_subrange_type (payload : dw_tag_subrange_type)
  | DW_TAG_subroutine_type (payload : dw_tag_subroutine_type)
  | DW_TAG_typedef (payload : dw_tag_typedef)
  | DW_TAG_union_type (payload : dw_tag_union_type)
  | DW_TAG_unspecified_parameter (payload : dw_tag_unspecified_parameter)
  | DW_TAG_variable (payload : dw_tag_variable)
  | DW_TAG_volatile_type (payload : dw_tag_volatile_type)

/-! ## Entries, location lists, and target-independent tables -/

structure dw_entry : Type where
  tag : dw_tag
  children : List dw_entry
  id : reference

structure location_entry : Type where
  loc : List (address × address × location_value)
  loc_id : reference
  loc_sec_begin : Option address

abbrev dw_locations := List location_entry

inductive range_entry : Type where
  | AddressRange (ranges : List (address × address))
  | OffsetRange (reference : reference) (ranges : List (address × address))

abbrev dw_ranges := List (Int × range_entry)
abbrev dw_string := List (Int × String)

structure diab_entry : Type where
  section_name : String
  start_label : Int
  line_label : Int
  diab_entry : dw_entry
  diab_locs : dw_locations

abbrev diab_entries := List diab_entry

structure gnu_entries : Type where
  string_table : dw_string
  range_table : dw_ranges
  gnu_locs : dw_locations
  gnu_entry : dw_entry
  several_secs : Bool

inductive debug_entries : Type where
  | Diab (entries : diab_entries)
  | Gnu (entries : gnu_entries)

/-! ## Target printer interface -/

/-- Lean's typed counterpart of CompCert's `DWARF_TARGET` module type.
    The channel and effectful callbacks retain the source printer boundary;
    all DWARF data itself remains in the pure types above. -/
structure DWARF_TARGET : Type where
  label : IO.FS.Handle → Int → IO Unit
  «section» : IO.FS.Handle → section_name → IO Unit
  symbol : IO.FS.Handle → atom → IO Unit
  comment : String
  address : String

end DwarfTypes
end Debug
end LCC
