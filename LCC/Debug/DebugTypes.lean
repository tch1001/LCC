/-
  LCC — Lean C Compiler
  Port of CompCert `debug/DebugTypes.mli`.

  These are the pure type-information and source-variable records consumed
  by the debug backends.  Existing LCC representations are used for C
  locations and kinds, atoms, positives, and builtin arguments.
-/
import LCC.Common.AST
import LCC.Cparser.C

namespace LCC
namespace Debug
namespace DebugTypes

/-! ## Source-compatible aliases -/

abbrev atom := Ident
abbrev positive := Pos
abbrev builtin_arg := BuiltinArg
abbrev location := C.location
abbrev struct_or_union := C.struct_or_union
abbrev ikind := C.ikind
abbrev fkind := C.fkind

/-! ## Type information -/

structure composite_field : Type where
  cfd_name : String
  cfd_atom : Option atom
  cfd_anon : Bool
  cfd_typ : Int
  cfd_bit_size : Option Int
  cfd_bit_offset : Option Int
  cfd_byte_offset : Option Int
  cfd_byte_size : Option Int

structure composite_type : Type where
  ct_name : String
  ct_sou : struct_or_union
  ct_file_loc : Option location
  ct_members : List composite_field
  ct_sizeof : Option Int
  ct_declaration : Bool

structure ptr_type : Type where
  pts : Int

structure const_type : Type where
  cst_type : Int

structure volatile_type : Type where
  vol_type : Int

structure array_type : Type where
  arr_type : Int
  arr_size : List (Option Int64)

structure typedef : Type where
  td_file_loc : Option location
  td_name : String
  typ : Option Int

structure enumerator : Type where
  e_name : String
  e_const : Int64

structure enum_type : Type where
  enum_name : String
  enum_byte_size : Option Int
  enum_file_loc : Option location
  enum_enumerators : List enumerator

structure int_type : Type where
  int_kind : ikind

structure float_type : Type where
  float_kind : fkind

structure parameter_type : Type where
  param_type : Int
  param_name : String

structure function_type : Type where
  fun_type_return_type : Option Int
  fun_type_prototyped : Bool
  fun_type_params : List parameter_type

inductive debug_types : Type where
  | IntegerType (payload : int_type)
  | FloatType (payload : float_type)
  | PointerType (payload : ptr_type)
  | ArrayType (payload : array_type)
  | CompositeType (payload : composite_type)
  | EnumType (payload : enum_type)
  | FunctionType (payload : function_type)
  | Typedef (payload : typedef)
  | ConstType (payload : const_type)
  | VolatileType (payload : volatile_type)
  | Void

/-! ## Global definitions -/

structure global_variable_information : Type where
  gvar_name : String
  gvar_atom : Option atom
  gvar_file_loc : location
  gvar_declaration : Bool
  gvar_external : Bool
  gvar_type : Int

structure parameter_information : Type where
  parameter_name : String
  parameter_ident : Int
  parameter_atom : Option atom
  parameter_type : Int

structure function_information : Type where
  fun_name : String
  fun_atom : Option atom
  fun_file_loc : location
  fun_external : Bool
  fun_return_type : Option Int
  fun_vararg : Bool
  fun_parameter : List parameter_information
  fun_low_pc : Option Int
  fun_high_pc : Option Int
  fun_scope : Option Int

inductive definition_type : Type where
  | GlobalVariable (information : global_variable_information)
  | Function (information : function_information)

/-! ## Local variables and lexical scopes -/

structure local_variable_information : Type where
  lvar_name : String
  lvar_atom : Option atom
  lvar_file_loc : location
  lvar_type : Int
  lvar_static : Bool

structure scope_information : Type where
  scope_variables : List Int

inductive local_information : Type where
  | LocalVariable (information : local_variable_information)
  | Scope (information : scope_information)

structure scope_range : Type where
  start_addr : Option positive
  end_addr : Option positive

structure var_range : Type where
  range_start : Option positive
  range_end : Option positive
  var_loc : Int × builtin_arg Int

inductive var_location : Type where
  | RangeLoc (ranges : List var_range)
  | FunctionLoc (location : Int × builtin_arg Int)

end DebugTypes
end Debug
end LCC
