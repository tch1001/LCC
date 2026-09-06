/-
  LCC — Lean C Compiler
  Port of `cparser/GCC.ml`.

  This is the GCC-compatibility table used by the C front end.  CompCert
  keeps these declarations in OCaml because they are elaborator glue; Lean
  represents the same table as immutable data over the verified C AST types.
  The target-dependent `size_t` entry is obtained from `Cutil`, just as in
  the original.
-/
import LCC.Cparser.C
import LCC.Cparser.Cutil

namespace LCC.Cparser.GCC

open LCC.C
open LCC.Cparser.Cutil

private def voidType : typ := .TVoid []
private def charType : typ := .TInt .IChar []
private def intType : typ := .TInt .IInt []
private def uintType : typ := .TInt .IUInt []
private def longType : typ := .TInt .ILong []
private def ulongType : typ := .TInt .IULong []
private def ulongLongType : typ := .TInt .IULongLong []
private def floatType : typ := .TFloat .FFloat []
private def doubleType : typ := .TFloat .FDouble []
private def longDoubleType : typ := .TFloat .FLongDouble []
private def voidPtrType : typ := .TPtr voidType []
private def voidConstPtrType : typ := .TPtr (.TVoid [.AConst]) []
private def charPtrType : typ := .TPtr charType []
private def charConstPtrType : typ := .TPtr (.TInt .IChar [.AConst]) []
private def intPtrType : typ := .TPtr intType []
private def sizeType : typ := .TInt (size_t_ikind ()) []

/-! ## GCC builtins -/

/-- The builtin typedef and function table from CompCert's GCC emulation. -/
def builtins : builtins := {
  builtin_typedefs := [
    ("__builtin_va_list", voidPtrType)
  ]
  builtin_functions := [
    ("__builtin___fprintf_chk", (intType, [voidPtrType, intType, charConstPtrType], true)),
    ("__builtin___memcpy_chk", (voidPtrType, [voidPtrType, voidConstPtrType, sizeType, sizeType], false)),
    ("__builtin___memmove_chk", (voidPtrType, [voidPtrType, voidConstPtrType, sizeType, sizeType], false)),
    ("__builtin___mempcpy_chk", (voidPtrType, [voidPtrType, voidConstPtrType, sizeType, sizeType], false)),
    ("__builtin___memset_chk", (voidPtrType, [voidPtrType, intType, sizeType, sizeType], false)),
    ("__builtin___printf_chk", (intType, [intType, charConstPtrType], true)),
    ("__builtin___snprintf_chk", (intType, [charPtrType, sizeType, intType, sizeType, charConstPtrType], true)),
    ("__builtin___sprintf_chk", (intType, [charPtrType, intType, sizeType, charConstPtrType], true)),
    ("__builtin___stpcpy_chk", (charPtrType, [charPtrType, charConstPtrType, sizeType], false)),
    ("__builtin___strcat_chk", (charPtrType, [charPtrType, charConstPtrType, sizeType], false)),
    ("__builtin___strcpy_chk", (charPtrType, [charPtrType, charConstPtrType, sizeType], false)),
    ("__builtin___strncat_chk", (charPtrType, [charPtrType, charConstPtrType, sizeType, sizeType], false)),
    ("__builtin___strncpy_chk", (charPtrType, [charPtrType, charConstPtrType, sizeType, sizeType], false)),
    ("__builtin___vfprintf_chk", (intType, [voidPtrType, intType, charConstPtrType, voidPtrType], false)),
    ("__builtin___vprintf_chk", (intType, [intType, charConstPtrType, voidPtrType], false)),
    ("__builtin___vsnprintf_chk", (intType, [charPtrType, sizeType, intType, sizeType, charConstPtrType, voidPtrType], false)),
    ("__builtin___vsprintf_chk", (intType, [charPtrType, intType, sizeType, charConstPtrType, voidPtrType], false)),

    ("__builtin_acos", (doubleType, [doubleType], false)),
    ("__builtin_acosf", (floatType, [floatType], false)),
    ("__builtin_acosl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_alloca", (voidPtrType, [uintType], false)),
    ("__builtin_asin", (doubleType, [doubleType], false)),
    ("__builtin_asinf", (floatType, [floatType], false)),
    ("__builtin_asinl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_atan", (doubleType, [doubleType], false)),
    ("__builtin_atanf", (floatType, [floatType], false)),
    ("__builtin_atanl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_atan2", (doubleType, [doubleType, doubleType], false)),
    ("__builtin_atan2f", (floatType, [floatType, floatType], false)),
    ("__builtin_atan2l", (longDoubleType, [longDoubleType, longDoubleType], false)),
    ("__builtin_ceil", (doubleType, [doubleType], false)),
    ("__builtin_ceilf", (floatType, [floatType], false)),
    ("__builtin_ceill", (longDoubleType, [longDoubleType], false)),
    ("__builtin_cos", (doubleType, [doubleType], false)),
    ("__builtin_cosf", (floatType, [floatType], false)),
    ("__builtin_cosl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_cosh", (doubleType, [doubleType], false)),
    ("__builtin_coshf", (floatType, [floatType], false)),
    ("__builtin_coshl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_clz", (intType, [uintType], false)),
    ("__builtin_clzl", (intType, [ulongType], false)),
    ("__builtin_clzll", (intType, [ulongLongType], false)),
    ("__builtin_constant_p", (intType, [intType], false)),
    ("__builtin_ctz", (intType, [uintType], false)),
    ("__builtin_ctzl", (intType, [ulongType], false)),
    ("__builtin_ctzll", (intType, [ulongLongType], false)),
    ("__builtin_exp", (doubleType, [doubleType], false)),
    ("__builtin_expf", (floatType, [floatType], false)),
    ("__builtin_expl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_expect", (longType, [longType, longType], false)),
    ("__builtin_fabs", (doubleType, [doubleType], false)),
    ("__builtin_fabsf", (floatType, [floatType], false)),
    ("__builtin_fabsl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_ffs", (intType, [uintType], false)),
    ("__builtin_ffsl", (intType, [ulongType], false)),
    ("__builtin_ffsll", (intType, [ulongLongType], false)),
    ("__builtin_frame_address", (voidPtrType, [uintType], false)),
    ("__builtin_floor", (doubleType, [doubleType], false)),
    ("__builtin_floorf", (floatType, [floatType], false)),
    ("__builtin_floorl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_huge_val", (doubleType, [], false)),
    ("__builtin_huge_valf", (floatType, [], false)),
    ("__builtin_huge_vall", (longDoubleType, [], false)),
    ("__builtin_inf", (doubleType, [], false)),
    ("__builtin_inff", (floatType, [], false)),
    ("__builtin_infl", (longDoubleType, [], false)),
    ("__builtin_memcpy", (voidPtrType, [voidPtrType, voidConstPtrType, sizeType], false)),
    ("__builtin_mempcpy", (voidPtrType, [voidPtrType, voidConstPtrType, sizeType], false)),
    ("__builtin_fmod", (doubleType, [doubleType], false)),
    ("__builtin_fmodf", (floatType, [floatType], false)),
    ("__builtin_fmodl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_frexp", (doubleType, [doubleType, intPtrType], false)),
    ("__builtin_frexpf", (floatType, [floatType, intPtrType], false)),
    ("__builtin_frexpl", (longDoubleType, [longDoubleType, intPtrType], false)),
    ("__builtin_ldexp", (doubleType, [doubleType, intType], false)),
    ("__builtin_ldexpf", (floatType, [floatType, intType], false)),
    ("__builtin_ldexpl", (longDoubleType, [longDoubleType, intType], false)),
    ("__builtin_log", (doubleType, [doubleType], false)),
    ("__builtin_logf", (floatType, [floatType], false)),
    ("__builtin_logl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_log10", (doubleType, [doubleType], false)),
    ("__builtin_log10f", (floatType, [floatType], false)),
    ("__builtin_log10l", (longDoubleType, [longDoubleType], false)),
    ("__builtin_modff", (floatType, [floatType, .TPtr floatType []], false)),
    ("__builtin_modfl", (longDoubleType, [longDoubleType, .TPtr longDoubleType []], false)),
    ("__builtin_nan", (doubleType, [charConstPtrType], false)),
    ("__builtin_nanf", (floatType, [charConstPtrType], false)),
    ("__builtin_nanl", (longDoubleType, [charConstPtrType], false)),
    ("__builtin_nans", (doubleType, [charConstPtrType], false)),
    ("__builtin_nansf", (floatType, [charConstPtrType], false)),
    ("__builtin_nansl", (longDoubleType, [charConstPtrType], false)),
    ("__builtin_next_arg", (voidPtrType, [], false)),
    ("__builtin_object_size", (sizeType, [voidPtrType, intType], false)),
    ("__builtin_parity", (intType, [uintType], false)),
    ("__builtin_parityl", (intType, [ulongType], false)),
    ("__builtin_parityll", (intType, [ulongLongType], false)),
    ("__builtin_popcount", (intType, [uintType], false)),
    ("__builtin_popcountl", (intType, [ulongType], false)),
    ("__builtin_popcountll", (intType, [ulongLongType], false)),
    ("__builtin_powi", (doubleType, [doubleType, intType], false)),
    ("__builtin_powif", (floatType, [floatType, intType], false)),
    ("__builtin_powil", (longDoubleType, [longDoubleType, intType], false)),
    ("__builtin_prefetch", (voidType, [voidConstPtrType], true)),
    ("__builtin_return", (voidType, [voidConstPtrType], false)),
    ("__builtin_return_address", (voidPtrType, [uintType], false)),
    ("__builtin_sin", (doubleType, [doubleType], false)),
    ("__builtin_sinf", (floatType, [floatType], false)),
    ("__builtin_sinl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_sinh", (doubleType, [doubleType], false)),
    ("__builtin_sinhf", (floatType, [floatType], false)),
    ("__builtin_sinhl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_sqrt", (doubleType, [doubleType], false)),
    ("__builtin_sqrtf", (floatType, [floatType], false)),
    ("__builtin_sqrtl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_stpcpy", (charPtrType, [charPtrType, charConstPtrType], false)),
    ("__builtin_strchr", (charPtrType, [charPtrType, charType], false)),
    ("__builtin_strcmp", (intType, [charConstPtrType, charConstPtrType], false)),
    ("__builtin_strcpy", (charPtrType, [charPtrType, charConstPtrType], false)),
    ("__builtin_strcspn", (uintType, [charConstPtrType, charConstPtrType], false)),
    ("__builtin_strncat", (charPtrType, [charPtrType, charConstPtrType, sizeType], false)),
    ("__builtin_strncmp", (intType, [charConstPtrType, charConstPtrType, sizeType], false)),
    ("__builtin_strncpy", (charPtrType, [charPtrType, charConstPtrType, sizeType], false)),
    ("__builtin_strspn", (intType, [charConstPtrType, charConstPtrType], false)),
    ("__builtin_strpbrk", (charPtrType, [charConstPtrType, charConstPtrType], false)),
    ("__builtin_tan", (doubleType, [doubleType], false)),
    ("__builtin_tanf", (floatType, [floatType], false)),
    ("__builtin_tanl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_tanh", (doubleType, [doubleType], false)),
    ("__builtin_tanhf", (floatType, [floatType], false)),
    ("__builtin_tanhl", (longDoubleType, [longDoubleType], false)),
    ("__builtin_va_end", (voidType, [voidPtrType], false)),
    ("__builtin_varargs_start", (voidType, [voidPtrType], false)),
    ("__builtin_va_start", (voidType, [voidPtrType, voidPtrType], false)),
    ("__builtin_stdarg_start", (voidType, [voidPtrType], false)),
    ("__builtin_va_arg", (voidType, [voidPtrType, sizeType], false)),
    ("__builtin_va_copy", (voidType, [voidPtrType, voidPtrType], false))
  ]
}

/-! ## GCC attributes -/

/-- The subset of GCC 5 attributes registered by CompCert. -/
def attributes : List (String × attribute_class) := [
  ("aligned", .Attr_type),
  ("may_alias", .Attr_type),
  ("visibility", .Attr_type),
  ("packed", .Attr_struct),
  ("designated_init", .Attr_struct),
  ("cdecl", .Attr_function),
  ("stdcall", .Attr_function),
  ("fastcall", .Attr_function),
  ("thiscall", .Attr_function),
  ("const", .Attr_function),
  ("noreturn", .Attr_name),
  ("cleanup", .Attr_name),
  ("common", .Attr_name),
  ("nocommon", .Attr_name),
  ("deprecated", .Attr_name),
  ("section", .Attr_name),
  ("shared", .Attr_name),
  ("tls_model", .Attr_name),
  ("unused", .Attr_name),
  ("used", .Attr_name),
  ("weak", .Attr_name),
  ("dllimport", .Attr_name),
  ("dllexport", .Attr_name),
  ("alway_inline", .Attr_name),
  ("gnu_inline", .Attr_name),
  ("artificial", .Attr_name),
  ("flatten", .Attr_name),
  ("error", .Attr_name),
  ("warning", .Attr_name),
  ("constructor", .Attr_name),
  ("destructor", .Attr_name),
  ("externally_visible", .Attr_name),
  ("interrupt", .Attr_name)
]

/-! ## Focused parity checks -/

#guard GCC.builtins.builtin_typedefs.length = 1
#guard GCC.builtins.builtin_functions.length = 136
#guard GCC.attributes.length = 33
#guard GCC.builtins.builtin_typedefs.head?.map Prod.fst = some "__builtin_va_list"
#guard GCC.attributes.head?.map Prod.fst = some "aligned"

end LCC.Cparser.GCC
