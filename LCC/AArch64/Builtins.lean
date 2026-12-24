/- The builtin functions of common/Builtins.v for AArch64. -/
import LCC.AArch64.Events

namespace LCC.AArch64

/-- AArch64 has no builtin functions of its own: `aarch64/Builtins1.v` defines
    an empty type, so the functions of `Builtins.v` are the standard ones. -/
abbrev builtin_function := standard_builtin

/-- `Builtins.lookup_builtin_function`. -/
abbrev lookup_builtin_function (name : String) (sg : Signature) : Option builtin_function :=
  lookup_builtin standard_builtin_sig name sg standard_builtin_table

end LCC.AArch64
