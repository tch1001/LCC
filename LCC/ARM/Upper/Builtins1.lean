/- CompCert `arm/Builtins1.v`: ARM has no built-in functions with a known
   semantics besides the standard ones. -/
import LCC.ARM.Upper.Builtins0

namespace LCC.ARM.Upper

/-- Builtins1.v `platform_builtin`. -/
inductive platform_builtin : Type where
  deriving DecidableEq

/-- Builtins1.v `platform_builtin_table`. -/
def platform_builtin_table : List (String × platform_builtin) := []

/-- Builtins1.v `platform_builtin_sig`. -/
def platform_builtin_sig (b : platform_builtin) : Signature := nomatch b

/-- Builtins1.v `platform_builtin_sem`. -/
def platform_builtin_sem (b : platform_builtin) :
    builtin_sem (platform_builtin_sig b).sig_res := nomatch b

end LCC.ARM.Upper
