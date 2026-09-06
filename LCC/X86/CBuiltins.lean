/-
  LCC — Lean C Compiler
  Port of CompCert `x86/CBuiltins.ml` — processor-dependent builtin C
  declarations and the extended-asm memory-operand formatter.

  The OCaml module is unverified frontend glue.  This port uses the existing
  `LCC.C` AST and `C.builtins` record; no frontend module is modified here.
  The selected target values are supplied by `LCC.Archi`.
-/
import LCC.Cparser.C
import LCC.X86.Archi

namespace LCC

namespace CBuiltins

/-! ## Target-dependent `va_list` representation -/

/-- `CBuiltins.va_list_type` for the x86 target. -/
def va_list_type : C.typ :=
  if Archi.ptr64 then
    if Archi.win64 then
      .TPtr (.TVoid []) []
    else
      .TArray (.TInt .IULong []) (some 3) []
  else
    .TPtr (.TVoid []) []

/-- `CBuiltins.va_list_scalar`: whether `va_list` is represented as a pointer. -/
def va_list_scalar : Bool :=
  if Archi.ptr64 then Archi.win64 else true

/-- `CBuiltins.size_va_list`, in bytes. -/
def size_va_list : Nat :=
  if Archi.ptr64 then
    if Archi.win64 then 8 else 3 * 8
  else
    4

/-! ## Processor-dependent builtin declarations -/

/-- `CBuiltins.builtins`: the x86 builtin typedef and function declarations. -/
def builtins : C.builtins :=
  { builtin_typedefs :=
      [("__builtin_va_list", va_list_type)]
    builtin_functions :=
      [ -- Float arithmetic
        ("__builtin_fmax",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble []], false))
      , ("__builtin_fmin",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble []], false))
      , ("__builtin_fmadd",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false))
      , ("__builtin_fmsub",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false))
      , ("__builtin_fnmadd",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false))
      , ("__builtin_fnmsub",
          (.TFloat .FDouble [],
            [.TFloat .FDouble [], .TFloat .FDouble [], .TFloat .FDouble []], false))
        -- Memory accesses
      , ("__builtin_read16_reversed",
          (.TInt .IUShort [],
            [.TPtr (.TInt .IUShort [.AConst]) []], false))
      , ("__builtin_read32_reversed",
          (.TInt .IUInt [],
            [.TPtr (.TInt .IUInt [.AConst]) []], false))
      , ("__builtin_write16_reversed",
          (.TVoid [],
            [.TPtr (.TInt .IUShort []) [], .TInt .IUShort []], false))
      , ("__builtin_write32_reversed",
          (.TVoid [],
            [.TPtr (.TInt .IUInt []) [], .TInt .IUInt []], false)) ] }

/-- `CBuiltins.asm_mem_argument`: expand an extended-asm memory operand. -/
def asm_mem_argument (arg : String) : String := s!"0({arg})"

end CBuiltins

end LCC
