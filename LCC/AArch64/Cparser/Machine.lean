/- The target-dependent parameters of the C front end: the configuration that
   Frontend.init installs for AArch64, aarch64/CBuiltins.ml and
   aarch64/Machregsaux.ml. -/
import LCC.AArch64.Conventions
import LCC.Cparser.C
import LCC.Cparser.Machine

namespace LCC.AArch64

variable [abi : ABI]

/-- `Machine.config` as set by the driver: char is unsigned on Linux and
    signed on macOS. Everything else does not depend on the ABI, also by
    computation. -/
def Cparser.Machine.config : LCC.Cparser.Machine.t :=
  { LCC.Cparser.Machine.aarch64 with
    char_signed := match abi.kind with
      | .AAPCS64 => false
      | .Apple => true
    wchar_ikind := match abi.kind with
      | .AAPCS64 => .IUInt
      | .Apple => .IInt }

theorem Cparser.Machine.config_eq : config = match abi.kind with
    | .AAPCS64 => LCC.Cparser.Machine.aarch64
    | .Apple => LCC.Cparser.Machine.aarch64_apple := by
  unfold config
  split <;> rfl

namespace CBuiltins

/-- For AAPCS64 a structure of 32 bytes with alignment 8, passed by
    reference; for Apple a pointer. -/
def va_list_type : C.typ := match abi.kind with
  | .AAPCS64 => .TArray (.TInt .IULong []) (some 4) []
  | .Apple => .TPtr (.TVoid []) []

def size_va_list : Nat := match abi.kind with
  | .AAPCS64 => 32
  | .Apple => 8

def va_list_scalar : Bool := match abi.kind with
  | .AAPCS64 => false
  | .Apple => true

/-- The dummy types `__int128_t` and `__uint128_t` that CompCert declares for
    the headers of macOS are missing: the shared preparser does not know them
    as type names. -/
def builtins : C.builtins :=
  let double : C.typ := .TFloat .FDouble []
  let int (ik : C.ikind) : C.typ := .TInt ik []
  { builtin_typedefs := [("__builtin_va_list", va_list_type)]
    builtin_functions := [
      ("__builtin_cls", (int .IInt, [int .IInt], false)),
      ("__builtin_clsl", (int .IInt, [int .ILong], false)),
      ("__builtin_clsll", (int .IInt, [int .ILongLong], false)),
      ("__builtin_fmadd", (double, [double, double, double], false)),
      ("__builtin_fmsub", (double, [double, double, double], false)),
      ("__builtin_fnmadd", (double, [double, double, double], false)),
      ("__builtin_fnmsub", (double, [double, double, double], false)),
      ("__builtin_fmax", (double, [double, double], false)),
      ("__builtin_fmin", (double, [double, double], false))] }

/-- Memory references in extended asm statements. -/
def asm_mem_argument (arg : String) : String := s!"[{arg}]"

end CBuiltins

namespace Machregsaux

omit abi

def is_scratch_register (s : String) : Bool :=
  ["X16", "x16", "W16", "w16", "X30", "x30", "W30", "w30"].contains s

/-- `Machregsnames.register_by_name`: the case does not matter. -/
def register_by_name (s : String) : Option Mreg := AArch64.register_by_name s.toUpper

end Machregsaux
end LCC.AArch64
