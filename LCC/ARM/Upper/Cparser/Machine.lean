/- The target-dependent parameters of the C front end: the configuration that
   Frontend.init installs for ARM, arm/CBuiltins.ml and arm/Machregsaux.ml. -/
import LCC.ARM.Upper.Base
import LCC.ARM.Upper.Conventions
import LCC.Cparser.C
import LCC.Cparser.Machine

namespace LCC.ARM.Upper

variable [Conf]

/-- `Machine.config` as set by the driver. -/
def Cparser.Machine.config : LCC.Cparser.Machine.t :=
  if Conf.cfg.big_endian then LCC.Cparser.Machine.arm_bigendian else LCC.Cparser.Machine.arm_littleendian

namespace CBuiltins
omit [Conf]

def va_list_type : C.typ := .TPtr (.TVoid []) []
def size_va_list : Nat := 4
def va_list_scalar : Bool := true

def builtins : C.builtins :=
  let int (ik : C.ikind) (a : C.attributes) : C.typ := .TInt ik a
  let ptr (t : C.typ) : C.typ := .TPtr t []
  let void : C.typ := .TVoid []
  { builtin_typedefs := [("__builtin_va_list", va_list_type)]
    builtin_functions := [
      ("__builtin_read16_reversed", (int .IUShort [], [ptr (int .IUShort [.AConst])], false)),
      ("__builtin_read32_reversed", (int .IUInt [], [ptr (int .IUInt [.AConst])], false)),
      ("__builtin_write16_reversed", (void, [ptr (int .IUShort []), int .IUShort []], false)),
      ("__builtin_write32_reversed", (void, [ptr (int .IUInt []), int .IUInt []], false)),
      ("__builtin_dmb", (void, [], false)),
      ("__builtin_dsb", (void, [], false)),
      ("__builtin_isb", (void, [], false))] }

/-- Memory references in extended asm statements. -/
def asm_mem_argument (arg : String) : String := s!"[{arg}, #0]"

end CBuiltins

namespace Machregsaux
omit [Conf]

def is_scratch_register (s : String) : Bool := ARM.is_scratch_register s

/-- `Machregsnames.register_by_name`: the case does not matter. -/
def register_by_name (s : String) : Option Mreg := ARM.register_by_name s.toUpper

end Machregsaux
end LCC.ARM.Upper
