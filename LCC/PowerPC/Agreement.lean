/- Agreement with the target-indexed C machine and floating-point policies. -/
import LCC.PowerPC.Archi
import LCC.Target.Float
import LCC.Target.Machine

namespace LCC.PowerPC

theorem Config.machine_agreement (c : Config) :
    let m := c.target.machine
    m.sizeof_intreg = (if Archi.ppc64 c then 8 else 4) ∧
    m.sizeof_ptr = 4 ∧ m.sizeof_long = 4 ∧ m.sizeof_longlong = 8 ∧
    m.bigendian = Archi.big_endian ∧ m.bitfields_msb_first = true ∧
    m.wchar_ikind = (if c.platform = .diab then .IUShort else .ILong) ∧
    m.struct_return_style = (if c.platform = .linux then .SR_ref else .SR_int1to8) := by
  rcases c with ⟨m, p⟩
  cases m <;> cases p <;> decide

theorem Config.float_agreement (c : Config) (ns : List Target.Payload)
    {α : Type} (x y z : α) :
    c.target.choose_nan_64 ns = Archi.choose_nan_64 ns ∧
    c.target.choose_nan_32 ns = Archi.choose_nan_32 ns ∧
    c.target.fma_order x y z = Archi.fma_order x y z ∧
    c.target.fma_invalid_mul_is_nan = Archi.fma_invalid_mul_is_nan ∧
    c.target.float_of_single_preserves_sNaN = Archi.float_of_single_preserves_sNaN ∧
    c.target.float_conversion_default_nan = Archi.float_conversion_default_nan := by
  cases ns <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end LCC.PowerPC
