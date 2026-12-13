/-
  The choice made by driver/Frontend.ml:init, expressed without mutable
  state. Use the pre-existing cparser/Machine records for each ABI.
-/
import LCC.Target.Spec
import LCC.Driver.Frontend

namespace LCC.Target

open Cparser

/-- Cygwin follows CompCert 3.17's x86 model 64 branch. The Win64 calling
    convention is a separate architecture parameter. -/
def machine : Target → Machine.t
  | .x86_32 .linux => Machine.x86_32
  | .x86_32 .bsd => Machine.x86_32_bsd
  | .x86_64 _ => Machine.x86_64
  | .rv32 => Machine.rv32
  | .rv64 => Machine.rv64
  | .aarch64 .linux => Machine.aarch64
  | .aarch64 .macos => Machine.aarch64_apple
  | .arm _ false _ => Machine.arm_littleendian
  | .arm _ true _ => Machine.arm_bigendian
  | .powerpc .ppc32 .linux => Machine.ppc_32_linux_bigendian
  | .powerpc .ppc32 .eabi => Machine.ppc_32_bigendian
  | .powerpc .ppc32 .diab => Machine.ppc_32_diab_bigendian
  | .powerpc _ .linux => Machine.ppc_32_r64_linux_bigendian
  | .powerpc _ .eabi => Machine.ppc_32_r64_bigendian
  | .powerpc _ .diab => Machine.ppc_32_r64_diab_bigendian

theorem machine_built : built.machine = Machine.config := rfl

theorem machine_layout (t : Target) :
    t.machine.sizeof_ptr = t.pointerBytes ∧ t.machine.alignof_ptr = t.pointerBytes ∧
    t.machine.sizeof_size_t = t.pointerBytes ∧ t.machine.sizeof_ptrdiff_t = t.pointerBytes ∧
    t.machine.bigendian = t.big_endian ∧ t.machine.bitfields_msb_first = t.big_endian ∧
    (t.machine.alignof_double : Int) = t.align_float64 ∧
    (t.machine.alignof_longlong : Int) = t.align_int64 ∧
    t.machine.sizeof_intreg = (if t.splitlong then 4 else 8) := by
  cases t with
  | arm _ e _ => cases e <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | powerpc m s => cases m <;> cases s <;> decide
  | x86_32 s | x86_64 s | aarch64 s => cases s <;> decide
  | rv32 | rv64 => decide

/-- The wchar_t macro supplied by Frontend.abi_macros. -/
def abi_macros (t : Target) : List String :=
  [s!"-D__COMPCERT_WCHAR_TYPE__={Cprint.name_of_ikind t.machine.wchar_ikind}"]

def sizeof_ikind (t : Target) : C.ikind → Nat
  | .IBool | .IChar | .ISChar | .IUChar => 1
  | .IInt | .IUInt => t.machine.sizeof_int
  | .IShort | .IUShort => t.machine.sizeof_short
  | .ILong | .IULong => t.machine.sizeof_long
  | .ILongLong | .IULongLong => t.machine.sizeof_longlong

def sizeof_fkind (t : Target) : C.fkind → Nat
  | .FFloat16 => 2
  | .FFloat => t.machine.sizeof_float
  | .FDouble => t.machine.sizeof_double
  | .FLongDouble => t.machine.sizeof_longdouble

def is_signed_ikind (t : Target) : C.ikind → Bool
  | .IChar => t.machine.char_signed
  | .ISChar | .IInt | .IShort | .ILong | .ILongLong => true
  | .IBool | .IUChar | .IUInt | .IUShort | .IULong | .IULongLong => false

def size_t_ikind (t : Target) : C.ikind := if t.ptr64 then .IULong else .IUInt
def ptrdiff_t_ikind (t : Target) : C.ikind := if t.ptr64 then .ILong else .IInt

theorem pointer_kinds (t : Target) :
    t.sizeof_ikind t.size_t_ikind = t.machine.sizeof_size_t ∧
    t.sizeof_ikind t.ptrdiff_t_ikind = t.machine.sizeof_ptrdiff_t ∧
    t.is_signed_ikind t.size_t_ikind = false ∧ t.is_signed_ikind t.ptrdiff_t_ikind = true := by
  cases t with
  | arm _ e _ => cases e <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | powerpc m s => cases m <;> cases s <;> decide
  | x86_32 s | x86_64 s | aarch64 s => cases s <;> decide
  | rv32 | rv64 => decide

theorem built_cutil :
    built.abi_macros = Frontend.abi_macros ∧
    built.sizeof_ikind = Cutil.sizeof_ikind ∧ built.sizeof_fkind = Cutil.sizeof_fkind ∧
    built.is_signed_ikind = Cutil.is_signed_ikind ∧
    built.size_t_ikind = Cutil.size_t_ikind () ∧ built.ptrdiff_t_ikind = Cutil.ptrdiff_t_ikind () := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩ <;> funext k <;> cases k <;> rfl

end LCC.Target
