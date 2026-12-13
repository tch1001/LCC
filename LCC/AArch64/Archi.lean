/- CompCert aarch64/Archi.v. ABI selection is an explicit argument. -/
import LCC.Target.Float

namespace LCC.AArch64.Archi

inductive AbiKind where
  | AAPCS64
  | Apple
  deriving DecidableEq, Repr, Inhabited

def abi : Target.AArch64System → AbiKind
  | .linux => .AAPCS64
  | .macos => .Apple

/-- Both systems use the same data model and FP policy. -/
def arch := Target.aarch64 .linux

def ptr64 := arch.ptr64
def big_endian := arch.big_endian
def align_int64 := arch.align_int64
def align_float64 := arch.align_float64
def splitlong := arch.splitlong

theorem params (sys : Target.AArch64System) :
    let t := Target.aarch64 sys
    t.ptr64 = ptr64 ∧ t.big_endian = big_endian ∧ t.align_int64 = align_int64 ∧
    t.align_float64 = align_float64 ∧ t.splitlong = splitlong := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem splitlong_ptr32 (h : splitlong = true) : ptr64 = false := by contradiction

abbrev Payload := Target.Payload

def default_nan_64 := arch.default_nan_64
def default_nan_32 := arch.default_nan_32
def choose_nan_64 := arch.choose_nan_64
def choose_nan_32 := arch.choose_nan_32

theorem choose_nan_64_idem (n : Payload) :
    choose_nan_64 [n, n] = choose_nan_64 [n] := arch.choose_nan_64_idem n
theorem choose_nan_32_idem (n : Payload) :
    choose_nan_32 [n, n] = choose_nan_32 [n] := arch.choose_nan_32_idem n

def fma_order {α : Type} (x y z : α) := arch.fma_order x y z
def fma_invalid_mul_is_nan := arch.fma_invalid_mul_is_nan
def float_of_single_preserves_sNaN := arch.float_of_single_preserves_sNaN
def float_conversion_default_nan := arch.float_conversion_default_nan

theorem nan_policy (sys : Target.AArch64System) :
    let t := Target.aarch64 sys
    t.choose_nan_64 = choose_nan_64 ∧ t.choose_nan_32 = choose_nan_32 ∧
    t.fma_invalid_mul_is_nan = true ∧ t.float_of_single_preserves_sNaN = false ∧
    t.float_conversion_default_nan = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end LCC.AArch64.Archi
