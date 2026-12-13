/- CompCert aarch64/Archi.v. ABI selection is an explicit argument. -/
import LCC.Lib.Positive
import LCC.Target.Spec

namespace LCC.AArch64.Archi

inductive AbiKind where
  | AAPCS64
  | Apple
  deriving DecidableEq, Repr, Inhabited

def abi : Target.AArch64System → AbiKind
  | .linux => .AAPCS64
  | .macos => .Apple

private def arch := Target.aarch64 .linux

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

abbrev Payload := Bool × Pos

def default_nan_64 : Payload := (false, Pos.ofNat2 (2 ^ 51))
def default_nan_32 : Payload := (false, Pos.ofNat2 (2 ^ 22))

/-- First signaling NaN, falling back to the first NaN or the default. -/
def choose_nan (signaling : Pos → Bool) (d : Payload) (l : List Payload) : Payload :=
  (l.find? (fun n => signaling n.2)).getD (l.headD d)

theorem choose_nan_idem (f : Pos → Bool) (d n : Payload) :
    choose_nan f d [n, n] = choose_nan f d [n] := by
  cases h : f n.2 <;> simp [choose_nan, List.find?, h, List.headD]

def choose_nan_64 := choose_nan (fun p => !p.toNat.testBit 51) default_nan_64
def choose_nan_32 := choose_nan (fun p => !p.toNat.testBit 22) default_nan_32

theorem choose_nan_64_idem (n : Payload) :
    choose_nan_64 [n, n] = choose_nan_64 [n] := choose_nan_idem _ _ _
theorem choose_nan_32_idem (n : Payload) :
    choose_nan_32 [n, n] = choose_nan_32 [n] := choose_nan_idem _ _ _

def fma_order {α : Type} (x y z : α) := (z, x, y)
def fma_invalid_mul_is_nan := true
def float_of_single_preserves_sNaN := false
def float_conversion_default_nan := false

end LCC.AArch64.Archi
