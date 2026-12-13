/-
  LCC — Lean C Compiler
  CompCert x86_32/Archi.v, common/AST.v, driver/Frontend.ml.
  These definitions do not change the architecture of LCC.Compiler.
-/
import LCC.Target.Spec
import LCC.Common.AST
import LCC.Cparser.Machine

namespace LCC.X86_32

abbrev System := Target.X86_32System

def machine : System → Cparser.Machine.t
  | .linux => Cparser.Machine.x86_32
  | .bsd => Cparser.Machine.x86_32_bsd

namespace Archi

def ptr64 : Bool := false
def big_endian : Bool := false
def align_int64 : Int := 4
def align_float64 : Int := 4
def splitlong : Bool := !ptr64
def win64 : Bool := false

theorem splitlong_ptr32 (_ : splitlong = true) : ptr64 = false := rfl

-- The two x86 models have identical floating-point policies. Share exactly
-- these operations with the existing IEEE implementation.
abbrev default_nan_64 := LCC.Archi.default_nan_64
abbrev default_nan_32 := LCC.Archi.default_nan_32
abbrev choose_nan_64 := LCC.Archi.choose_nan_64
abbrev choose_nan_32 := LCC.Archi.choose_nan_32
abbrev fma_order {α : Type} := @LCC.Archi.fma_order α
abbrev fma_invalid_mul_is_nan := LCC.Archi.fma_invalid_mul_is_nan
abbrev float_of_single_preserves_sNaN := LCC.Archi.float_of_single_preserves_sNaN
abbrev float_conversion_default_nan := LCC.Archi.float_conversion_default_nan

theorem choose_nan_64_idem (n : Bool × Pos) :
    choose_nan_64 [n, n] = choose_nan_64 [n] := rfl
theorem choose_nan_32_idem (n : Bool × Pos) :
    choose_nan_32 [n, n] = choose_nan_32 [n] := rfl

end Archi

theorem target_agreement (s : System) :
    let t := Target.x86_32 s
    t.ptr64 = Archi.ptr64 ∧ t.big_endian = Archi.big_endian ∧
    t.align_int64 = Archi.align_int64 ∧ t.align_float64 = Archi.align_float64 ∧
    t.splitlong = Archi.splitlong ∧ t.win64 = Archi.win64 ∧ t.pointerBits = 32 := by
  cases s <;> decide

abbrev Ptrofs := LCC.Int32
theorem ptrofs_type (s : System) : (Target.x86_32 s).Ptrofs = Ptrofs := rfl
def Tptr : Typ := .Tint
def Mptr : MemoryChunk := .Mint32
def Xsize_t : Xtype := .Xint

/-- Signatures remain in the shared AST. Only the projection of Xptr changes. -/
def proj_xtype : Xtype → Typ
  | .Xptr => Tptr
  | t => LCC.proj_xtype t

def proj_sig_args (s : Signature) := s.sig_args.map proj_xtype
def proj_sig_res (s : Signature) := proj_xtype s.sig_res

theorem type_of_Mptr : type_of_chunk Mptr = Tptr := rfl
theorem chunk_of_Tptr : chunk_of_type Tptr = Mptr := rfl
theorem proj_inj_type (t : Typ) : proj_xtype (inj_type t) = t := by cases t <;> rfl

theorem machine_layout (sys : System) :
    (machine sys).sizeof_ptr = 4 ∧ (machine sys).sizeof_long = 4 ∧
    (machine sys).sizeof_intreg = 4 ∧ (machine sys).sizeof_size_t = 4 ∧
    (machine sys).bigendian = Archi.big_endian ∧
    ((machine sys).alignof_longlong : Int) = Archi.align_int64 ∧
    ((machine sys).alignof_double : Int) = Archi.align_float64 := by
  cases sys <;> decide

/-- A 32-bit pointer displacement, reduced modulo 2^32. -/
def offset (base : Ptrofs) (delta : Int) : Ptrofs := I32.add base (I32.repr delta)

theorem offset_unsigned (base : Ptrofs) (delta : Int) :
    I32.unsigned (offset base delta) = (I32.unsigned base + delta) % I32.modulus := by
  rw [offset, I32.add_unsigned]
  rw [I32.unsigned_repr_eq, I32.unsigned_repr_eq, Int.add_emod_emod]

end LCC.X86_32
