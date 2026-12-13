/-
  LCC — CompCert riscV/Archi.v, configure and target-dependent parts of AST.v.
  Keep the width explicit. The shared AST contains x86-specialized operations
  such as LCC.proj_xtype and LCC.Mptr that cannot be used for ILP32D.
-/
import LCC.Common.AST
import LCC.Target.Spec

namespace LCC.RISCV

inductive Model where
  | rv32 | rv64
  deriving Repr, DecidableEq, Inhabited

namespace Model

def target : Model → Target
  | .rv32 => .rv32
  | .rv64 => .rv64

def ofTarget : Target → Option Model
  | .rv32 => some .rv32
  | .rv64 => some .rv64
  | _ => none

theorem ofTarget_iff (t : Target) (m : Model) : ofTarget t = some m ↔ t = m.target := by
  cases t <;> cases m <;> simp [ofTarget, target]

def ptr64 (t : Model) := t.target.ptr64

def abi : Model → String
  | .rv32 => "ilp32d"
  | .rv64 => "lp64d"

def big_endian (t : Model) := t.target.big_endian
def align_int64 (t : Model) := t.target.align_int64
def align_float64 (t : Model) := t.target.align_float64
def splitlong (t : Model) := t.target.splitlong
def xlen (t : Model) := t.target.pointerBits
def bytes (t : Model) := t.target.pointerBytes
abbrev Ptrofs (t : Model) := t.target.Ptrofs

theorem splitlong_ptr32 (t : Model) (h : t.splitlong) : t.ptr64 = false := by
  exact t.target.splitlong_ptr32 h

def Tptr (t : Model) : Typ := if t.ptr64 then .Tlong else .Tint
def Mptr (t : Model) : MemoryChunk := if t.ptr64 then .Mint64 else .Mint32
def Xsize_t (t : Model) : Xtype := if t.ptr64 then .Xlong else .Xint

def proj_xtype (t : Model) : Xtype → Typ
  | .Xfloat => .Tfloat
  | .Xlong => .Tlong
  | .Xsingle => .Tsingle
  | .Xptr => t.Tptr
  | .Xany32 => .Tany32
  | .Xany64 => .Tany64
  | _ => .Tint

def proj_sig_args (t : Model) (s : Signature) := s.sig_args.map t.proj_xtype
def proj_sig_res (t : Model) (s : Signature) := t.proj_xtype s.sig_res

theorem proj_inj_type (t : Model) (ty : Typ) : t.proj_xtype (inj_type ty) = ty := by
  cases ty <;> rfl

theorem pointer_compatibility (t : Model) :
    type_of_chunk t.Mptr = t.Tptr ∧ chunk_of_type t.Tptr = t.Mptr ∧
    typesize t.Tptr = t.bytes ∧ t.proj_xtype t.Xsize_t = t.Tptr ∧
    t.xlen = 8 * t.bytes := by
  cases t <;> decide

end Model

namespace Archi

/-- Arithmetic, including conversions, uses positive canonical quiet NaNs.
    Sign manipulation instructions are a separate case. -/
def default_nan_64 : Bool × Pos := (false, Pos.ofNat2 (2 ^ 51))
def default_nan_32 : Bool × Pos := (false, Pos.ofNat2 (2 ^ 22))
def choose_nan_64 (_ : List (Bool × Pos)) := default_nan_64
def choose_nan_32 (_ : List (Bool × Pos)) := default_nan_32
theorem choose_nan_64_idem (n : Bool × Pos) : choose_nan_64 [n, n] = choose_nan_64 [n] := rfl
theorem choose_nan_32_idem (n : Bool × Pos) : choose_nan_32 [n, n] = choose_nan_32 [n] := rfl
def fma_order {α : Type} (x y z : α) := (x, y, z)
def fma_invalid_mul_is_nan := false
def float_of_single_preserves_sNaN := false
def float_conversion_default_nan := true

end Archi
end LCC.RISCV
