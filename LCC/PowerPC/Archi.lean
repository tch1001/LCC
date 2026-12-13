/-
  LCC — PowerPC target parameters. Port of powerpc/Archi.v, extractionMachdep.v
  and the EREF choice in powerpc/Asmexpand.ml. The instruction-set extension
  does not change the data model or the calling convention.
-/
import LCC.Common.AST
import LCC.Target.Spec

namespace LCC.PowerPC

abbrev Model := Target.PpcModel
abbrev Platform := Target.PpcSystem

structure Config where
  model : Model
  platform : Platform
  deriving DecidableEq, Repr

def Config.target (c : Config) : Target := .powerpc c.model c.platform

def Config.ofTarget : Target → Option Config
  | .powerpc m s => some ⟨m, s⟩
  | _ => none

theorem Config.roundtrip (c : Config) : Config.ofTarget c.target = some c := rfl

namespace Archi

def ptr64 : Bool := false
def big_endian : Bool := true
def align_int64 : Int := 8
def align_float64 : Int := 8

def ppc64 (c : Config) : Bool := c.model != .ppc32
def eref (c : Config) : Bool := c.model == .e5500
def single_passed_as_single (c : Config) : Bool := c.platform != .diab
def splitlong (c : Config) : Bool := !ppc64 c

theorem splitlong_ptr32 (c : Config) (_ : splitlong c = true) : ptr64 = false := rfl

theorem eref_ppc64 (c : Config) (h : eref c) : ppc64 c := by
  unfold eref at h
  simp only [beq_iff_eq] at h
  rw [ppc64, h]
  rfl

def default_nan_64 : Bool × Pos := (false, Pos.iterXO 51 .xH)
def default_nan_32 : Bool × Pos := (false, Pos.iterXO 22 .xH)

def choose_nan_64 (l : List (Bool × Pos)) : Bool × Pos := l.headD default_nan_64
def choose_nan_32 (l : List (Bool × Pos)) : Bool × Pos := l.headD default_nan_32
theorem choose_nan_64_idem (n : Bool × Pos) : choose_nan_64 [n,n] = choose_nan_64 [n] := rfl
theorem choose_nan_32_idem (n : Bool × Pos) : choose_nan_32 [n,n] = choose_nan_32 [n] := rfl

def fma_order {α : Type} (x y z : α) : α × α × α := (x, z, y)
def fma_invalid_mul_is_nan : Bool := false
def float_of_single_preserves_sNaN : Bool := true
def float_conversion_default_nan : Bool := false

theorem parameters (c : Config) :
    c.target.ptr64 = ptr64 ∧ c.target.big_endian = big_endian ∧
    c.target.align_int64 = align_int64 ∧ c.target.align_float64 = align_float64 ∧
    c.target.splitlong = splitlong c := by
  rcases c with ⟨m, p⟩
  cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Archi

/-- The shared AST has some x86-specific projections. PowerPC uses the
    target-independent constructors and projects pointers to 32-bit integers. -/
abbrev Ptrofs := BitVec 32
def Tptr : Typ := .Tint
def Mptr : MemoryChunk := .Mint32
def Xsize_t : Xtype := .Xint

def proj_xtype : Xtype → Typ
  | .Xptr => Tptr
  | t => LCC.proj_xtype t

def proj_sig_args (s : Signature) : List Typ := s.sig_args.map proj_xtype
def proj_sig_res (s : Signature) : Typ := proj_xtype s.sig_res

theorem proj_inj_type (t : Typ) : proj_xtype (inj_type t) = t := by cases t <;> rfl
theorem type_of_Mptr : type_of_chunk Mptr = Tptr := rfl

end LCC.PowerPC
