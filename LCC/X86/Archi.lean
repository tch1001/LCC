/-
  LCC — Lean C Compiler
  Port of CompCert `x86_64/Archi.v` — architecture-dependent parameters for
  x86 in 64-bit mode.  Source of truth: /home/degen2/lcc/x86_64/Archi.v.

  This is the single home of the `LCC.Archi` namespace; it sits below
  `LCC.Lib.Integers`/`LCC.Lib.Floats`/`LCC.Common.AST` in the import order and
  depends only on `LCC.Lib.Positive` (for the NaN payloads).

  Conventions:
  - Coq `Z` → Lean `Int`; Coq `bool` → Lean `Bool`; Coq `positive` → `Pos`.
  - `iter_nat n _ xO xH` → `Pos.iterXO n .xH` (`= 2^n`).
  - `Parameter win64 : bool` is an axiom in Coq; LCC targets the ELF/System-V
    x86-64 ABI, so it is the definition `win64 := false` here (no axioms).
  - `Global Opaque` has no counterpart: proofs downstream freely unfold these
    constants (CompCert proves most things by `destruct Archi.ptr64`).
-/
import LCC.Lib.Positive

namespace LCC

/-- Coq `iter_nat n _ xO xH`-style payload builder: `iterXO n p = 2^n * p`.
    Used for the architecture-default quiet-NaN payloads. -/
def Pos.iterXO : Nat → Pos → Pos
  | 0, p => p
  | n + 1, p => .xO (iterXO n p)

namespace Archi

/-- `Archi.ptr64`: pointers are 64 bits wide (x86-64). -/
def ptr64 : Bool := true

/-- `Archi.big_endian`: x86 is little-endian. -/
def big_endian : Bool := false

/-- `Archi.align_int64`: natural alignment of 64-bit integers (x86-64 ABI). -/
def align_int64 : Int := 8

/-- `Archi.align_float64`: natural alignment of 64-bit floats (x86-64 ABI). -/
def align_float64 : Int := 8

/-- `Archi.splitlong := negb ptr64`: 64-bit integers are native on this
    target, so they are never split into two 32-bit halves. -/
def splitlong : Bool := !ptr64

/-- `Archi.splitlong_ptr32`. -/
theorem splitlong_ptr32 (h : splitlong = true) : ptr64 = false := by
  simp [splitlong, ptr64] at h

/-- `Archi.default_nan_64 := (true, iter_nat 51 _ xO xH)`: negative quiet
    NaN, payload `2^51` (the quiet bit alone). -/
def default_nan_64 : Bool × Pos := (true, Pos.iterXO 51 .xH)

/-- `Archi.default_nan_32 := (true, iter_nat 22 _ xO xH)`. -/
def default_nan_32 : Bool × Pos := (true, Pos.iterXO 22 .xH)

/-- `Archi.choose_nan_64`: "always choose the first NaN argument, if any". -/
def choose_nan_64 (l : List (Bool × Pos)) : Bool × Pos :=
  match l with
  | [] => default_nan_64
  | n :: _ => n

/-- `Archi.choose_nan_32`. -/
def choose_nan_32 (l : List (Bool × Pos)) : Bool × Pos :=
  match l with
  | [] => default_nan_32
  | n :: _ => n

/-- `Archi.choose_nan_64_idem`. -/
theorem choose_nan_64_idem (n : Bool × Pos) :
    choose_nan_64 [n, n] = choose_nan_64 [n] := rfl

/-- `Archi.choose_nan_32_idem`. -/
theorem choose_nan_32_idem (n : Bool × Pos) :
    choose_nan_32 [n, n] = choose_nan_32 [n] := rfl

/-- `Archi.fma_order`: the order in which `fma` examines its arguments when
    selecting a NaN payload (identity on x86). -/
def fma_order {A : Type} (x y z : A) : A × A × A := (x, y, z)

/-- `Archi.fma_invalid_mul_is_nan`. -/
def fma_invalid_mul_is_nan : Bool := false

/-- `Archi.float_of_single_preserves_sNaN`. -/
def float_of_single_preserves_sNaN : Bool := false

/-- `Archi.float_conversion_default_nan`. -/
def float_conversion_default_nan : Bool := false

/-- `Archi.win64` (Coq: `Parameter win64 : bool`, the ABI selector).
    LCC targets the ELF/System-V x86-64 ABI. -/
def win64 : Bool := false

end Archi

end LCC
