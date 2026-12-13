/-
  LCC — Lean C Compiler
  Shared target parameters from CompCert 3.17 configure, */Archi.v and
  */extractionMachdep.v. Independent of the built-in x86-64 instantiation.
-/
namespace LCC

namespace Target

inductive ArmModel where
  | armv6 | armv6t2 | armv7a | armv7r | armv7m
  deriving Repr, DecidableEq

inductive ArmAbi where
  | eabi | hardfloat
  deriving Repr, DecidableEq

inductive PpcModel where
  | ppc32 | ppc64 | e5500
  deriving Repr, DecidableEq

inductive PpcSystem where
  | linux | eabi | diab
  deriving Repr, DecidableEq

inductive X86_32System where
  | linux | bsd
  deriving Repr, DecidableEq

inductive X86_64System where
  | linux | bsd | macos | cygwin
  deriving Repr, DecidableEq

inductive AArch64System where
  | linux | macos
  deriving Repr, DecidableEq

end Target

/-- The distinct configurations of CompCert's documented targets. A value
    denotes a machine and ABI, without asserting that LCC can emit code for it.
    There is deliberately no default instance for failed target lookups. -/
inductive Target where
  | arm (model : Target.ArmModel) (big : Bool) (abi : Target.ArmAbi)
  | powerpc (model : Target.PpcModel) (system : Target.PpcSystem)
  | x86_32 (system : Target.X86_32System)
  | x86_64 (system : Target.X86_64System)
  | rv32 | rv64
  | aarch64 (system : Target.AArch64System)
  deriving Repr, DecidableEq

namespace Target

/-- Current instantiation of the pre-expansion compiler and its proof. -/
def built : Target := .x86_64 .linux

def ptr64 : Target → Bool
  | .x86_64 _ | .aarch64 _ | .rv64 => true
  | .arm .. | .powerpc .. | .x86_32 _ | .rv32 => false

def big_endian : Target → Bool
  | .arm _ big _ => big
  | .powerpc .. => true
  | .x86_32 _ | .x86_64 _ | .aarch64 _ | .rv32 | .rv64 => false

def align_int64 : Target → Int
  | .x86_32 _ => 4
  | .arm .. | .powerpc .. | .x86_64 _ | .aarch64 _ | .rv32 | .rv64 => 8

def align_float64 (t : Target) : Int := t.align_int64

def win64 : Target → Bool
  | .x86_64 .cygwin => true
  | _ => false

/-- PPC64 and e5500 have native long operations but 32-bit pointers. -/
def splitlong : Target → Bool
  | .powerpc .ppc32 _ => true
  | .powerpc .ppc64 _ | .powerpc .e5500 _ => false
  | t => !t.ptr64

theorem splitlong_ptr32 (t : Target) (h : t.splitlong = true) :
    t.ptr64 = false := by
  cases t <;> first | rfl | contradiction

def pointerBits (t : Target) : Nat := if t.ptr64 then 64 else 32
def pointerBytes (t : Target) : Nat := if t.ptr64 then 8 else 4

/-- Width-indexed replacement for the fixed-width Ptrofs in Integers. -/
abbrev Ptrofs (t : Target) := BitVec t.pointerBits

theorem pointerBits_bytes (t : Target) : t.pointerBits = 8 * t.pointerBytes := by
  unfold pointerBits pointerBytes
  cases t.ptr64 <;> rfl

theorem pointerBits_pos (t : Target) : 0 < t.pointerBits := by
  unfold pointerBits
  split <;> decide

theorem pointerBits_range (t : Target) : t.pointerBits = 32 ∨ t.pointerBits = 64 := by
  unfold pointerBits
  split <;> simp

/-- A complete enumeration used for both name and configuration lookup. -/
def all : List Target :=
  [.x86_32 .linux, .x86_32 .bsd, .x86_64 .linux, .x86_64 .bsd,
   .x86_64 .macos, .x86_64 .cygwin, .rv32, .rv64,
   .aarch64 .linux, .aarch64 .macos] ++
  [ArmModel.armv6, .armv6t2, .armv7a, .armv7r, .armv7m].flatMap
    (fun m => [.arm m false .eabi, .arm m false .hardfloat,
               .arm m true .eabi, .arm m true .hardfloat]) ++
  [PpcModel.ppc32, .ppc64, .e5500].flatMap
    (fun m => [.powerpc m .linux, .powerpc m .eabi, .powerpc m .diab])

theorem all_complete (t : Target) : t ∈ all := by
  cases t with
  | arm m e a => cases m <;> cases e <;> cases a <;> decide
  | powerpc m s => cases m <;> cases s <;> decide
  | x86_32 s | x86_64 s | aarch64 s => cases s <;> decide
  | rv32 | rv64 => decide

theorem all_nodup : all.Nodup := by decide
theorem all_length : all.length = 39 := by rfl

end Target
end LCC
