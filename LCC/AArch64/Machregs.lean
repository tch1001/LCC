/- CompCert aarch64/Machregs.v. X16, X18 and X30 are reserved. -/
import LCC.AArch64.Op
import LCC.Lib.Decidableplus

namespace LCC.AArch64

inductive Mreg where
  | R0 | R1 | R2 | R3 | R4 | R5 | R6 | R7
  | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15
  | R17 | R19 | R20 | R21 | R22 | R23 | R24 | R25
  | R26 | R27 | R28 | R29 | F0 | F1 | F2 | F3
  | F4 | F5 | F6 | F7 | F8 | F9 | F10 | F11
  | F12 | F13 | F14 | F15 | F16 | F17 | F18 | F19
  | F20 | F21 | F22 | F23 | F24 | F25 | F26 | F27
  | F28 | F29 | F30 | F31
  deriving DecidableEq, Repr, Inhabited

def all_mregs : List Mreg :=
  [.R0, .R1, .R2, .R3, .R4, .R5, .R6, .R7,
   .R8, .R9, .R10, .R11, .R12, .R13, .R14, .R15,
   .R17, .R19, .R20, .R21, .R22, .R23, .R24, .R25,
   .R26, .R27, .R28, .R29, .F0, .F1, .F2, .F3,
   .F4, .F5, .F6, .F7, .F8, .F9, .F10, .F11,
   .F12, .F13, .F14, .F15, .F16, .F17, .F18, .F19,
   .F20, .F21, .F22, .F23, .F24, .F25, .F26, .F27,
   .F28, .F29, .F30, .F31]

theorem all_mregs_complete (r : Mreg) : r ∈ all_mregs := by
  cases r <;> decide

instance : Finite Mreg := ⟨all_mregs, all_mregs_complete⟩

theorem all_mregs_nodup : all_mregs.Nodup := by decide

def mreg_type (_ : Mreg) : Typ := .Tany64
def is_stack_reg (_ : Mreg) := false

namespace IndexedMreg

def number : Mreg → Nat
  | .R0 => 1 | .R1 => 2 | .R2 => 3 | .R3 => 4
  | .R4 => 5 | .R5 => 6 | .R6 => 7 | .R7 => 8
  | .R8 => 9 | .R9 => 10 | .R10 => 11 | .R11 => 12
  | .R12 => 13 | .R13 => 14 | .R14 => 15 | .R15 => 16
  | .R17 => 17 | .R19 => 19 | .R20 => 20 | .R21 => 21
  | .R22 => 22 | .R23 => 23 | .R24 => 24 | .R25 => 25
  | .R26 => 26 | .R27 => 27 | .R28 => 28 | .R29 => 29
  | .F0 => 32 | .F1 => 33 | .F2 => 34 | .F3 => 35
  | .F4 => 36 | .F5 => 37 | .F6 => 38 | .F7 => 39
  | .F8 => 40 | .F9 => 41 | .F10 => 42 | .F11 => 43
  | .F12 => 44 | .F13 => 45 | .F14 => 46 | .F15 => 47
  | .F16 => 48 | .F17 => 49 | .F18 => 50 | .F19 => 51
  | .F20 => 52 | .F21 => 53 | .F22 => 54 | .F23 => 55
  | .F24 => 56 | .F25 => 57 | .F26 => 58 | .F27 => 59
  | .F28 => 60 | .F29 => 61 | .F30 => 62 | .F31 => 63

def index (r : Mreg) : Pos := Pos.ofNat (number r)

private def decode : Nat → Mreg
  | 1 => .R0 | 2 => .R1 | 3 => .R2 | 4 => .R3
  | 5 => .R4 | 6 => .R5 | 7 => .R6 | 8 => .R7
  | 9 => .R8 | 10 => .R9 | 11 => .R10 | 12 => .R11
  | 13 => .R12 | 14 => .R13 | 15 => .R14 | 16 => .R15
  | 17 => .R17 | 19 => .R19 | 20 => .R20 | 21 => .R21
  | 22 => .R22 | 23 => .R23 | 24 => .R24 | 25 => .R25
  | 26 => .R26 | 27 => .R27 | 28 => .R28 | 29 => .R29
  | 32 => .F0 | 33 => .F1 | 34 => .F2 | 35 => .F3
  | 36 => .F4 | 37 => .F5 | 38 => .F6 | 39 => .F7
  | 40 => .F8 | 41 => .F9 | 42 => .F10 | 43 => .F11
  | 44 => .F12 | 45 => .F13 | 46 => .F14 | 47 => .F15
  | 48 => .F16 | 49 => .F17 | 50 => .F18 | 51 => .F19
  | 52 => .F20 | 53 => .F21 | 54 => .F22 | 55 => .F23
  | 56 => .F24 | 57 => .F25 | 58 => .F26 | 59 => .F27
  | 60 => .F28 | 61 => .F29 | 62 => .F30 | 63 => .F31
  | _ => .R0

private theorem decode_index (r : Mreg) : decode (index r).toNat = r := by
  cases r <;> rfl

theorem index_injective : Function.Injective index := by
  intro a b h
  rw [← decode_index a, h, decode_index]

def type : IndexedType where
  Key := Mreg
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedMreg

def is_float_reg (r : Mreg) : Bool := decide (32 ≤ IndexedMreg.number r)

/-- Machine register number as it appears in the assembler. -/
def Mreg.encoding (r : Mreg) : Nat :=
  let i := IndexedMreg.number r
  if i ≤ 16 then i - 1 else if i < 32 then i else i - 32

private def names (p : String) (regs : List Mreg) : List (String × Mreg) :=
  regs.map fun r => (p ++ toString r.encoding, r)

private def ints := all_mregs.filter (!is_float_reg ·)
private def floats := all_mregs.filter is_float_reg

def register_names := names "X" ints ++ names "D" floats
def register_aliases :=
  names "W" ints ++ ["V", "Q", "S", "H", "B"].flatMap fun p => names p floats

def register_by_name (s : String) : Option Mreg :=
  ((register_names ++ register_aliases).find? (fun entry => entry.1 == s)).map Prod.snd

def destroyed_by_op : Operation → List Mreg
  | .Oshrximm _ | .Oshrlximm _ => [.R17]
  | _ => []

def destroyed_by_load (_ : MemoryChunk) (_ : Addressing) : List Mreg := []
def destroyed_by_store (_ : MemoryChunk) (_ : Addressing) : List Mreg := []
def destroyed_by_cond (_ : Condition) : List Mreg := []
def destroyed_by_jumptable : List Mreg := [.R17]
def destroyed_by_clobber (cl : List String) := cl.filterMap register_by_name

def destroyed_by_builtin : ExternalFunction → List Mreg
  | .EF_memcpy _ _ => [.R14, .R15, .R17]
  | .EF_inline_asm _ _ clob => destroyed_by_clobber clob
  | _ => []

def destroyed_by_setstack (_ : Typ) : List Mreg := []
def destroyed_at_function_entry : List Mreg := [.R15]
def destroyed_at_indirect_call : List Mreg := []
def temp_for_parent_frame : Mreg := .R15
def mregs_for_operation (_ : Operation) : List (Option Mreg) × Option Mreg := ([], none)
def mregs_for_builtin (_ : ExternalFunction) : List (Option Mreg) × List (Option Mreg) := ([], [])

def two_address_op : Operation → Bool
  | .Olowlong => true
  | _ => false

def builtin_constraints : ExternalFunction → List BuiltinArgConstraint
  | .EF_vload _ => [.OK_addressing]
  | .EF_vstore _ => [.OK_addressing, .OK_default]
  | .EF_memcpy _ _ => [.OK_addrstack, .OK_addrstack]
  | .EF_annot _ _ args | .EF_debug _ _ args => args.map fun _ => .OK_all
  | _ => []

end LCC.AArch64
