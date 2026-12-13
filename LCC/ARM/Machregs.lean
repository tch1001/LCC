/- CompCert arm/Machregs.v and arm/Machregsaux.ml. -/
import LCC.ARM.Archi
import LCC.ARM.Op
import LCC.Lib.Decidableplus

namespace LCC.ARM

/-- R13 (stack pointer), R14 (link register and scratch), R15 (PC)
    and the condition flags are inaccessible to the allocator. -/
inductive Mreg where
  | R0 | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 | R11 | R12
  | F0 | F1 | F2 | F3 | F4 | F5 | F6 | F7 | F8 | F9 | F10 | F11 | F12 | F13 | F14 | F15
  deriving DecidableEq, Repr, Inhabited

def all_mregs : List Mreg :=
  [.R0, .R1, .R2, .R3, .R4, .R5, .R6, .R7, .R8, .R9, .R10, .R11, .R12,
   .F0, .F1, .F2, .F3, .F4, .F5, .F6, .F7, .F8, .F9, .F10, .F11, .F12, .F13, .F14, .F15]

theorem all_mregs_complete (r : Mreg) : r ∈ all_mregs := by cases r <;> decide

instance : Finite Mreg where
  elements := all_mregs
  elements_spec := all_mregs_complete

def is_float_reg : Mreg → Bool
  | .R0 | .R1 | .R2 | .R3 | .R4 | .R5 | .R6 | .R7 | .R8 | .R9 | .R10 | .R11 | .R12 => false
  | _ => true

def mreg_type (r : Mreg) : Typ := if is_float_reg r then .Tany64 else .Tany32

namespace IndexedMreg
def index : Mreg → Pos
  | .R0 => Pos.ofNat 1
  | .R1 => Pos.ofNat 2
  | .R2 => Pos.ofNat 3
  | .R3 => Pos.ofNat 4
  | .R4 => Pos.ofNat 5
  | .R5 => Pos.ofNat 6
  | .R6 => Pos.ofNat 7
  | .R7 => Pos.ofNat 8
  | .R8 => Pos.ofNat 9
  | .R9 => Pos.ofNat 10
  | .R10 => Pos.ofNat 11
  | .R11 => Pos.ofNat 12
  | .R12 => Pos.ofNat 13
  | .F0 => Pos.ofNat 14
  | .F1 => Pos.ofNat 15
  | .F2 => Pos.ofNat 16
  | .F3 => Pos.ofNat 17
  | .F4 => Pos.ofNat 18
  | .F5 => Pos.ofNat 19
  | .F6 => Pos.ofNat 20
  | .F7 => Pos.ofNat 21
  | .F8 => Pos.ofNat 22
  | .F9 => Pos.ofNat 23
  | .F10 => Pos.ofNat 24
  | .F11 => Pos.ofNat 25
  | .F12 => Pos.ofNat 26
  | .F13 => Pos.ofNat 27
  | .F14 => Pos.ofNat 28
  | .F15 => Pos.ofNat 29

theorem index_injective : Function.Injective index := by
  intro x y
  cases x <;> cases y <;> decide

def type : IndexedType where
  Key := Mreg
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedMreg

def is_stack_reg (_ : Mreg) := false
def is_scratch_register (s : String) := s == "R14" || s == "r14"

def register_name : Mreg → String
  | .R0 => "R0"
  | .R1 => "R1"
  | .R2 => "R2"
  | .R3 => "R3"
  | .R4 => "R4"
  | .R5 => "R5"
  | .R6 => "R6"
  | .R7 => "R7"
  | .R8 => "R8"
  | .R9 => "R9"
  | .R10 => "R10"
  | .R11 => "R11"
  | .R12 => "R12"
  | .F0 => "F0"
  | .F1 => "F1"
  | .F2 => "F2"
  | .F3 => "F3"
  | .F4 => "F4"
  | .F5 => "F5"
  | .F6 => "F6"
  | .F7 => "F7"
  | .F8 => "F8"
  | .F9 => "F9"
  | .F10 => "F10"
  | .F11 => "F11"
  | .F12 => "F12"
  | .F13 => "F13"
  | .F14 => "F14"
  | .F15 => "F15"

def register_names := all_mregs.map (fun r => (register_name r, r))

def register_by_name (s : String) : Option Mreg :=
  (register_names.find? (fun p => p.1 == s)).map Prod.snd

theorem register_roundtrip (r : Mreg) : register_by_name (register_name r) = some r := by
  cases r <;> decide

def destroyed_by_load (_ : MemoryChunk) (_ : Addressing) : List Mreg := []
def destroyed_by_store (_ : MemoryChunk) (_ : Addressing) : List Mreg := []
def destroyed_by_cond (_ : Condition) : List Mreg := []
def destroyed_by_jumptable : List Mreg := []
def destroyed_by_clobber (names : List String) := names.filterMap register_by_name

def destroyed_by_builtin : ExternalFunction → List Mreg
  | .EF_memcpy .. => [.R2, .R3, .R12, .F7]
  | .EF_inline_asm _ _ clobbers => destroyed_by_clobber clobbers
  | _ => []

def destroyed_by_setstack (_ : Typ) : List Mreg := []
def destroyed_at_function_entry : List Mreg := [.R12]
def destroyed_at_indirect_call : List Mreg := [.R0, .R1, .R2, .R3]
def temp_for_parent_frame : Mreg := .R12

def mregs_for_builtin (_ : ExternalFunction) : List (Option Mreg) × List (Option Mreg) := ([], [])
def two_address_op (_ : Operation) := false

def builtin_constraints : ExternalFunction → List BuiltinArgConstraint
  | .EF_vload _ => [.OK_addressing]
  | .EF_vstore _ => [.OK_addressing, .OK_default]
  | .EF_memcpy .. => [.OK_addrstack, .OK_addrstack]
  | .EF_annot _ _ tys | .EF_debug _ _ tys => tys.map (fun _ => .OK_all)
  | _ => []

def destroyed_by_op (cfg : Config) : Operation → List Mreg
  | .Odiv | .Odivu =>
    if cfg.hardware_idiv then []
    else [.R0, .R1, .R2, .R3, .R12, .F0, .F1, .F2, .F3, .F4, .F5, .F6, .F7]
  | .Ointoffloat | .Ointuoffloat | .Ointofsingle | .Ointuofsingle => [.F6]
  | _ => []

def mregs_for_operation (cfg : Config) : Operation → List (Option Mreg) × Option Mreg
  | .Odiv | .Odivu =>
    if cfg.hardware_idiv then ([], none) else ([some .R0, some .R1], some .R0)
  | _ => ([], none)

end LCC.ARM
