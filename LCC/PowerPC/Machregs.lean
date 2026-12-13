/- LCC — PowerPC machine-register tables, ported from powerpc/Machregs.v. -/
import LCC.PowerPC.Op
import LCC.Lib.Decidableplus

namespace LCC.PowerPC

/-- Allocator order, omitting scratch R0, stack pointer R1 and SDA R2/R13. -/
inductive Mreg where
  | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10 | R11 | R12
  | R14 | R15 | R16 | R17 | R18 | R19 | R20 | R21 | R22
  | R23 | R24 | R25 | R26 | R27 | R28 | R29 | R30 | R31
  | F0 | F1 | F2 | F3 | F4 | F5 | F6 | F7
  | F8 | F9 | F10 | F11 | F12 | F13 | F14 | F15
  | F16 | F17 | F18 | F19 | F20 | F21 | F22 | F23
  | F24 | F25 | F26 | F27 | F28 | F29 | F30 | F31
  deriving DecidableEq, Repr, Inhabited

open Mreg

def all_mregs : List Mreg :=
  [R3,R4,R5,R6,R7,R8,R9,R10,R11,R12,
   R14,R15,R16,R17,R18,R19,R20,R21,R22,
   R23,R24,R25,R26,R27,R28,R29,R30,R31,
   F0,F1,F2,F3,F4,F5,F6,F7,F8,F9,F10,F11,F12,F13,F14,F15,
   F16,F17,F18,F19,F20,F21,F22,F23,F24,F25,F26,F27,F28,F29,F30,F31]

theorem all_mregs_complete (r : Mreg) : r ∈ all_mregs := by cases r <;> decide

instance : Finite Mreg where
  elements := all_mregs
  elements_spec := all_mregs_complete

theorem get_mreg (r : Mreg) : all_mregs[r.ctorIdx]? = some r := by cases r <;> rfl

namespace IndexedMreg

def index (r : Mreg) : Pos := Pos.ofNat (r.ctorIdx + 1)

theorem index_injective : Function.Injective index := by
  intro r s h
  have e := congrArg Pos.toNat h
  simp only [index, Pos.toNat_ofNat, Nat.add_right_cancel_iff] at e
  have g := get_mreg r
  rw [e, get_mreg] at g
  exact (Option.some.inj g).symm

def type : IndexedType where
  Key := Mreg
  index := index
  index_injective := index_injective
  keyDecidableEq := inferInstance

end IndexedMreg

def is_stack_reg (_ : Mreg) : Bool := false
def is_float_reg (r : Mreg) : Bool := decide (28 ≤ r.ctorIdx)

/-- Hardware register number within the GPR or FPR file. -/
def regno (r : Mreg) : Nat :=
  if is_float_reg r then r.ctorIdx - 28 else if r.ctorIdx < 10 then r.ctorIdx + 3
  else r.ctorIdx + 4

theorem regno_lt (r : Mreg) : regno r < 32 := by cases r <;> decide

theorem gpr_allocatable (r : Mreg) (h : is_float_reg r = false) :
    3 ≤ regno r ∧ regno r ≠ 13 := by
  cases r <;> first | decide | contradiction

def mreg_type (c : Config) (r : Mreg) : Typ :=
  if is_float_reg r || Archi.ppc64 c then .Tany64 else .Tany32

def register_name (r : Mreg) : String :=
  (if is_float_reg r then "F" else "R") ++ toString (regno r)

def register_names : List (String × Mreg) := all_mregs.map fun r => (register_name r, r)
def register_by_name (s : String) : Option Mreg := all_mregs.find? (fun r => register_name r == s)
def is_scratch_register (s : String) : Bool := s == "R0" || s == "r0"

def destroyed_by_cond (_ : Condition) : List Mreg := []

def destroyed_by_op : Operation → List Mreg
  | .Ofloatconst _ | .Osingleconst _ | .Olongconst _
  | .Oaddlimm _ | .Oandlimm _ | .Oorlimm _ | .Oxorlimm _ | .Orolml _ _ => [R12]
  | .Ointoffloat | .Olongoffloat => [F13]
  | .Ocmp c => destroyed_by_cond c
  | _ => []

def destroyed_by_load (_ : MemoryChunk) (_ : Addressing) : List Mreg := [R12]
def destroyed_by_store (_ : MemoryChunk) (_ : Addressing) : List Mreg := [R11, R12]
def destroyed_by_jumptable : List Mreg := [R12]
def destroyed_by_clobber (cl : List String) : List Mreg := cl.filterMap register_by_name

def destroyed_by_builtin : ExternalFunction → List Mreg
  | .EF_builtin name _ =>
      if name == "__builtin_set_spr64" || name == "__builtin_atomic_exchange" then [R10]
      else if name == "__builtin_atomic_compare_exchange" then [R10, R11]
      else [F13]
  | .EF_vload _ => [R11]
  | .EF_vstore .Mint64 => [R10,R11,R12]
  | .EF_vstore _ => [R11,R12]
  | .EF_memcpy _ _ => [R11,R12,F13]
  | .EF_inline_asm _ _ clob => destroyed_by_clobber clob
  | _ => []

def destroyed_by_setstack (_ : Typ) : List Mreg := []
def destroyed_at_function_entry : List Mreg := []
def destroyed_at_indirect_call : List Mreg := []
def temp_for_parent_frame : Mreg := R11

def mregs_for_operation (_ : Operation) : List (Option Mreg) × Option Mreg := ([], none)
def mregs_for_builtin : ExternalFunction → List (Option Mreg) × List (Option Mreg)
  | .EF_builtin "__builtin_atomic_exchange" _ => ([some R3,some R4,some R5],[])
  | .EF_builtin "__builtin_sync_fetch_and_add" _ => ([some R4,some R5],[some R3])
  | .EF_builtin "__builtin_atomic_compare_exchange" _ => ([some R4,some R5,some R6],[some R3])
  | _ => ([], [])

def two_address_op : Operation → Bool
  | .Oroli _ _ | .Olowlong | .Ofloatofsingle => true
  | _ => false

def builtin_constraints : ExternalFunction → List BuiltinArgConstraint
  | .EF_builtin name _ =>
    match name with
    | "__builtin_get_spr" | "__builtin_get_spr64" | "__builtin_mbar" => [.OK_const]
    | "__builtin_set_spr" | "__builtin_set_spr64" => [.OK_const, .OK_default]
    | "__builtin_prefetch" => [.OK_default, .OK_const, .OK_const]
    | "__builtin_dcbtls" | "__builtin_icbtls" => [.OK_default, .OK_const]
    | "__builtin_mr" => [.OK_const, .OK_const]
    | _ => []
  | .EF_vload _ => [.OK_addressing]
  | .EF_vstore _ => [.OK_addressing, .OK_default]
  | .EF_memcpy _ _ => [.OK_addrstack, .OK_addrstack]
  | .EF_annot _ _ ts | .EF_debug _ _ ts => ts.map (fun _ => .OK_all)
  | _ => []

end LCC.PowerPC
