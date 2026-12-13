/- LCC — CompCert riscV/Machregs.v and the register lists of Conventions1.v. -/
import LCC.RISCV.Archi

namespace LCC.RISCV

/-- The integer bank is indexed relative to x5. x0, ra, sp, gp, tp and
    the code generator's x31 temporary have no allocatable representation. -/
inductive MReg where
  | int (idx : Fin 26)
  | fp (idx : Fin 32)
  deriving DecidableEq, Repr

namespace MReg

def number : MReg → Nat
  | .int i => i.val + 5
  | .fp i => i.val

def isFloat : MReg → Bool
  | .int _ => false
  | .fp _ => true

def index : MReg → Nat
  | .int i => i.val + 1
  | .fp i => i.val + 28

theorem index_inj {a b : MReg} (h : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [index] at * <;> first | omega | (apply Fin.ext; omega)

def name (r : MReg) := (if r.isFloat then "F" else "X") ++ toString r.number

def asmName (r : MReg) := (if r.isFloat then "f" else "x") ++ toString r.number

def isCalleeSave (r : MReg) : Bool :=
  let n := r.number
  n == 8 || n == 9 || (18 ≤ n && n ≤ 27)

def regType (t : Model) (r : MReg) : Typ :=
  if t.ptr64 || r.isFloat then .Tany64 else .Tany32

def isStackReg (_ : MReg) := false

end MReg

def intRegs := (List.finRange 26).map MReg.int
def floatRegs := (List.finRange 32).map MReg.fp
def all_mregs := intRegs ++ floatRegs

theorem all_mregs_complete (r : MReg) : r ∈ all_mregs := by
  cases r <;> simp [all_mregs, intRegs, floatRegs]

def register_by_name (s : String) : Option MReg :=
  all_mregs.find? (fun r => r.name == s)

theorem register_roundtrip (r : MReg) : register_by_name r.name = some r := by
  cases r with
  | int i => exact (by decide +kernel : ∀ j : Fin 26,
        register_by_name (MReg.int j).name = some (.int j)) i
  | fp i => exact (by decide +kernel : ∀ j : Fin 32,
        register_by_name (MReg.fp j).name = some (.fp j)) i

def int_param_regs : List MReg := [.int 5, .int 6, .int 7, .int 8,
                                   .int 9, .int 10, .int 11, .int 12]
def float_param_regs : List MReg := [.fp 10, .fp 11, .fp 12, .fp 13,
                                     .fp 14, .fp 15, .fp 16, .fp 17]
def float_extra_param_regs : List MReg :=
  [.fp 0, .fp 1, .fp 2, .fp 3, .fp 4, .fp 5, .fp 6, .fp 7]

def int_callee_save_regs := intRegs.filter (·.isCalleeSave)
def float_callee_save_regs := floatRegs.filter (·.isCalleeSave)
def int_caller_save_regs := intRegs.filter (!·.isCalleeSave)
def float_caller_save_regs := floatRegs.filter (!·.isCalleeSave)
def destroyed_at_call := all_mregs.filter (!·.isCalleeSave)

def preferred_int_regs := int_param_regs.take 6
def remaining_int_regs : List MReg :=
  [.int 0, .int 1, .int 2, .int 11, .int 12, .int 23, .int 24, .int 25] ++
  int_callee_save_regs
def preferred_float_regs := float_caller_save_regs
def remaining_float_regs := float_callee_save_regs
def dummy_int_reg := MReg.int 1
def dummy_float_reg := MReg.fp 0
def temp_for_parent_frame := MReg.int 25
def destroyed_at_function_entry := [temp_for_parent_frame]
def destroyed_at_indirect_call := int_param_regs
def destroyed_by_jumptable := [MReg.int 0]
def destroyed_by_setstack (_ : Typ) : List MReg := []

theorem destroyed_at_call_iff (r : MReg) :
    r ∈ destroyed_at_call ↔ r.isCalleeSave = false := by
  simp [destroyed_at_call, all_mregs_complete]

def destroyed_by_builtin : ExternalFunction → List MReg
  | .EF_inline_asm _ _ cl => cl.filterMap register_by_name
  | .EF_memcpy .. => [.int 0, .int 1, .int 2, .fp 0]
  | .EF_builtin name _ =>
    if ["__builtin_clz", "__builtin_clzl", "__builtin_clzll"].contains name then
      [.int 0, .int 3, .int 4]
    else if ["__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll"].contains name then
      [.int 1, .int 3, .int 4]
    else []
  | _ => []

def mregs_for_builtin (t : Model) : ExternalFunction → List (Option MReg) × List (Option MReg)
  | .EF_builtin name _ =>
    let r5 := some (MReg.int 0)
    let r6 := some (MReg.int 1)
    let r7 := some (MReg.int 2)
    match name with
    | "__builtin_bswap64" => if t.ptr64 then ([], []) else ([r6, r5], [r5, r6])
    | "__builtin_clz" | "__builtin_clzl" => ([r5], [r7])
    | "__builtin_ctz" | "__builtin_ctzl" => ([r6], [r7])
    | "__builtin_clzll" => (if t.ptr64 then [r5] else [r6, r5], [r7])
    | "__builtin_ctzll" => (if t.ptr64 then [r6] else [r6, r5], [r7])
    | _ => ([], [])
  | _ => ([], [])

def builtin_constraints : ExternalFunction → List BuiltinArgConstraint
  | .EF_vload .. => [.OK_addressing]
  | .EF_vstore .. => [.OK_addressing, .OK_default]
  | .EF_memcpy .. => [.OK_addrstack, .OK_addrstack]
  | .EF_annot _ _ ts | .EF_debug _ _ ts => ts.map (fun _ => .OK_all)
  | _ => []

end LCC.RISCV
