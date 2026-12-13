/-
  CompCert aarch64/Conventions1.v and the relevant parts of backend/Locations.v.
  Offsets count 32-bit words. Each register bank is represented by its still
  available suffix, avoiding conversion of a signed index for each argument.
-/
import LCC.AArch64.Machregs

namespace LCC.AArch64
open Archi

def is_callee_save : Mreg → Bool
  | .R19 | .R20 | .R21 | .R22 | .R23 | .R24 | .R25 | .R26 | .R27 | .R28 | .R29
  | .F8 | .F9 | .F10 | .F11 | .F12 | .F13 | .F14 | .F15 => true
  | _ => false

def destroyed_at_call := all_mregs.filter (!is_callee_save ·)
def int_caller_save_regs := destroyed_at_call.filter (!is_float_reg ·)
def float_caller_save_regs := destroyed_at_call.filter is_float_reg
def int_callee_save_regs := all_mregs.filter fun r => is_callee_save r && !is_float_reg r
def float_callee_save_regs := all_mregs.filter fun r => is_callee_save r && is_float_reg r
def dummy_int_reg := Mreg.R0
def dummy_float_reg := Mreg.F0
def callee_save_type := mreg_type

structure AllocRegs where
  preferred_int_regs : List Mreg
  remaining_int_regs : List Mreg
  preferred_float_regs : List Mreg
  remaining_float_regs : List Mreg

def allocatable_registers (_ : Unit) : AllocRegs :=
  ⟨int_caller_save_regs, int_callee_save_regs, float_caller_save_regs, float_callee_save_regs⟩

theorem destroyed_at_call_iff (r : Mreg) :
    r ∈ destroyed_at_call ↔ is_callee_save r = false := by
  simp [destroyed_at_call, all_mregs_complete]

def loc_result (s : Signature) : Rpair Mreg :=
  match proj_sig_res s with
  | .Tfloat | .Tsingle => .One .F0
  | _ => .One .R0

theorem loc_result_type (s : Signature) :
    subtype (proj_sig_res s) (typ_rpair mreg_type (loc_result s)) = true := by
  unfold loc_result
  cases proj_sig_res s <;> rfl

theorem loc_result_caller_save (s : Signature) :
    forall_rpair (fun r => is_callee_save r = false) (loc_result s) := by
  unfold loc_result
  cases proj_sig_res s <;> rfl

theorem loc_result_one (s : Signature) : ∃ r, loc_result s = .One r := by
  unfold loc_result
  split <;> exact ⟨_, rfl⟩

theorem loc_result_exten (s t : Signature) (h : s.sig_res = t.sig_res) :
    loc_result s = loc_result t := by simp [loc_result, proj_sig_res, h]

inductive Slot where
  | Local | Incoming | Outgoing
  deriving DecidableEq, Repr

inductive Loc where
  | R (r : Mreg)
  | S (sl : Slot) (pos : Int) (ty : Typ)
  deriving DecidableEq, Repr

def slot_typesize (ty : Typ) : Int := typesize ty / 4
def typealign := slot_typesize

def Loc.type : Loc → Typ
  | .R r => mreg_type r
  | .S _ _ ty => ty

def Loc.diff : Loc → Loc → Prop
  | .R r, .R r' => r ≠ r'
  | .S s o t, .S s' o' t' =>
      s ≠ s' ∨ o + slot_typesize t ≤ o' ∨ o' + slot_typesize t' ≤ o
  | _, _ => True

def loc_argument_acceptable : Loc → Prop
  | .R r => is_callee_save r = false
  | .S .Outgoing ofs ty => 0 ≤ ofs ∧ typealign ty ∣ ofs
  | _ => False

def int_param_regs : List Mreg := [.R0, .R1, .R2, .R3, .R4, .R5, .R6, .R7]
def float_param_regs : List Mreg := [.F0, .F1, .F2, .F3, .F4, .F5, .F6, .F7]

def fixed_arguments (abi : AbiKind) (s : Signature) : Int :=
  match abi, s.sig_cc.cc_vararg with
  | .Apple, some n => n
  | _, _ => s.sig_args.length

def float_arg : Typ → Bool
  | .Tfloat | .Tsingle => true
  | _ => false

/-- State of argument allocation, with offset in words. -/
structure Cursor where
  ir : List Mreg
  fr : List Mreg
  ofs : Int
  deriving Repr

def start : Cursor := ⟨int_param_regs, float_param_regs, 0⟩

def stack_arg (a : AbiKind) (ty : Typ) (s : Cursor) : Loc × Cursor :=
  let width := match a with
    | .AAPCS64 => 2
    | .Apple => slot_typesize ty
  let pos := align s.ofs width
  (.S .Outgoing pos ty, {s with ofs := pos + width})

def next_arg (a : AbiKind) (ty : Typ) (fixed : Int) (s : Cursor) : Loc × Cursor :=
  if fixed ≤ 0 then stack_arg .AAPCS64 .Tany64 s
  else if float_arg ty then
    match s.fr with
    | r :: fr => (.R r, {s with fr})
    | [] => stack_arg a ty s
  else
    match s.ir with
    | r :: ir => (.R r, {s with ir})
    | [] => stack_arg a ty s

def loc_arguments_rec (a : AbiKind) : List Typ → Int → Cursor → List Loc
  | [], _, _ => []
  | ty :: tys, fixed, s =>
      let (l, next) := next_arg a ty fixed s
      l :: loc_arguments_rec a tys (fixed - 1) next

def arg_locations (a : AbiKind) (s : Signature) :=
  loc_arguments_rec a (proj_sig_args s) (fixed_arguments a s) start

def loc_arguments (a : AbiKind) (s : Signature) : List (Rpair Loc) :=
  (arg_locations a s).map Rpair.One

theorem loc_arguments_main (a : AbiKind) : loc_arguments a signature_main = [] := rfl

def return_value_needs_normalization (a : AbiKind) (ty : Xtype) : Bool :=
  match a, ty with
  | .AAPCS64, .Xbool | .AAPCS64, .Xint8signed | .AAPCS64, .Xint8unsigned
  | .AAPCS64, .Xint16signed | .AAPCS64, .Xint16unsigned => true
  | _, _ => false

def parameter_needs_normalization := return_value_needs_normalization

end LCC.AArch64
