/- LCC — EABI register and argument classification from powerpc/Conventions1.v. -/
import LCC.PowerPC.Machregs

namespace LCC.PowerPC

open Typ Mreg

def is_callee_save (r : Mreg) : Bool := decide (14 ≤ regno r)
def destroyed_at_call : List Mreg := all_mregs.filter (fun r => !is_callee_save r)

/-- Even with native 64-bit instructions, an external ABI-conforming call
    may discard the high half of every integer register. -/
def callee_save_type (r : Mreg) : Typ := if is_float_reg r then Tany64 else Tany32

theorem callee_save_subtype (c : Config) (r : Mreg) :
    subtype (callee_save_type r) (mreg_type c r) = true := by
  unfold callee_save_type mreg_type
  cases is_float_reg r <;> cases Archi.ppc64 c <;> rfl

def int_caller_save_regs := [R3,R4,R5,R6,R7,R8,R9,R10,R11,R12]
def float_caller_save_regs := [F0,F1,F2,F3,F4,F5,F6,F7,F8,F9,F10,F11,F12,F13]
def int_callee_save_regs := [R31,R30,R29,R28,R27,R26,R25,R24,R23,R22,R21,R20,R19,R18,R17,R16,R15,R14]
def float_callee_save_regs := [F31,F30,F29,F28,F27,F26,F25,F24,F23,F22,F21,F20,F19,F18,F17,F16,F15,F14]
def dummy_int_reg := R3
def dummy_float_reg := F0

structure AllocRegs where
  preferred_int_regs : List Mreg
  remaining_int_regs : List Mreg
  preferred_float_regs : List Mreg
  remaining_float_regs : List Mreg

def allocatable_registers (_ : Unit) : AllocRegs :=
  ⟨int_caller_save_regs, int_callee_save_regs, float_caller_save_regs, float_callee_save_regs⟩

theorem destroyed_at_call_eq :
    destroyed_at_call = int_caller_save_regs ++ float_caller_save_regs := by decide

/-- All three processors use the 32-bit ABI. R3 is the high word of a long. -/
def result_regs : Typ → Rpair Mreg
  | Tint | Tany32 => .One R3
  | Tfloat | Tsingle | Tany64 => .One F1
  | Tlong => .Twolong R3 R4

def loc_result (s : Signature) := result_regs (proj_sig_res s)

theorem loc_result_type (c : Config) (s : Signature) :
    subtype (proj_sig_res s) (typ_rpair (mreg_type c) (loc_result s)) = true := by
  unfold loc_result
  cases proj_sig_res s <;> simp only [result_regs, typ_rpair, mreg_type] <;>
    cases Archi.ppc64 c <;> rfl

theorem loc_result_caller_save (s : Signature) :
    forall_rpair (fun r => is_callee_save r = false) (loc_result s) := by
  unfold loc_result
  cases proj_sig_res s <;> simp only [result_regs, forall_rpair] <;> decide

theorem loc_result_pair (c : Config) (s : Signature) :
    match loc_result s with
    | .One _ => True
    | .Twolong r1 r2 => r1 ≠ r2 ∧ proj_sig_res s = Tlong ∧
        subtype Tint (mreg_type c r1) = true ∧ subtype Tint (mreg_type c r2) = true ∧
        Archi.ptr64 = false := by
  unfold loc_result
  cases proj_sig_res s <;> simp only [result_regs, mreg_type] <;>
    cases Archi.ppc64 c <;> decide

theorem loc_result_exten (s t : Signature) (h : s.sig_res = t.sig_res) :
    loc_result s = loc_result t := by simp only [loc_result, proj_sig_res, h]

/-- Abstract argument slots. Offsets count 32-bit words. -/
inductive Slot where
  | Local | Incoming | Outgoing
  deriving DecidableEq, Repr

inductive Loc where
  | R (r : Mreg)
  | S (slot : Slot) (ofs : Int) (ty : Typ)
  deriving DecidableEq, Repr

def slot_typesize : Typ → Int
  | Tint | Tany32 | Tsingle => 1
  | Tfloat | Tany64 | Tlong => 2

def typealign := slot_typesize

theorem slot_bytes (ty : Typ) : 4 * slot_typesize ty = typesize ty := by cases ty <;> decide

def int_param_regs := [R3,R4,R5,R6,R7,R8,R9,R10]
def float_param_regs := [F1,F2,F3,F4,F5,F6,F7,F8]

structure Cursor where
  ir : Nat
  fr : Nat
  ofs : Int
  deriving DecidableEq, Repr

def stack_arg (ty : Typ) (s : Cursor) : Rpair Loc × Cursor :=
  let start := align s.ofs (typealign ty)
  (.One (.S .Outgoing start ty), {s with ofs := start + slot_typesize ty})

def float_arg (ty : Typ) (s : Cursor) : Rpair Loc × Cursor :=
  match float_param_regs[s.fr]? with
  | some r => (.One (.R r), {s with fr := s.fr + 1})
  | none => stack_arg ty s

def loc_argument (c : Config) (ty : Typ) (s : Cursor) : Rpair Loc × Cursor :=
  match ty with
  | Tint | Tany32 =>
    match int_param_regs[s.ir]? with
    | some r => (.One (.R r), {s with ir := s.ir + 1})
    | none => stack_arg ty s
  | Tfloat | Tany64 => float_arg ty s
  | Tsingle => float_arg (if Archi.single_passed_as_single c then Tsingle else Tany64) s
  | Tlong =>
    let ir := (s.ir + 1) / 2 * 2
    match int_param_regs[ir]?, int_param_regs[ir + 1]? with
    | some hi, some lo => (.Twolong (.R hi) (.R lo), {s with ir := ir + 2})
    | _, _ =>
      let start := align s.ofs 2
      (.Twolong (.S .Outgoing start Tint) (.S .Outgoing (start + 1) Tint),
        {s with ir, ofs := start + 2})

def loc_arguments_rec (c : Config) : List Typ → Cursor → List (Rpair Loc)
  | [], _ => []
  | ty :: tys, s =>
    let step := loc_argument c ty s
    step.1 :: loc_arguments_rec c tys step.2

def loc_arguments (c : Config) (s : Signature) : List (Rpair Loc) :=
  loc_arguments_rec c (proj_sig_args s) ⟨0,0,0⟩

def loc_argument_acceptable : Loc → Prop
  | .R r => is_callee_save r = false
  | .S .Outgoing ofs ty => 0 ≤ ofs ∧ typealign ty ∣ ofs
  | _ => False

private def StepOK (s : Cursor) (step : Rpair Loc × Cursor) : Prop :=
  forall_rpair loc_argument_acceptable step.1 ∧ s.ofs ≤ step.2.ofs

private theorem stack_arg_ok (ty : Typ) (s : Cursor) (h : 0 ≤ s.ofs) :
    StepOK s (stack_arg ty s) := by
  have pos : 0 < typealign ty := by cases ty <;> decide
  have ge := align_le s.ofs (typealign ty) pos
  exact ⟨⟨by omega, align_divides _ _ pos⟩, Int.le_trans ge (Int.le_add_of_nonneg_right (Int.le_of_lt pos))⟩

private theorem int_param_ok {r : Mreg} {i : Nat} (h : int_param_regs[i]? = some r) :
    is_callee_save r = false := by
  have hr := List.mem_of_getElem? h
  simp only [int_param_regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h <;> subst r <;> rfl

private theorem float_arg_ok (ty : Typ) (s : Cursor) (h : 0 ≤ s.ofs) :
    StepOK s (float_arg ty s) := by
  unfold float_arg
  split
  next r hr =>
    refine ⟨?_, Int.le_refl s.ofs⟩
    have mem := List.mem_of_getElem? hr
    simp only [float_param_regs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e|e|e|e|e|e|e|e <;> subst r <;> rfl
  next => exact stack_arg_ok ty s h

private theorem loc_argument_ok (c : Config) (ty : Typ) (s : Cursor) (h : 0 ≤ s.ofs) :
    StepOK s (loc_argument c ty s) := by
  cases ty <;> simp only [loc_argument]
  all_goals try exact float_arg_ok _ _ h
  case Tlong =>
    split
    next hi lo hh hl => exact ⟨⟨int_param_ok hh, int_param_ok hl⟩, Int.le_refl _⟩
    next =>
      have := align_le s.ofs 2 (by decide)
      simp only [StepOK, forall_rpair, loc_argument_acceptable, typealign, slot_typesize]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  all_goals
    split
    next r hr => exact ⟨int_param_ok hr, Int.le_refl _⟩
    next => exact stack_arg_ok _ _ h

theorem loc_arguments_rec_acceptable (c : Config) (tys : List Typ) (s : Cursor)
    (hs : 0 ≤ s.ofs) (p : Rpair Loc) (h : p ∈ loc_arguments_rec c tys s) :
    forall_rpair loc_argument_acceptable p := by
  induction tys generalizing s with
  | nil => simp [loc_arguments_rec] at h
  | cons ty tys ih =>
    simp only [loc_arguments_rec, List.mem_cons] at h
    have ok := loc_argument_ok c ty s hs
    rcases h with eq|mem
    · exact eq.symm ▸ ok.1
    · exact ih _ (Int.le_trans hs ok.2) mem

theorem loc_arguments_acceptable (c : Config) (s : Signature) (p : Rpair Loc)
    (h : p ∈ loc_arguments c s) : forall_rpair loc_argument_acceptable p :=
  loc_arguments_rec_acceptable c _ ⟨0,0,0⟩ (by decide) p h

theorem loc_arguments_main (c : Config) : loc_arguments c signature_main = [] := rfl

theorem loc_arguments_length (c : Config) (s : Signature) :
    (loc_arguments c s).length = s.sig_args.length := by
  have aux (l : List Typ) (a : Cursor) : (loc_arguments_rec c l a).length = l.length := by
    induction l generalizing a with
    | nil => rfl
    | cons _ _ ih => simp only [loc_arguments_rec, List.length_cons, ih]
  simp only [loc_arguments, aux, proj_sig_args, List.length_map]

def return_value_needs_normalization (_ : Xtype) : Bool := false
def parameter_needs_normalization (_ : Xtype) : Bool := false

end LCC.PowerPC
