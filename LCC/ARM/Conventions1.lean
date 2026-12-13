/- ARM EABI and EABI-HF, following arm/Conventions1.v.
   These are the pre-expansion locations. The ABI shuffles for single
   arguments and for floats in core registers occur later in Asmexpand. -/
import LCC.ARM.Machregs

namespace LCC.ARM

open Typ

inductive Slot where
  | Local | Incoming | Outgoing
  deriving DecidableEq, Repr

/-- Abstract stack locations are addressed in words, not bytes. -/
def slot_typesize : Typ → Int
  | .Tfloat | .Tlong | .Tany64 => 2
  | _ => 1

def typealign := slot_typesize

theorem slot_typesize_pos (ty : Typ) : 0 < slot_typesize ty := by cases ty <;> decide

inductive Loc where
  | R (r : Mreg)
  | S (sl : Slot) (ofs : Int) (ty : Typ)
  deriving DecidableEq, Repr

def Loc.type : Loc → Typ
  | .R r => mreg_type r
  | .S _ _ ty => ty

def is_callee_save : Mreg → Bool
  | .R0 | .R1 | .R2 | .R3 | .R12 | .F0 | .F1 | .F2 | .F3 | .F4 | .F5 | .F6 | .F7 => false
  | _ => true

def int_param_regs : List Mreg := [.R0, .R1, .R2, .R3]
def int_caller_save_regs : List Mreg := int_param_regs ++ [.R12]
def float_caller_save_regs : List Mreg := [.F0, .F1, .F2, .F3, .F4, .F5, .F6, .F7]
def float_param_regs := float_caller_save_regs
def int_callee_save_regs : List Mreg := [.R4, .R5, .R6, .R7, .R8, .R9, .R10, .R11]
def float_callee_save_regs : List Mreg := [.F8, .F9, .F10, .F11, .F12, .F13, .F14, .F15]
def destroyed_at_call := all_mregs.filter (fun r => !is_callee_save r)
def dummy_int_reg := Mreg.R0
def dummy_float_reg := Mreg.F0
def callee_save_type := mreg_type

structure AllocRegs where
  preferred_int_regs : List Mreg
  remaining_int_regs : List Mreg
  preferred_float_regs : List Mreg
  remaining_float_regs : List Mreg

def allocatable_registers (cfg : Config) : AllocRegs :=
  if cfg.thumb then
    ⟨int_param_regs, [.R4, .R5, .R6, .R7, .R12, .R8, .R9, .R10, .R11],
      float_caller_save_regs, float_callee_save_regs⟩
  else
    ⟨int_caller_save_regs, int_callee_save_regs, float_caller_save_regs, float_callee_save_regs⟩

def longPair {A : Type} (big : Bool) (first second : A) : Rpair A :=
  if big then .Twolong first second else .Twolong second first

def loc_result (cfg : Config) (sg : Signature) : Rpair Mreg :=
  match proj_sig_res sg with
  | .Tint | .Tany32 => .One .R0
  | .Tfloat | .Tsingle | .Tany64 => .One .F0
  | .Tlong => longPair cfg.big_endian .R0 .R1

theorem loc_result_type (cfg : Config) (sg : Signature) :
    subtype (proj_sig_res sg) (typ_rpair mreg_type (loc_result cfg sg)) = true := by
  unfold loc_result
  cases proj_sig_res sg <;> cases cfg.big_endian <;> rfl

theorem loc_result_caller_save (cfg : Config) (sg : Signature) :
    forall_rpair (fun r => is_callee_save r = false) (loc_result cfg sg) := by
  unfold loc_result
  cases proj_sig_res sg <;> cases cfg.big_endian <;> first | rfl | exact ⟨rfl,rfl⟩

theorem loc_result_pair (cfg : Config) (sg : Signature) :
    match loc_result cfg sg with
    | .One _ => True
    | .Twolong r1 r2 =>
        r1 ≠ r2 ∧ proj_sig_res sg = .Tlong ∧ subtype .Tint (mreg_type r1) = true ∧
        subtype .Tint (mreg_type r2) = true ∧ cfg.target.ptr64 = false := by
  unfold loc_result
  cases proj_sig_res sg <;> cases cfg.big_endian <;> simp [longPair, mreg_type, is_float_reg, subtype]

theorem loc_result_exten (cfg : Config) (s t : Signature) (h : s.sig_res = t.sig_res) :
    loc_result cfg s = loc_result cfg t := by simp [loc_result, proj_sig_res, h]

def ireg_param (i : Int) := int_param_regs[i.toNat]?.getD .R0
def freg_param (i : Int) := float_param_regs[i.toNat]?.getD .F0

/-- Separate integer and FP banks under EABI-HF. For the base ABI, only
    ofs is used. Negative word positions are the four argument registers. -/
structure Cursor where
  ir : Int
  fr : Int
  ofs : Int
  deriving DecidableEq, Repr

def stackPair (big : Bool) (p : Int) : Rpair Loc :=
  longPair big (.S .Outgoing p .Tint) (.S .Outgoing (p+1) .Tint)

def regPair (big : Bool) (p : Int) : Rpair Loc :=
  longPair big (.R (ireg_param p)) (.R (ireg_param (p+1)))

def placeHF (big : Bool) (ty : Typ) (c : Cursor) : Rpair Loc × Cursor :=
  match ty with
  | .Tint | .Tany32 =>
    if c.ir < 4 then (.One (.R (ireg_param c.ir)), {c with ir := c.ir + 1})
    else (.One (.S .Outgoing c.ofs ty), {c with ofs := c.ofs + 1})
  | .Tfloat | .Tany64 | .Tsingle =>
    if c.fr < 8 then (.One (.R (freg_param c.fr)), {c with fr := c.fr + 1})
    else
      let p := if ty = .Tsingle then c.ofs else align c.ofs 2
      (.One (.S .Outgoing p ty), {c with ofs := p + slot_typesize ty})
  | .Tlong =>
    let i := align c.ir 2
    if i < 4 then (regPair big i, {c with ir := i + 2})
    else (stackPair big (align c.ofs 2), ⟨i, c.fr, align c.ofs 2 + 2⟩)

def placeSF (big : Bool) (ty : Typ) (c : Cursor) : Rpair Loc × Cursor :=
  let p := if slot_typesize ty = 1 then c.ofs else align c.ofs 2
  let loc := match ty with
    | .Tint | .Tany32 =>
      .One (if p < 0 then .R (ireg_param (p+4)) else .S .Outgoing p ty)
    | .Tfloat | .Tany64 | .Tsingle =>
      .One (if p < 0 then .R (freg_param (p+4)) else .S .Outgoing p ty)
    | .Tlong => if p < 0 then regPair big (p+4) else stackPair big p
  (loc, {c with ofs := p + slot_typesize ty})

def assign (step : Typ → Cursor → Rpair Loc × Cursor) : List Typ → Cursor → List (Rpair Loc)
  | [], _ => []
  | ty :: tys, c => (step ty c).1 :: assign step tys (step ty c).2

def loc_arguments_hf (big : Bool) (tys : List Typ) (ir fr ofs : Int) :=
  assign (placeHF big) tys ⟨ir, fr, ofs⟩

def loc_arguments_sf (big : Bool) (tys : List Typ) (ofs : Int) :=
  assign (placeSF big) tys ⟨0, 0, ofs⟩

def useHF (cfg : Config) (s : Signature) := cfg.abi == .hardfloat && s.sig_cc.cc_vararg.isNone

def loc_arguments (cfg : Config) (s : Signature) :=
  if useHF cfg s then loc_arguments_hf cfg.big_endian (proj_sig_args s) 0 0 0
  else loc_arguments_sf cfg.big_endian (proj_sig_args s) (-4)

def loc_argument_charact (ofs : Int) : Loc → Prop
  | .R r => is_callee_save r = false
  | .S .Outgoing n ty => ofs ≤ n ∧ typealign ty ∣ n
  | _ => False

def loc_argument_acceptable := loc_argument_charact 0

def return_value_needs_normalization (_ : Xtype) := false
def parameter_needs_normalization (_ : Xtype) := false

private theorem param_prop (regs : List Mreg) (d : Mreg) (P : Mreg → Prop)
    (hd : P d) (hl : ∀ r ∈ regs, P r) (i : Int) : P (regs[i.toNat]?.getD d) := by
  cases e : regs[i.toNat]? with
  | none => exact hd
  | some x => exact hl _ (List.mem_of_getElem? e)

@[simp] theorem ireg_param_caller_save (n : Int) : is_callee_save (ireg_param n) = false :=
  param_prop int_param_regs .R0 (fun r => is_callee_save r = false) rfl
    (by intro r h; simp [int_param_regs] at h; rcases h with rfl|rfl|rfl|rfl <;> rfl) n

@[simp] theorem freg_param_caller_save (n : Int) : is_callee_save (freg_param n) = false :=
  param_prop float_param_regs .F0 (fun r => is_callee_save r = false) rfl
    (by intro r h; simp [float_param_regs, float_caller_save_regs] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) n

@[simp] theorem ireg_param_type (n : Int) : mreg_type (ireg_param n) = .Tany32 :=
  param_prop int_param_regs .R0 (fun r => mreg_type r = .Tany32) rfl
    (by intro r h; simp [int_param_regs] at h; rcases h with rfl|rfl|rfl|rfl <;> rfl) n

@[simp] theorem freg_param_type (n : Int) : mreg_type (freg_param n) = .Tany64 :=
  param_prop float_param_regs .F0 (fun r => mreg_type r = .Tany64) rfl
    (by intro r h; simp [float_param_regs, float_caller_save_regs] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) n

/-- Each step delivers a location of the right type. Stack words fit
    between the old and new cursors, including any alignment padding. -/
def fits (lo hi : Int) (l : Loc) : Prop :=
  loc_argument_charact lo l ∧
    match l with
    | .S _ n ty => n + slot_typesize ty ≤ hi
    | .R _ => True

def step_ok (floor : Cursor → Int) (step : Typ → Cursor → Rpair Loc × Cursor) : Prop :=
  ∀ ty c,
    let (p, c') := step ty c
    floor c ≤ floor c' ∧ forall_rpair (fits (floor c) (floor c')) p ∧
      subtype ty (typ_rpair Loc.type p) = true

set_option maxHeartbeats 800000 in
theorem placeHF_ok (big : Bool) : step_ok Cursor.ofs (placeHF big) := by
  intro ty c
  have h := align_le c.ofs 2 (by decide)
  have d := align_divides c.ofs 2 (by decide)
  cases ty <;> simp only [placeHF] <;> split <;>
    simp [stackPair, regPair, longPair, fits, loc_argument_charact,
      forall_rpair, typealign, slot_typesize, typ_rpair, Loc.type, d] <;>
    first | omega | rfl | (cases big <;> simp [subtype] <;> omega)

set_option maxHeartbeats 800000 in
theorem placeSF_ok (big : Bool) : step_ok (fun c => max 0 c.ofs) (placeSF big) := by
  intro ty c
  have h := align_le c.ofs 2 (by decide)
  have d := align_divides c.ofs 2 (by decide)
  cases ty <;> simp [placeSF, slot_typesize] <;> split <;>
    simp [stackPair, regPair, longPair, fits, loc_argument_charact,
      forall_rpair, typealign, slot_typesize, typ_rpair, Loc.type, d] <;>
    first | omega | rfl | (cases big <;> simp [subtype] <;> omega)

theorem assign_charact {step : Typ → Cursor → Rpair Loc × Cursor} {floor : Cursor → Int}
    (hs : step_ok floor step) (tys : List Typ) (c : Cursor) (p : Rpair Loc)
    (hp : p ∈ assign step tys c) : forall_rpair (loc_argument_charact (floor c)) p := by
  induction tys generalizing c with
  | nil => simp [assign] at hp
  | cons ty tys ih =>
    have h := hs ty c
    generalize he : step ty c = z at h
    obtain ⟨q, c'⟩ := z
    obtain ⟨le, fitsq, _⟩ := h
    simp only [assign, he, List.mem_cons] at hp
    rcases hp with rfl | ht
    · cases p with
      | One x => exact fitsq.1
      | Twolong x y => exact ⟨fitsq.1.1, fitsq.2.1⟩
    · have mono (l : Loc) (hl : loc_argument_charact (floor c') l) :
          loc_argument_charact (floor c) l := by
        cases l with
        | R => exact hl
        | S sl n t =>
          cases sl <;> try exact hl
          exact ⟨Int.le_trans le hl.1, hl.2⟩
      have h' := ih c' ht
      cases p with
      | One x => exact mono x h'
      | Twolong x y => exact ⟨mono x h'.1, mono y h'.2⟩

theorem assign_typed {step : Typ → Cursor → Rpair Loc × Cursor} {floor : Cursor → Int}
    (hs : step_ok floor step) (tys : List Typ) (c : Cursor) :
    subtype_list tys ((assign step tys c).map (typ_rpair Loc.type)) = true := by
  induction tys generalizing c with
  | nil => rfl
  | cons ty tys ih =>
    have h := hs ty c
    generalize he : step ty c = z at h
    obtain ⟨q, c'⟩ := z
    simp [assign, he, subtype_list, h.2.2, ih]

theorem loc_arguments_acceptable (cfg : Config) (s : Signature) (p : Rpair Loc)
    (hp : p ∈ loc_arguments cfg s) : forall_rpair loc_argument_acceptable p := by
  unfold loc_arguments at hp
  split at hp
  · exact assign_charact (placeHF_ok _) _ ⟨0, 0, 0⟩ _ hp
  · exact assign_charact (placeSF_ok _) _ ⟨0, 0, -4⟩ _ hp

theorem loc_arguments_typed (cfg : Config) (s : Signature) :
    subtype_list (proj_sig_args s) ((loc_arguments cfg s).map (typ_rpair Loc.type)) = true := by
  unfold loc_arguments
  split
  · exact assign_typed (placeHF_ok _) _ _
  · exact assign_typed (placeSF_ok _) _ _

theorem loc_arguments_main (cfg : Config) : loc_arguments cfg signature_main = [] := by
  unfold loc_arguments
  split <;> rfl

end LCC.ARM
