/-
  SysV AMD64 argument placement. Relate the register counts, the byte
  displacements consumed by va_start and the verified backend's word offsets.
-/
import LCC.X86.Asmexpand

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

/-- Numbers of consumed GP registers, SIMD registers and outgoing stack
    words. One stack argument uses two 4-byte backend words. -/
structure Position where
  gp : Int
  fp : Int
  words : Int
  deriving DecidableEq, Repr

def start : Position := ⟨0,0,0⟩

def Position.Valid (p : Position) : Prop :=
  0 ≤ p.gp ∧ p.gp ≤ 6 ∧ 0 ≤ p.fp ∧ p.fp ≤ 8 ∧ 0 ≤ p.words ∧ p.words % 2 = 0

theorem start_valid : start.Valid := by unfold Position.Valid start; decide

def floating : Typ → Bool
  | .Tfloat | .Tsingle => true
  | _ => false

def Position.advance (p : Position) (t : Typ) : Position :=
  if floating t then
    if p.fp < 8 then { p with fp := p.fp + 1 } else { p with words := p.words + 2 }
  else
    if p.gp < 6 then { p with gp := p.gp + 1 } else { p with words := p.words + 2 }

def Position.consume (p : Position) (args : List Typ) : Position :=
  args.foldl Position.advance p

def Position.reg (p : Position) (t : Typ) : Option mreg :=
  if floating t then list_nth_z float_param_regs_elf64 p.fp
  else list_nth_z int_param_regs_elf64 p.gp

def Position.place (p : Position) (t : Typ) : Loc :=
  match p.reg t with
  | some r => .R r
  | none => .S .Outgoing p.words t

theorem Position.Valid.advance {p : Position} (hp : p.Valid) (t : Typ) :
    (p.advance t).Valid := by
  unfold Position.advance Position.Valid
  unfold Position.Valid at hp
  split <;> split <;> simp only <;> omega

theorem Position.Valid.consume {p : Position} (hp : p.Valid) (args : List Typ) :
    (p.consume args).Valid := by
  induction args generalizing p with
  | nil => exact hp
  | cons t ts ih => exact ih (hp.advance t)

/-- The assembler computes the same finite register counts and byte index
    after an arbitrary list, even if either register class exhausts first. -/
theorem next_eq (p : Position) (args : List Typ) :
    next_arg_locations p.gp p.fp (p.words * 4) args =
      ((p.consume args).gp, (p.consume args).fp, (p.consume args).words * 4) := by
  induction args generalizing p with
  | nil => rfl
  | cons t ts ih =>
    change _ = (((p.advance t).consume ts).gp, ((p.advance t).consume ts).fp,
      ((p.advance t).consume ts).words * 4)
    rw [← ih]
    cases t <;> simp only [next_arg_locations, Position.advance, floating, Bool.false_eq_true,
      if_true, if_false] <;> split <;> simp [*, Int.add_mul]

private theorem nth_exists {α : Type} (xs : List α) (i : Int) (hi : 0 ≤ i)
    (hlt : i < list_length_z xs) : ∃ r, list_nth_z xs i = some r := by
  induction xs generalizing i with
  | nil => simp [list_length_z] at hlt; omega
  | cons x xs ih =>
    rw [list_length_z_cons] at hlt
    rw [list_nth_z]
    split
    · exact ⟨x,rfl⟩
    · exact ih _ (by omega) (by omega)

theorem gp_available {p : Position} (hp : p.Valid) :
    (list_nth_z int_param_regs_elf64 p.gp).isSome = true ↔ p.gp < 6 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    exact (list_nth_z_range hr).2
  · intro h
    exact Option.isSome_iff_exists.mpr (nth_exists _ _ hp.1 h)

theorem fp_available {p : Position} (hp : p.Valid) :
    (list_nth_z float_param_regs_elf64 p.fp).isSome = true ↔ p.fp < 8 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    exact (list_nth_z_range hr).2
  · intro h
    exact Option.isSome_iff_exists.mpr (nth_exists _ _ hp.2.2.1 h)

theorem place_cons {p : Position} (hp : p.Valid) (t : Typ) (ts : List Typ) :
    loc_arguments_elf64 (t::ts) p.gp p.fp p.words = .One (p.place t) ::
      loc_arguments_elf64 ts (p.advance t).gp (p.advance t).fp (p.advance t).words := by
  cases t <;> simp only [loc_arguments_elf64, Position.place, Position.reg, Position.advance,
    floating, Bool.false_eq_true, if_true, if_false, ← gp_available hp, ← fp_available hp] <;>
    split <;> simp_all only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      if_true, if_false]

/-- Splitting off the fixed parameters leaves exactly the locations needed
    for the variadic tail. This covers all backend `Typ` constructors. -/
theorem placement {p : Position} (hp : p.Valid) (fixed rest : List Typ) :
    loc_arguments_elf64 (fixed ++ rest) p.gp p.fp p.words =
      loc_arguments_elf64 fixed p.gp p.fp p.words ++
        loc_arguments_elf64 rest (p.consume fixed).gp (p.consume fixed).fp
          (p.consume fixed).words := by
  induction fixed generalizing p with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append, place_cons hp, place_cons hp, ih (hp.advance t)]
    rfl

theorem first_vararg (fixed : List Typ) (t : Typ) (ts : List Typ) :
    let p := start.consume fixed
    loc_arguments_elf64 (fixed ++ t::ts) 0 0 0 =
      loc_arguments_elf64 fixed 0 0 0 ++ .One (p.place t) ::
        loc_arguments_elf64 ts (p.advance t).gp (p.advance t).fp (p.advance t).words := by
  exact (placement start_valid fixed (t::ts)).trans
    (congrArg (loc_arguments_elf64 fixed 0 0 0 ++ ·) (place_cons (start_valid.consume fixed) t ts))

/-- Stack adjustment leaves a 16-aligned area for six GP slots and eight
    SIMD slots. The disp used for R10 agrees with the subtraction in va_start. -/
theorem frame (s : Emitter) (sz : Int) (hsz : 8 ≤ sz)
    (hvar : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true) :
    ∃ adjustment save, (sp_adjustment_elf64 sz).run s = .ok ((adjustment,save),s) ∧
      save = adjustment + 8 - 192 ∧ save % 16 = 0 ∧
      sz - 8 ≤ save ∧ save + 176 ≤ adjustment ∧ (adjustment + 8) % 16 = 0 := by
  let save := Asmexpand.align (sz - 8) 16
  let adj := Asmexpand.align (save + 176 + 8) 16 - 8
  refine ⟨adj,save,?_,?_⟩
  · simp [sp_adjustment_elf64, is_current_function_variadic, hvar]
    rfl
  · unfold adj save Asmexpand.align
    rw [if_pos (show sz - 8 ≥ 0 by omega)]; split <;> omega

/-- Exact instruction fixing AL before a variadic call. -/
theorem fixup (s : Emitter) (sg : Signature) (hvar : sg.sig_cc.cc_vararg.isSome = true) :
    (fixup_funcall_elf64 sg).run s = .ok ((), { s with
      current_code :=
        .Pmovl_ri .RAX (I32.repr (start.consume (proj_sig_args sg)).fp) :: s.current_code }) := by
  have hn := next_eq start (proj_sig_args sg)
  change next_arg_locations 0 0 0 _ = _ at hn
  simp [fixup_funcall_elf64, hvar, hn, emit, StateT.run]
  rfl

def gpOffset (p : Position) : Int32 := I32.repr (p.gp * 8)
def fpOffset (p : Position) : Int32 := I32.repr (48 + p.fp * 16)
def overflowDisp (p : Position) (size : Int) : Int :=
  I64.unsigned (I64.add (I64.repr size) (I64.repr (p.words * 4)))
def saveDisp (size : Int) : Int :=
  I64.unsigned (I64.sub (I64.repr size) (I64.repr 192))

def startCode (p : Position) (size : Int) : List Instruction :=
  [.Pmovl_ri .RAX (gpOffset p),
   .Pmovl_mr (linear_addr .RDX 0) .RAX,
   .Pmovl_ri .RAX (fpOffset p),
   .Pmovl_mr (linear_addr .RDX 4) .RAX,
   .Pleaq .RAX (linear_addr .RSP (overflowDisp p size)),
   .Pmovq_mr (linear_addr .RDX 8) .RAX,
   .Pleaq .RAX (linear_addr .RSP (saveDisp size)),
   .Pmovq_mr (linear_addr .RDX 16) .RAX]

/-- Directly encodable SysV va_start, with the RDX operand required by
    expand_builtin. The emitter stores instructions in reverse order. -/
theorem va_start (s : Emitter)
    (hvar : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (p : Position) (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (h1 : offset_in_range (overflowDisp p s.current_function_stacksize) = true)
    (h2 : offset_in_range (saveDisp s.current_function_stacksize) = true) :
    (expand_builtin_va_start_elf64 .RDX).run s = .ok ((), { s with
      current_code := (startCode p s.current_function_stacksize).reverse ++ s.current_code }) := by
  have hn := next_eq start (proj_sig_args s.current_function.fn_sig)
  rw [← hp] at hn
  change next_arg_locations 0 0 0 _ = _ at hn
  unfold overflowDisp at h1
  unfold saveDisp at h2
  have hv : s.current_function.fn_sig.sig_cc.cc_vararg ≠ none := Option.isSome_iff_ne_none.mp hvar
  simp [expand_builtin_va_start_elf64, is_current_function_variadic, hv,
    get_current_function_args, get_current_function_stacksize, hn, emit_leaq,
    Asmgen.normalize_addrmode_64, linear_addr, h1, h2]
  rfl

end LCC.Runtime.X86.Vararg
