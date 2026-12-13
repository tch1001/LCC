/-
  LCC — Lean C Compiler
  x86-64 ABI selection from configure, x86/extractionMachdep.v,
  x86/Conventions1.v, x86/Stacklayout.v and driver/Frontend.ml.
-/
import LCC.Target.Selection
import LCC.X86.TargetPrinter
import LCC.X86.Asmexpand
import LCC.Cparser.Machine

namespace LCC.X86_64

abbrev System := Target.X86_64System

def target (sys : System) := Target.x86_64 sys

def win64 (sys : System) := (target sys).win64

/-- CompCert uses Machine.x86_64 for *all* 64-bit x86 systems, including
    Cygwin (LP64). The Win64 calling convention is selected independently. -/
def machine (_ : System) := Cparser.Machine.x86_64

def platform : System → TargetPrinter.Platform
  | .linux | .bsd => .ELF
  | .macos => .MacOS
  | .cygwin => .Cygwin

theorem platform_agreement (sys : System) :
    TargetPrinter.platform_of_string (target sys).key.system = some (platform sys) ∧
    (machine sys).sizeof_ptr = (target sys).pointerBytes ∧
    (machine sys).sizeof_long = 8 ∧ (target sys).splitlong = false ∧
    (win64 sys = true ↔ sys = .cygwin) := by
  cases sys <;> decide

/-- Register assignment is positional on Cygwin. SysV uses independent
    counters for integer and float registers. Offsets count 32-bit words. -/
def loc_arguments (sys : System) (s : Signature) :=
  if win64 sys then loc_arguments_win64 (proj_sig_args s) 0 0
  else loc_arguments_elf64 (proj_sig_args s) 0 0 0

def availableRegisters (sys : System) : alloc_regs :=
  if win64 sys then
    { preferred_int_regs := [.AX, .CX, .DX, .R8, .R9, .R10, .R11]
      remaining_int_regs := [.BX, .SI, .DI, .BP, .R12, .R13, .R14, .R15]
      preferred_float_regs := [.X0, .X1, .X2, .X3, .X4, .X5]
      remaining_float_regs := [.X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15] }
  else allocatable_registers ()

def calleeSave (sys : System) (r : Mreg) : Bool :=
  match r with
  | .SI | .DI | .X6 | .X7 | .X8 | .X9 | .X10 | .X11 | .X12 | .X13
  | .X14 | .X15 => win64 sys
  | _ => is_callee_save r

def shadowBytes (sys : System) : Int := if win64 sys then 32 else 0

/-- Physical offset from RSP on entry, including the pushed PC. -/
def incomingOffset (sys : System) (words : Int) := 8 + shadowBytes sys + 4 * words

theorem result_caller_save (sys : System) (sg : Signature) :
    forall_rpair (fun r => calleeSave sys r = false) (loc_result_64 sg) := by
  unfold loc_result_64
  cases proj_sig_res sg <;> rfl

theorem sysv_arguments (sys : System) (sg : Signature) (h : sys ≠ .cygwin) :
    loc_arguments sys sg = LCC.loc_arguments sg ∧
    shadowBytes sys = Stacklayout.fe_ofs_arg ∧ ∀ r, calleeSave sys r = is_callee_save r := by
  cases sys <;> try contradiction
  all_goals
    refine ⟨rfl, rfl, ?_⟩
    intro r
    cases r <;> rfl

theorem registers_partition (sys : System) (r : Mreg) :
    let a := availableRegisters sys
    (r ∈ a.preferred_int_regs ++ a.preferred_float_regs ↔
       calleeSave sys r = false ∧ r ≠ .FP0) ∧
    (r ∈ a.remaining_int_regs ++ a.remaining_float_regs ↔ calleeSave sys r = true) := by
  cases sys <;> cases r <;> decide

/-- Each register argument is caller-save. Each stack argument is
    eight-byte aligned and begins above both PC and any home area. -/
def acceptable (sys : System) : Loc → Prop
  | .R r => calleeSave sys r = false
  | .S .Outgoing ofs _ =>
    8 + shadowBytes sys ≤ incomingOffset sys ofs ∧ 8 ∣ incomingOffset sys ofs
  | _ => False

private theorem stack_ok (sys : System) (ofs : Int) (ty : Typ)
    (h : 0 ≤ ofs ∧ 2 ∣ ofs) : acceptable sys (.S .Outgoing ofs ty) := by
  rcases h with ⟨ho, n, rfl⟩
  simp only [acceptable, incomingOffset, shadowBytes]
  split <;> omega

theorem arguments_acceptable (sys : System) (sg : Signature) {l : Loc}
    (h : l ∈ regs_of_rpairs (loc_arguments sys sg)) : acceptable sys l := by
  obtain ⟨p, hp, hl⟩ := in_regs_of_rpairs_inv h
  unfold loc_arguments at hp
  split at hp
  · rename_i hw
    have hh := loc_arguments_win64_charact _ _ _ _ hp (by decide)
    have hc : loc_argument_win64_charact 0 l := by
      cases p with
      | One x => simp [regs_of_rpair] at hl; subst l; exact hh
      | Twolong x y =>
        simp [regs_of_rpair] at hl
        rcases hl with rfl | rfl
        · exact hh.1
        · exact hh.2
    cases l with
    | R r =>
      cases r <;> simp [loc_argument_win64_charact, int_param_regs_win64,
        float_param_regs_win64] at hc <;> rfl
    | S sl ofs ty =>
      cases sl with
      | Outgoing => exact stack_ok _ _ _ hc
      | _ => cases hc
  · rename_i hw
    have hh := loc_arguments_elf64_charact _ _ _ _ _ hp (by decide)
    have hc : loc_argument_elf64_charact 0 l := by
      cases p with
      | One x => simp [regs_of_rpair] at hl; subst l; exact hh
      | Twolong x y =>
        simp [regs_of_rpair] at hl
        rcases hl with rfl | rfl
        · exact hh.1
        · exact hh.2
    cases l with
    | R r =>
      have he := (sysv_arguments sys sg (by intro e; subst sys; contradiction)).2.2 r
      simp only [acceptable, he]
      cases r <;> simp [loc_argument_elf64_charact, int_param_regs_elf64,
        float_param_regs_elf64] at hc <;> rfl
    | S sl ofs ty =>
      cases sl with
      | Outgoing => exact stack_ok _ _ _ hc
      | _ => cases hc

/-- Matching CompCert expansion for unprototyped / variadic calls. -/
def fixup (sys : System) (sg : Signature) : Asmexpandaux.EmitM Unit :=
  if win64 sys then Asmexpand.fixup_funcall_win64 sg else Asmexpand.fixup_funcall_elf64 sg

def vaListSize (sys : System) : Nat := if win64 sys then 8 else 24

end LCC.X86_64
