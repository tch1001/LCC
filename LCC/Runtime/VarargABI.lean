/-
  Return and external-dispatch boundary for the variadic helpers. No
  instance of ExternalCalls is created or assumed to implement va_arg.
-/
import LCC.Runtime.Declarations

namespace LCC.Runtime.X86.Vararg

open Asm

def Kind.args (k : Kind) (r : regset) : List Val :=
  match k with
  | .composite => [r (.IR .RDI),r (.IR .RSI)]
  | _ => [r (.IR .RDI)]

def Kind.resultReg : Kind → Preg
  | .float64 => .FR .XMM0
  | _ => .IR .RAX

theorem argument_locations (k : Kind) (r : regset) (ra : Val) (m : Mem) :
    extcall_arguments (abstractEntry r ra) m (ef_sig k.ef) (k.args r) := by
  cases k
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI)) .nil
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI)) .nil
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI)) .nil
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI))
      (.cons (.extcall_arg_one _ _ (.extcall_arg_reg .SI)) .nil)

def abstractResult (k : Kind) (r : regset) (v : Val) : regset :=
  Pregmap.set .PC (r .RA)
    (set_pair (loc_external_result k.sig) v (undef_caller_save_regs r))

theorem result_location (k : Kind) (r : regset) (v : Val) :
    abstractResult k r v k.resultReg = v := by
  cases k <;> rfl

/-- The caller sees the live result, preserved registers and the post-RET
    stack pointer. RSI, RDX and flags are scratch in these leaves. -/
def returnRegs (k : Kind) (r : regset) (ra v : Val) : regset :=
  Pregmap.set k.resultReg v fun
    | .PC => ra
    | .IR .RSP => popSp r
    | .IR .RSI | .IR .RDX | .CR _ | .RA => .Vundef
    | p => r p

theorem return_refines (k : Kind) (r : regset) (ra v : Val) :
    ∀ p, Val.lessdef (abstractResult k (abstractEntry r ra) v p)
      (returnRegs k r ra v p) := by
  intro p
  cases k <;> cases p <;>
    first | exact .lessdef_undef _ | exact .lessdef_refl _ |
      (rename_i reg; cases reg <;> first | exact .lessdef_undef _ | exact .lessdef_refl _)

/-- Execute the decoded variadic helper, loading the return PC from the
    memory *after* its write to va_list. -/
def call (k : Kind) (im i64 : Image) (r : regset) (m : Mem) : Option (regset × Mem) := do
  let (v,m') ← runFetch k im i64 (r (.IR .RDI)) m
  let ra ← Mem.loadv .Mint64 m' (r (.IR .RSP))
  return (returnRegs k r ra v,m')

/-- Exact remaining semantic obligation. At a resolved vararg symbol the
    specified Asm step exists iff the supplied external model accepts the
    observed trace, scalar and memory. This includes the composite size
    argument, even though the physical routine ignores it. -/
theorem step_iff [calls : ExternalCalls] (ge : Asm.genv) (b : Block) (k : Kind)
    (r : regset) (ra v : Val) (m m' : Mem) (t : Trace)
    (hpc : r .PC = .Vptr b POfs.zero)
    (hsym : Genv.find_funct_ptr ge b = some (.External k.ef)) :
    Asm.Step ge (.State (abstractEntry r ra) m) t
      (.State (abstractResult k (abstractEntry r ra) v) m') ↔
    calls.external_functions_sem k.name k.sig (Genv.to_senv ge) (k.args r) m t v m' := by
  rw [← dispatch k]
  have hr : abstractEntry r ra .PC = .Vptr b POfs.zero := hpc
  constructor
  · intro h
    cases h with
    | exec_step_internal b' _ _ _ _ _ _ _ hpc' hfun _ _ =>
      have hb := (Val.Vptr.inj (hr.symm.trans hpc')).1
      subst b'
      rw [hsym] at hfun
      cases Option.some.inj hfun
    | exec_step_builtin b' _ _ _ _ _ _ _ _ _ _ _ _ hpc' hfun _ _ _ _ =>
      have hb := (Val.Vptr.inj (hr.symm.trans hpc')).1
      subst b'
      rw [hsym] at hfun
      cases Option.some.inj hfun
    | exec_step_external b' ef args result _ _ _ _ _ hpc' hfun hargs hext hrs =>
      have hb := (Val.Vptr.inj (hr.symm.trans hpc')).1
      subst b'
      have hef : ef = k.ef := by simpa using Option.some.inj (hfun.symm.trans hsym)
      subst ef
      have heqa := extcall_arguments_determ _ _ _ _ _ hargs (argument_locations k r ra m)
      subst args
      change abstractResult k (abstractEntry r ra) v =
          abstractResult k (abstractEntry r ra) result at hrs
      have hv := congrFun hrs k.resultReg
      rw [result_location, result_location] at hv
      subst result
      exact hext
  · intro h
    exact .exec_step_external b k.ef (k.args r) v _ _ _ _ _ hr hsym
      (argument_locations k r ra m) h rfl

private theorem return_preserved (a slot : Address) (m m' : Mem) (ra : Val)
    (hf : slot.fits 8) (hd : Apart slot 8 a 24)
    (hu : Mem.unchanged_on (a.outside 24) m m')
    (h : Mem.loadv .Mint64 m (slot.ptr 0) = some ra) :
    Mem.loadv .Mint64 m' (slot.ptr 0) = some ra := by
  rw [Address.load hf _ .Mint64 0 (by decide) (by decide)] at h ⊢
  apply Mem.load_unchanged_on hu _ h
  intro i lo hi
  simp only [size_chunk] at hi
  exact hd.out (by omega) (by omega)

private theorem call_after (k : Kind) (im i64 : Image) (r : regset) (m m' : Mem)
    (v ra : Val) (hex : runFetch k im i64 (r (.IR .RDI)) m = some (v,m'))
    (hret : Mem.loadv .Mint64 m' (r (.IR .RSP)) = some ra) :
    call k im i64 r m = some (returnRegs k r ra v,m') := by
  simp only [call,hex,Option.bind_eq_bind,Option.bind_some,hret,Option.pure_def]

/-- Unconditional physical return and ABI result for a checked argument,
    plus a precise iff for linking that result to a given ExternalCalls. -/
theorem call_correct [calls : ExternalCalls] (ge : Asm.genv) (b : Block) (k : Kind)
    (im i64 : Image) (a : Areas) (p : Position) (m : Mem) (r : regset)
    (slot : Address) (ra v : Val)
    (hc : checkFetch k im i64 = true) (hp : p.Valid) (h : Cursor a p m)
    (ha : Argument a p k m v) (hrdi : r (.IR .RDI) = a.ap.ptr 0)
    (hrsp : r (.IR .RSP) = slot.ptr 0)
    (hf : slot.fits 8) (hd : Apart slot 8 a.ap 24)
    (hret : Mem.loadv .Mint64 m (slot.ptr 0) = some ra)
    (hpc : r .PC = .Vptr b POfs.zero)
    (hsym : Genv.find_funct_ptr ge b = some (.External k.ef)) :
    ∃ regs m', call k im i64 r m = some (regs,m') ∧
      regs k.resultReg = v ∧ regs .PC = ra ∧ regs (.IR .RSP) = popSp r ∧
      Updated a (p.advance k.ty) m m' ∧
      (∀ q, Val.lessdef (abstractResult k (abstractEntry r ra) v q) (regs q)) ∧
      (Asm.Step ge (.State (abstractEntry r ra) m) E0
          (.State (abstractResult k (abstractEntry r ra) v) m') ↔
       calls.external_functions_sem k.name k.sig (Genv.to_senv ge) (k.args r) m E0 v m') := by
  obtain ⟨m',hex,hu⟩ := checked_fetch_correct k im i64 hc hp h v ha
  have hret' := return_preserved a.ap slot m m' ra hf hd hu.2 hret
  have hcall := call_after k im i64 r m m' v ra
    (by rw [hrdi]; exact hex) (by rw [hrsp]; exact hret')
  exact ⟨returnRegs k r ra v,m',hcall,
    by cases k <;> rfl, by cases k <;> rfl, by cases k <;> rfl,hu,
    return_refines k r ra v,step_iff ge b k r ra v m m' E0 hpc hsym⟩

end LCC.Runtime.X86.Vararg
