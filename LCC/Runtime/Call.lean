/-
  Relate the executable leaf semantics to the SysV external function step.
  The physical machine starts after CALL, with the return address on stack.
-/
import LCC.Runtime.Leaf
import LCC.X86.SplitLong

namespace LCC.Runtime.X86

open Asm

def Conversion.name : Conversion → String
  | .utod => "__compcert_i64_utod"
  | .utof => "__compcert_i64_utof"
  | .dtou => "__compcert_i64_dtou"

def Conversion.sig : Conversion → Signature
  | .utod => SplitLong.sig_l_f
  | .utof => SplitLong.sig_l_s
  | .dtou => SplitLong.sig_f_l

def Conversion.builtin : Conversion → builtin_function
  | .utod => .BI_standard .BI_i64_utod
  | .utof => .BI_standard .BI_i64_utof
  | .dtou => .BI_standard .BI_i64_dtou

def Conversion.ef (k : Conversion) : ExternalFunction := .EF_runtime k.name k.sig

theorem lookup (k : Conversion) :
    lookup_builtin_function k.name k.sig = some k.builtin := by
  cases k <;> decide +kernel

def Conversion.arg (k : Conversion) (r : regset) : Val :=
  match k with
  | .dtou => r (.FR .XMM0)
  | _ => r (.IR .RDI)

def Conversion.result (k : Conversion) (s : Scratch) : Val :=
  match k with
  | .dtou => s.ax
  | _ => s.xmm

/-- Only require the scalar input and definedness of the C conversion.
    A pointer carried in a 64-bit GPR is not an integer operand here. -/
def Defined (k : Conversion) (r : regset) : Prop :=
  match k with
  | .dtou => ∃ x n, r (.FR .XMM0) = .Vfloat x ∧ Float.to_longu x = some n
  | _ => ∃ x, r (.IR .RDI) = .Vlong x

theorem run_builtin (im : Image) (k : Conversion) (r : regset)
    (hcheck : check k im = true) (hdef : Defined k r) :
    ∃ out, run 10 im.fetch 0 (scratch r) = some out ∧
      builtin_function_sem k.builtin [k.arg r] = some (k.result out) := by
  cases k with
  | utod =>
    obtain ⟨x,hx⟩ := hdef
    obtain ⟨out,hr,hout⟩ := run_from_unsigned im (scratch r) x false hcheck hx
    refine ⟨out,hr,?_⟩
    simp only [Conversion.arg, hx, Conversion.result, hout]
    exact utod_builtin x
  | utof =>
    obtain ⟨x,hx⟩ := hdef
    obtain ⟨out,hr,hout⟩ := run_from_unsigned im (scratch r) x true hcheck hx
    refine ⟨out,hr,?_⟩
    simp only [Conversion.arg, hx, Conversion.result, hout]
    exact utof_builtin x
  | dtou =>
    obtain ⟨x,n,hx,hn⟩ := hdef
    obtain ⟨out,hr,hout⟩ := run_to_unsigned im (scratch r) x n hcheck hx (dtou_correct x n hn)
    refine ⟨out,hr,?_⟩
    simp only [Conversion.arg, hx, Conversion.result, hout]
    change (Float.to_longu x).map Val.Vlong = some (.Vlong n)
    rw [hn]; rfl

def popSp (r : regset) : Val := Val.addl (r (.IR .RSP)) (.Vlong (I64.repr 8))

/-- Pre-expansion Asm represents the return address by RA and has already
    hidden the stack slot from RSP. The memory argument below is the
    post-CALL memory in both models. -/
def abstractEntry (r : regset) (ra : Val) : regset :=
  Pregmap.set .RA ra (Pregmap.set (.IR .RSP) (popSp r) r)

def finish (r : regset) (ra : Val) (s : Scratch) : regset
  | .PC => ra
  | .IR .RSP => popSp r
  | .IR .RDI => s.di
  | .IR .RAX => s.ax
  | .FR .XMM0 => s.xmm
  | .CR _ | .RA => .Vundef
  | p => r p

/-- Run the candidate bytes and return through the actual stack cell.
    The leaf does not write memory. -/
def invoke (im : Image) (r : regset) (m : Mem) : Option (regset × Mem) := do
  let out ← run 10 im.fetch 0 (scratch r)
  let ra ← Mem.loadv .Mint64 m (r (.IR .RSP))
  return (finish r ra out, m)

def abstractReturn (k : Conversion) (r : regset) (result : Val) : regset :=
  Pregmap.set .PC (r .RA)
    (set_pair (loc_external_result k.sig) result (undef_caller_save_regs r))

theorem arguments (k : Conversion) (r : regset) (ra : Val) (m : Mem) :
    extcall_arguments (abstractEntry r ra) m (ef_sig k.ef) [k.arg r] := by
  cases k
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI)) .nil
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .DI)) .nil
  · exact .cons (.extcall_arg_one _ _ (.extcall_arg_reg .X0)) .nil

theorem registers (k : Conversion) (r : regset) (ra : Val) (out : Scratch) :
    ∀ p, Val.lessdef
      (abstractReturn k (abstractEntry r ra) (k.result out) p)
      (finish r ra out p) := by
  intro p
  cases k <;> cases p <;>
    first | exact .lessdef_undef _ | exact .lessdef_refl _ |
      (rename_i reg; cases reg <;> first | exact .lessdef_undef _ | exact .lessdef_refl _)

/-- For every validated image and every defined SysV input, execution is
    successful and refines the pre-expansion external step on *all* registers.
    The call-site/symbol link, valid saved return PC, and the correspondence of
    the candidate byte image to the loaded executable are separate obligations. -/
theorem invoke_correct [ExternalCalls] (im : Image) (k : Conversion)
    (ge : Asm.genv) (b : Block) (r : regset) (m : Mem) (ra : Val)
    (hcheck : check k im = true) (hdef : Defined k r)
    (hpc : r .PC = .Vptr b POfs.zero)
    (hsym : Genv.find_funct_ptr ge b = some (.External k.ef))
    (hret : Mem.loadv .Mint64 m (r (.IR .RSP)) = some ra) :
    ∃ physical abstract, invoke im r m = some (physical, m) ∧
      Asm.Step ge (.State (abstractEntry r ra) m) E0 (.State abstract m) ∧
      ∀ p, Val.lessdef (abstract p) (physical p) := by
  obtain ⟨out,hr,hsem⟩ := run_builtin im k r hcheck hdef
  refine ⟨finish r ra out, abstractReturn k (abstractEntry r ra) (k.result out),
    ?_, ?_, registers k r ra out⟩
  · simp [invoke, hr, hret]
  · refine .exec_step_external b k.ef [k.arg r] (k.result out) _ _ _ _ _
      hpc hsym (arguments k r ra m) ?_ rfl
    change builtin_or_external_sem k.name k.sig _ _ _ _ _ _
    rw [builtin_or_external_sem, lookup k]
    exact .intro _ _ _ hsem

/-- A return PC just pushed by CALL is readable by RET. -/
theorem saved_pc {m m' : Mem} {b rb : Block} {o ro : Ptrofs}
    (h : Mem.storev .Mint64 m (.Vptr b o) (.Vptr rb ro) = some m') :
    Mem.loadv .Mint64 m' (.Vptr b o) = some (.Vptr rb ro) := by
  simp only [Mem.storev] at h
  split at h
  · rename_i hsize
    simp only [Mem.loadv, if_pos hsize]
    exact Mem.load_store_same _ _ _ _ _ _ h
  · contradiction

/-- The CALL/RET pair only writes its eight-byte slot. In particular the
    callee may return through memory without assuming a separate RA oracle. -/
theorem invoke_after_push [ExternalCalls] (im : Image) (k : Conversion)
    (ge : Asm.genv) (b : Block) (r : regset) (before m : Mem)
    (stack ret : Block) (slot ofs : Ptrofs)
    (hcheck : check k im = true) (hdef : Defined k r)
    (hpc : r .PC = .Vptr b POfs.zero)
    (hsym : Genv.find_funct_ptr ge b = some (.External k.ef))
    (hsp : r (.IR .RSP) = .Vptr stack slot)
    (hpush : Mem.storev .Mint64 before (.Vptr stack slot) (.Vptr ret ofs) = some m) :
    ∃ physical abstract, invoke im r m = some (physical, m) ∧
      Asm.Step ge (.State (abstractEntry r (.Vptr ret ofs)) m) E0 (.State abstract m) ∧
      (∀ p, Val.lessdef (abstract p) (physical p)) ∧
      Mem.unchanged_on (fun b' i => b' ≠ stack ∨ i < POfs.unsigned slot ∨
        POfs.unsigned slot + 8 ≤ i) before m := by
  obtain ⟨phys,ab,hexec,hstep,hr⟩ := invoke_correct im k ge b r m (.Vptr ret ofs)
    hcheck hdef hpc hsym (by rw [hsp]; exact saved_pc hpush)
  refine ⟨phys,ab,hexec,hstep,hr,Mem.storev_unchanged_on _ hpush ?_⟩
  intro i hlo hhi
  change i < POfs.unsigned slot + 8 at hhi
  simp only [ne_eq, not_true_eq_false, false_or]
  omega

end LCC.Runtime.X86
