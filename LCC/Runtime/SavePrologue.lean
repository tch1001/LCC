/-
  The eighth symbol enters the code only during Pallocframe expansion.
  Check the actual emitted fragment and the save pointer it passes in R10.
-/
import LCC.Runtime.VarargBytes

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

def saveBase (sz : Int) : Int := Asmexpand.align (sz - 8) 16

def fullSize (sz : Int) : Int := saveBase sz + 192

def DirectFrame (sz : Int) : Prop := 8 ≤ sz ∧ fullSize sz ≤ I32.max_signed

def beforeSave (sz : Int) : List Instruction :=
  [.Psubq_ri .RSP (I64.repr (fullSize sz - 8)),
   .Pcfi_adjust (I32.repr (fullSize sz - 8)),
   .Pleaq .R10 (linear_addr .RSP (saveBase sz))]

def prologue [InternStringOracle] (sz : Int) (link : Ptrofs) : List Instruction :=
  beforeSave sz ++ [
   .Pcall_s (intern_string "__compcert_va_saveregs") va_saveregs_sig,
   .Pleaq .RAX (linear_addr .RSP (fullSize sz)),
   .Pmovq_mr (linear_addr .RSP (POfs.unsigned link)) .RAX]

theorem save_bounds {sz : Int} (h : DirectFrame sz) :
    0 ≤ saveBase sz ∧ sz - 8 ≤ saveBase sz ∧ saveBase sz % 16 = 0 ∧
      Asmexpand.align (saveBase sz + 176 + 8) 16 = fullSize sz := by
  have hlo := h.1
  unfold fullSize saveBase Asmexpand.align
  rw [if_pos (show sz - 8 ≥ 0 by omega)]
  split <;> omega

private theorem bind_ok {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

/-- Expansion sets exactly the stack size used by va_start. The CFI
    adjustment changes metadata only. -/
theorem allocframe [InternStringOracle] (s : Emitter) (sz : Int) (ra link : Ptrofs)
    (h : DirectFrame sz)
    (hv : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true) :
    (expand_instruction (.Pallocframe sz ra link)).run s = .ok ((), { s with
      current_code := (prologue sz link).reverse ++ s.current_code
      current_function_stacksize := fullSize sz }) := by
  obtain ⟨hlo,_,_,hsize⟩ := save_bounds h
  have hi := h.2
  have h₁ : offset_in_range (saveBase sz) = true := by
    unfold fullSize I32.max_signed at hi
    simp [offset_in_range, I32.min_signed, I32.max_signed]; omega
  have h₂ : offset_in_range (fullSize sz) = true := by
    simp [offset_in_range,hi,I32.min_signed]
    unfold fullSize
    omega
  have ha : (sp_adjustment_elf64 sz).run s = .ok ((fullSize sz - 8,saveBase sz),s) := by
    simp [sp_adjustment_elf64,is_current_function_variadic,hv]
    unfold saveBase at *
    rw [hsize]
    rfl
  simp [expand_instruction,Archi.win64,Archi.ptr64,ha,show saveBase sz ≥ 0 from hlo,
    emit_leaq, Asmgen.normalize_addrmode_64, linear_addr,h₁,h₂,bind_ok]
  rfl

/-- The expander emits SUBQ and CFI after the Asm semantic boundary.
    SUBQ clobbers flags, CFI has no run-time operation, then use Asm for
    the rest of the straight-line prefix. The PC counts instructions. -/
def runSetup (ge : Asm.genv) (f : Asm.Function) (r : regset) (m : Mem) :
    List Instruction → Outcome
  | .Psubq_ri .RSP n :: .Pcfi_adjust _ :: tail =>
    let rsp := Val.subl (r (.IR .RSP)) (.Vlong n)
    straight ge f tail (nextinstr_nf (Pregmap.set (.IR .RSP) rsp r)) m
  | _ => .Stuck

def saveAddress (sp : Address) (sz : Int) : Address := ⟨sp.b,sp.off + saveBase sz⟩

theorem saveAddress_eq (ap sp : Address) (sz : Int) :
    saveAddress sp sz = (areas ap sp (fullSize sz)).save := by
  simp [saveAddress,areas,fullSize]

theorem minus_ptr (sp : Address) (i n : Int) :
    Val.subl (sp.ptr i) (.Vlong (I64.repr n)) = sp.ptr (i - n) := by
  rw [Val.subl_addl_opp, show I64.neg (I64.repr n) = I64.repr (-n) by
    unfold I64.repr I64.neg; rw [BitVec.ofInt_neg]]
  exact (Address.plus_ptr sp i (-n)).trans (by rw [Int.sub_eq_add_neg])

/-- R10 is derived from the caller stack. The set of possible GP/SIMD
    arguments and the value of AL are unchanged. -/
theorem setup_correct (ge : Asm.genv) (f : Asm.Function) (r : regset) (m : Mem)
    (sz : Int) (sp : Address) (hr : r (.IR .RSP) = sp.ptr (fullSize sz - 8)) :
    ∃ rs, runSetup ge f r m (beforeSave sz) = .Next rs m ∧
      rs (.IR .RSP) = sp.ptr 0 ∧ rs (.IR .R10) = (saveAddress sp sz).ptr 0 ∧
      rs (.IR .RAX) = r (.IR .RAX) ∧
      rs .PC = Val.offset_ptr (Val.offset_ptr (r .PC) POfs.one) POfs.one ∧
      ∀ t ∈ slots true, rs t.reg = r t.reg := by
  let r' := nextinstr_nf (Pregmap.set (.IR .RSP) (sp.ptr 0) r)
  let rs := nextinstr (Pregmap.set (.IR .R10) ((saveAddress sp sz).ptr 0) r')
  have hea : eval_addrmode64 ge (linear_addr .RSP (saveBase sz)) r' =
      (saveAddress sp sz).ptr 0 := by
    change Val.addl (sp.ptr 0) (.Vlong (I64.add I64.zero (I64.repr (saveBase sz)))) = _
    rw [I64.add_zero_l]
    change plus _ (saveBase sz) = _
    rw [Address.plus_ptr,Int.zero_add]
    simp [saveAddress,Address.ptr]
  refine ⟨rs,?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [beforeSave,runSetup,hr,minus_ptr,Int.sub_self]
    change Outcome.Next (nextinstr (Pregmap.set (.IR .R10)
      (eval_addrmode64 ge (linear_addr .RSP (saveBase sz)) r') r')) m = _
    rw [hea]
  · simp only [slots,if_true,gpSlots,fpSlots,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    repeat' constructor

end LCC.Runtime.X86.Vararg
