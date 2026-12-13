/-
  Expansion and execution of ordinary SysV x86-64 stack frames.
-/
import LCC.X86.AsmexpandProof.Machine
import LCC.X86.Asmgenproof

namespace LCC.AsmexpandProof

open Asm Asmexpand Asmexpandaux Ireg

/-- CALL has already allocated eight bytes for the return address. -/
def adjustment (size : Int) : Int := Asmexpand.align size 16 - 8

def prologue (size : Int) (link : Ptrofs) : Asm.code :=
  let a := adjustment size
  [.Psubq_ri RSP (I64.repr a),
   .Pcfi_adjust (I32.repr a),
   .Pleaq RAX (linear_addr RSP (a + 8)),
   .Pmovq_mr (linear_addr RSP (POfs.unsigned link)) RAX]

def epilogue (size : Int) : Asm.code :=
  [.Paddq_ri RSP (I64.repr (adjustment size))]

theorem adjustment_spec {size : Int} (h : 8 ≤ size) :
    size ≤ adjustment size + 8 ∧ adjustment size + 8 < size + 16 ∧
    (adjustment size + 8) % 16 = 0 := by
  simp only [adjustment, Asmexpand.align, if_pos (show size ≥ 0 by omega)]
  omega

theorem emit_prologue [InternStringOracle] {s : Emitter} {size : Int}
    (ra link : Ptrofs)
    (hn : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = false)
    (hr : offset_in_range (adjustment size + 8) = true) :
    (expand_instruction (.Pallocframe size ra link)).run s =
      .ok ((), { s with
        current_code := (prologue size link).reverse ++ s.current_code,
        current_function_stacksize := adjustment size + 8 }) := by
  unfold adjustment at hr
  simp only [expand_instruction, Archi.win64, Archi.ptr64, Bool.false_eq_true,
    if_false, if_true, sp_adjustment_elf64, is_current_function_variadic,
    emit_leaq, Asmgen.normalize_addrmode_64, linear_addr, hr, StateT.run_bind,
    StateT.run_pure, StateT.run_get, pure_bind, hn]
  rfl

theorem emit_epilogue [InternStringOracle] {s : Emitter} (size : Int)
    (ra link : Ptrofs)
    (hn : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = false) :
    (expand_instruction (.Pfreeframe size ra link)).run s =
      .ok ((), { s with current_code := (epilogue size).reverse ++ s.current_code }) := by
  simp only [expand_instruction, Archi.win64, Archi.ptr64, Bool.false_eq_true,
    if_false, if_true, sp_adjustment_elf64, is_current_function_variadic,
    StateT.run_bind, StateT.run_pure, StateT.run_get, pure_bind, hn]
  rfl

open Asmgenproof

/-- A nonempty straight-line fragment. Every instruction both executes
    successfully and advances the PC. -/
inductive Straight (ge : genv) (f : Asm.Function) :
    Asm.code → regset → Mem → regset → Mem → Prop where
  | one {i rs m rs' m'}
      (he : exec ge f i rs m = .Next rs' m')
      (hp : rs' .PC = Val.offset_ptr (rs .PC) POfs.one) :
      Straight ge f [i] rs m rs' m'
  | cons {i is rs m r t rs' m'}
      (he : exec ge f i rs m = .Next r t)
      (hp : r .PC = Val.offset_ptr (rs .PC) POfs.one)
      (ht : Straight ge f is r t rs' m') :
      Straight ge f (i :: is) rs m rs' m'

theorem fetch_step {ge : genv} {f : Asm.Function}
    {b : Block} {o : Ptrofs} {i : Instruction} {rs rs' : regset} {m m' : Mem}
    (hp : rs .PC = .Vptr b o)
    (hf : Genv.find_funct_ptr ge b = some (.Internal f))
    (hi : find_instr (POfs.unsigned o) f.fn_code = some i)
    (he : exec ge f i rs m = .Next rs' m') :
    Step ge (.State rs m) E0 (.State rs' m') := by
  exact ⟨rfl, by simp [tick, hp, hf, hi, he]⟩

/-- Lift straight-line effects to the actual instruction-fetch semantics.
    The length bound prevents PC wraparound while following the code tail. -/
theorem Straight.steps {ge : genv} {f : Asm.Function}
    {b : Block} {o : Ptrofs} {c rest : Asm.code}
    {rs rs' : regset} {m m' : Mem}
    (h : Straight ge f c rs m rs' m')
    (hlen : list_length_z f.fn_code ≤ POfs.max_unsigned)
    (hp : rs .PC = .Vptr b o)
    (hf : Genv.find_funct_ptr ge b = some (.Internal f))
    (ht : code_tail (POfs.unsigned o) f.fn_code (c ++ rest)) :
    Smallstep.Plus Step ge (.State rs m) E0 (.State rs' m') ∧
    ∃ o', rs' .PC = .Vptr b o' ∧ code_tail (POfs.unsigned o') f.fn_code rest := by
  induction h generalizing o with
  | one he hn =>
    exact ⟨Smallstep.plus_one _ (fetch_step hp hf (find_instr_tail ht) he),
      POfs.add o POfs.one, by simpa [hp, Val.offset_ptr] using hn,
      code_tail_next_int hlen ht⟩
  | cons he hn _ ih =>
    obtain ⟨steps, after⟩ := ih (o := POfs.add o POfs.one)
      (by simpa [hp, Val.offset_ptr] using hn) (code_tail_next_int hlen ht)
    exact ⟨Smallstep.plus_left' _ (fetch_step hp hf (find_instr_tail ht) he)
      steps rfl, after⟩

def base (entry : Ptrofs) (size : Int) : Ptrofs :=
  POfs.sub entry (POfs.repr (adjustment size))

def caller (entry : Ptrofs) : Ptrofs :=
  POfs.add entry (POfs.repr 8)

theorem base_restore (entry : Ptrofs) (size : Int) :
    POfs.add (base entry size) (POfs.repr (adjustment size)) = entry :=
  BitVec.sub_add_cancel ..

theorem base_caller (entry : Ptrofs) (size : Int) :
    POfs.add (base entry size) (POfs.repr (adjustment size + 8)) = caller entry := by
  rw [POfs.repr_add, ← POfs.add_assoc, base_restore]
  rfl

theorem linear_address (ge : genv) (rs : regset) {b : Block} {o : Ptrofs}
    (h : rs (.IR RSP) = .Vptr b o) (n : Int) :
    eval_addrmode64 ge (linear_addr RSP n) rs = .Vptr b (POfs.add o (POfs.repr n)) := by
  simp [eval_addrmode64, linear_addr, Val.addl, h, Archi.ptr64,
    I64.add_zero_l, POfs.of_int64_eq, POfs.repr]

theorem store_link (ge : genv) (f : Asm.Function)
    {rs : regset} {m m' : Mem} {b : Block} {o link : Ptrofs} {v : Val}
    (hsp : rs (.IR RSP) = .Vptr b o) (hax : rs (.IR RAX) = v)
    (hs : Mem.storev Mptr m (.Vptr b (POfs.add o link)) v = some m') :
    exec ge f (.Pmovq_mr (linear_addr RSP (POfs.unsigned link)) RAX) rs m =
      .Next (nextinstr_nf rs) m' := by
  have ha : eval_addrmode ge (linear_addr RSP (POfs.unsigned link)) rs =
      .Vptr b (POfs.add o link) := by
    simp only [eval_addrmode, Archi.ptr64, if_true, linear_address ge rs hsp,
      show POfs.repr (POfs.unsigned link) = link from I64.repr_unsigned link]
  change exec_store ge Mptr m (linear_addr RSP (POfs.unsigned link))
    rs (.IR RAX) [] = _
  unfold exec_store
  rw [ha, hax, hs]
  rfl

/-- Execution of the four actual prologue instructions. RAX and [RSP+link]
    both receive the caller's SP, which is eight bytes above the entry SP.
    This equation is modular and does not itself imply stack space. -/
theorem enter_correct (ge : genv) (f : Asm.Function)
    {rs : regset} {m m' : Mem} {b : Block} {entry link : Ptrofs} {size : Int}
    (hsp : rs (.IR RSP) = .Vptr b entry)
    (hs : Mem.storev Mptr m (.Vptr b (POfs.add (base entry size) link))
      (.Vptr b (caller entry)) = some m') :
    ∃ rs', Straight ge f (prologue size link) rs m rs' m' ∧
      rs' (.IR RSP) = .Vptr b (base entry size) ∧
      rs' (.IR RAX) = .Vptr b (caller entry) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → r ≠ .IR RAX → rs' r = rs r := by
  let r₁ := nextinstr_nf (Pregmap.set (.IR RSP) (.Vptr b (base entry size)) rs)
  let r₂ := nextinstr r₁
  let r₃ := nextinstr (Pregmap.set (.IR RAX) (.Vptr b (caller entry)) r₂)
  have h₂ : r₂ (.IR RSP) = .Vptr b (base entry size) := rfl
  have h₃ : r₃ (.IR RSP) = .Vptr b (base entry size) := rfl
  have hsub : exec ge f (.Psubq_ri RSP (I64.repr (adjustment size))) rs m =
      .Next r₁ m := by
    change Outcome.Next (nextinstr_nf (Pregmap.set (.IR RSP)
      (Val.subl (rs (.IR RSP)) (.Vlong (I64.repr (adjustment size)))) rs)) m = _
    simp only [hsp, Val.subl, Archi.ptr64, if_true, POfs.of_int64_eq, r₁, base, POfs.repr]
  have hlea : exec ge f (.Pleaq RAX (linear_addr RSP (adjustment size + 8))) r₂ m =
      .Next r₃ m := by
    change Outcome.Next (nextinstr (Pregmap.set (.IR RAX)
      (eval_addrmode64 ge (linear_addr RSP (adjustment size + 8)) r₂) r₂)) m = _
    rw [linear_address ge r₂ h₂, base_caller]
  have hstore := store_link ge f h₃ (show r₃ (.IR RAX) = .Vptr b (caller entry) from rfl) hs
  refine ⟨nextinstr_nf r₃, ?_, rfl, rfl, ?_⟩
  · exact .cons hsub rfl (.cons (i := .Pcfi_adjust (I32.repr (adjustment size)))
      (r := r₂) (t := m) rfl rfl
      (.cons hlea rfl (.one hstore rfl)))
  · intro r hd hn ha
    dsimp only [r₃, r₂, r₁]
    rw [nextinstr_nf_inv1 hd, nextinstr_inv1 hd]
    have hset : ∀ (v : Val) (x : regset), Pregmap.set (.IR RAX) v x r = x r :=
      fun v x => Pregmap.gso _ _ v x ha
    rw [hset, nextinstr_inv1 hd, nextinstr_nf_inv1 hd]
    exact Pregmap.gso _ _ _ _ hn

theorem leave_correct (ge : genv) (f : Asm.Function)
    {rs : regset} (m : Mem) {b : Block} {entry : Ptrofs} {size : Int}
    (hsp : rs (.IR RSP) = .Vptr b (base entry size)) :
    ∃ rs', Straight ge f (epilogue size) rs m rs' m ∧
      rs' (.IR RSP) = .Vptr b entry ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → rs' r = rs r := by
  let r' := nextinstr_nf (Pregmap.set (.IR RSP) (.Vptr b entry) rs)
  refine ⟨r', .one ?_ rfl, rfl, ?_⟩
  · change Outcome.Next (nextinstr_nf (Pregmap.set (.IR RSP)
      (Val.addl (rs (.IR RSP)) (.Vlong (I64.repr (adjustment size)))) rs)) m = _
    rw [hsp]
    simp only [Val.addl, Archi.ptr64, if_true, POfs.of_int64_eq]
    rw [show I64.repr (adjustment size) = POfs.repr (adjustment size) from rfl,
      base_restore]
  · intro r hd hn
    unfold r'
    rw [nextinstr_nf_inv1 hd]
    exact Pregmap.gso _ _ _ _ hn

end LCC.AsmexpandProof
