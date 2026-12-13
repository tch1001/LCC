/-
  Execute the actual direct-displacement SysV va_start expansion and prove
  that the four stores establish the cursor consumed by the runtime.
-/
import LCC.Runtime.Vararg

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

/-- Straight-line execution, using Asm.exec_instr without a second set
    of load, store or effective-address semantics. -/
def straight (ge : Asm.genv) (f : Asm.Function) :
    List Instruction → regset → Mem → Outcome
  | [], rs, m => .Next rs m
  | i::tail, rs, m =>
    match exec_instr ge f i rs m with
    | .Stuck => .Stuck
    | .Next rs' m' => straight ge f tail rs' m'

/-- Addresses relative to the already-adjusted stack pointer. -/
def areas (ap sp : Address) (size : Int) : Areas :=
  ⟨ap, ⟨sp.b, sp.off + (size - 192)⟩, ⟨sp.b, sp.off + size⟩⟩

/-- Writable storage for all four fields, before initialization. -/
structure Available (ap : Address) (m : Mem) : Prop where
  fit : ap.fits 24
  write : Writable ap m
  last : Mem.valid_access m .Mint64 ap.b (ap.off + 16) .Writable

private theorem Available.after {ap : Address} {m m' : Mem} {b : Block}
    {c : MemoryChunk} {o : Int} {v : Val} (h : Available ap m)
    (hs : Mem.store c m b o v = some m') : Available ap m' :=
  ⟨h.fit, h.write.after hs, Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ h.last⟩

private theorem outside_store {ap : Address} {m m' : Mem} {c : MemoryChunk}
    {i : Int} {v : Val} (hs : Mem.store c m ap.b (ap.off + i) v = some m')
    (h1 : 0 ≤ i) (h2 : i + size_chunk c ≤ 24) :
    Mem.unchanged_on (ap.outside 24) m m' := by
  apply Mem.store_unchanged_on _ hs
  intro o hlo hhi
  simp [Address.outside]
  omega

private theorem initialized (a : Areas) (p : Position) (m : Mem)
    (h : Available a.ap m) :
    ∃ m₁ m₂ m₃ m₄,
      Mem.store .Mint32 m a.ap.b (a.ap.off + 0) (.Vint (gpOffset p)) = some m₁ ∧
      Mem.store .Mint32 m₁ a.ap.b (a.ap.off + 4) (.Vint (fpOffset p)) = some m₂ ∧
      Mem.store .Mint64 m₂ a.ap.b (a.ap.off + 8) (a.stack.ptr (p.words * 4)) = some m₃ ∧
      Mem.store .Mint64 m₃ a.ap.b (a.ap.off + 16) (a.save.ptr 0) = some m₄ ∧
      Updated a p m m₄ := by
  obtain ⟨m₁,h₁⟩ := Mem.valid_access_store _ _ _ _ (.Vint (gpOffset p)) h.write.1
  have h' := h.after h₁
  obtain ⟨m₂,h₂⟩ := Mem.valid_access_store _ _ _ _ (.Vint (fpOffset p)) h'.write.2.1
  have h'' := h'.after h₂
  obtain ⟨m₃,h₃⟩ := Mem.valid_access_store _ _ _ _ (a.stack.ptr (p.words * 4)) h''.write.2.2
  have h''' := h''.after h₃
  obtain ⟨m₄,h₄⟩ := Mem.valid_access_store _ _ _ _ (a.save.ptr 0) h'''.last
  have diff₂ := Mem.load_store_other _ _ _ _ _ _ h₂
  have diff₃ := Mem.load_store_other _ _ _ _ _ _ h₃
  have diff₄ := Mem.load_store_other _ _ _ _ _ _ h₄
  refine ⟨m₁,m₂,m₃,m₄,h₁,h₂,h₃,h₄,⟨h.fit,h'''.write.after h₄,?_,?_,?_,?_⟩,?_⟩
  · rw [diff₄ _ _ _ (by right; left; simp only [size_chunk]; omega),
        diff₃ _ _ _ (by right; left; simp only [size_chunk]; omega),
        diff₂ _ _ _ (by right; left; simp only [size_chunk]; omega)]
    exact Mem.load_store_same _ _ _ _ _ _ h₁
  · rw [diff₄ _ _ _ (by right; left; simp only [size_chunk]; omega),
        diff₃ _ _ _ (by right; left; simp only [size_chunk]; omega)]
    exact Mem.load_store_same _ _ _ _ _ _ h₂
  · rw [diff₄ _ _ _ (by right; left; simp only [size_chunk]; omega)]
    exact Mem.load_store_same _ _ _ _ _ _ h₃
  · exact Mem.load_store_same _ _ _ _ _ _ h₄
  · exact Mem.unchanged_on_trans (outside_store h₁ (by decide) (by decide))
      (Mem.unchanged_on_trans (outside_store h₂ (by decide) (by decide))
      (Mem.unchanged_on_trans (outside_store h₃ (by decide) (by decide))
        (outside_store h₄ (by decide) (by decide))))

private theorem ea (ge : Asm.genv) (r : regset) (base : Ireg) (off : Int) :
    eval_addrmode64 ge (linear_addr base off) r = plus (r (.IR base)) off := by
  change Val.addl _ (.Vlong (I64.add I64.zero (I64.repr off))) = _
  rw [I64.add_zero_l]; rfl

private theorem ea_field (ge : Asm.genv) (r : regset) (ap : Address) (off : Int)
    (hr : r (.IR .RDX) = ap.ptr 0) :
    eval_addrmode ge (linear_addr .RDX off) r = ap.ptr off := by
  change eval_addrmode64 ge (linear_addr .RDX off) r = _
  rw [ea, hr, Address.plus_ptr, Int.zero_add]

private def afterMov (r : regset) (x : Int32) : regset :=
  nextinstr_nf (nextinstr_nf (Pregmap.set (.IR .RAX) (.Vint x) r))

private def afterLea (r : regset) (x : Val) : regset :=
  nextinstr_nf (nextinstr (Pregmap.set (.IR .RAX) x r))

private theorem mov_store (ge : Asm.genv) (f : Asm.Function) (r : regset) (ap : Address)
    (m m' : Mem) (x : Int32) (off : Int) (tail : List Instruction)
    (hr : r (.IR .RDX) = ap.ptr 0)
    (hs : Mem.storev .Mint32 m (ap.ptr off) (.Vint x) = some m') :
    straight ge f (.Pmovl_ri .RAX x :: .Pmovl_mr (linear_addr .RDX off) .RAX :: tail) r m =
      straight ge f tail (afterMov r x) m' := by
  let rs := nextinstr_nf (Pregmap.set (.IR .RAX) (.Vint x) r)
  have hstore : exec_store ge .Mint32 m (linear_addr .RDX off) rs (.IR .RAX) [] =
      .Next (afterMov r x) m' := by
    unfold exec_store
    rw [ea_field ge rs ap off hr, show rs (.IR .RAX) = .Vint x by rfl, hs]
    rfl
  change (match exec_store ge .Mint32 m (linear_addr .RDX off) rs (.IR .RAX) [] with
    | .Stuck => Outcome.Stuck | .Next r' n => straight ge f tail r' n) = _
  rw [hstore]

private theorem lea_store (ge : Asm.genv) (f : Asm.Function) (r : regset) (ap : Address)
    (m m' : Mem) (x : Val) (disp off : Int) (tail : List Instruction)
    (hr : r (.IR .RDX) = ap.ptr 0)
    (hx : plus (r (.IR .RSP)) disp = x)
    (hs : Mem.storev .Mint64 m (ap.ptr off) x = some m') :
    straight ge f (.Pleaq .RAX (linear_addr .RSP disp) ::
      .Pmovq_mr (linear_addr .RDX off) .RAX :: tail) r m =
      straight ge f tail (afterLea r x) m' := by
  let rs := nextinstr (Pregmap.set (.IR .RAX) x r)
  have hstore : exec_store ge .Mint64 m (linear_addr .RDX off) rs (.IR .RAX) [] =
      .Next (afterLea r x) m' := by
    unfold exec_store
    rw [ea_field ge rs ap off hr, show rs (.IR .RAX) = x by rfl, hs]
    rfl
  have hmov : exec_instr ge f (.Pleaq .RAX (linear_addr .RSP disp)) r m =
      .Next rs m := by
    change Outcome.Next (nextinstr (Pregmap.set _ (eval_addrmode64 ge _ r) r)) m = _
    rw [ea, hx]
  rw [straight, hmov]
  change (match exec_store ge .Mint64 m (linear_addr .RDX off) rs (.IR .RAX) [] with
    | .Stuck => Outcome.Stuck | .Next r' n => straight ge f tail r' n) = _
  rw [hstore]

private theorem lea_overflow (ap sp : Address) (p : Position) (size : Int) :
    plus (sp.ptr 0) (overflowDisp p size) = (areas ap sp size).stack.ptr (p.words * 4) := by
  rw [Address.plus_ptr, Int.zero_add]
  simp only [Address.ptr, areas, overflowDisp, Int.add_assoc, POfs.repr, I64.repr,
    I64.add, BitVec.ofInt_add]
  rw [show BitVec.ofInt 64 (I64.unsigned _) = _ from I64.repr_unsigned _]

private theorem lea_save (ap sp : Address) (size : Int) :
    plus (sp.ptr 0) (saveDisp size) = (areas ap sp size).save.ptr 0 := by
  rw [Address.plus_ptr, Int.zero_add]
  simp only [Address.ptr, areas, saveDisp, Int.add_zero, POfs.repr, I64.repr,
    BitVec.ofInt_add]
  rw [show BitVec.ofInt 64 (I64.unsigned _) = _ from I64.repr_unsigned _]
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    I64.sub, BitVec.sub_eq_add_neg]

/-- Execute all eight instructions. A disjointness premise for argument
    storage is unnecessary here. Everything outside the cursor is preserved.
    Only RAX among integer registers is scratch. -/
theorem start_correct (ge : Asm.genv) (f : Asm.Function) (r : regset) (m : Mem)
    (ap sp : Address) (size : Int) (p : Position)
    (h : Available ap m) (ha : r (.IR .RDX) = ap.ptr 0) (hs : r (.IR .RSP) = sp.ptr 0) :
    ∃ r' m', straight ge f (startCode p size) r m = .Next r' m' ∧
      Updated (areas ap sp size) p m m' ∧
      (∀ i, i ≠ Ireg.RAX → r' (.IR i) = r (.IR i)) ∧
      (∀ i, r' (.FR i) = r (.FR i)) := by
  let a := areas ap sp size
  obtain ⟨m₁,m₂,m₃,m₄,h₁,h₂,h₃,h₄,hm⟩ := initialized a p m h
  have s₁ := (Address.store h.fit m .Mint32 0 (.Vint (gpOffset p))
    (by decide) (by decide)).trans h₁
  have s₂ := (Address.store h.fit m₁ .Mint32 4 (.Vint (fpOffset p))
    (by decide) (by decide)).trans h₂
  have s₃ := (Address.store h.fit m₂ .Mint64 8 (a.stack.ptr (p.words * 4))
    (by decide) (by decide)).trans h₃
  have s₄ := (Address.store h.fit m₃ .Mint64 16 (a.save.ptr 0)
    (by decide) (by decide)).trans h₄
  let r₁ := afterMov r (gpOffset p)
  let r₂ := afterMov r₁ (fpOffset p)
  let r₃ := afterLea r₂ (a.stack.ptr (p.words * 4))
  let r₄ := afterLea r₃ (a.save.ptr 0)
  refine ⟨r₄,m₄,?_,hm,?_,?_⟩
  · unfold startCode
    rw [mov_store ge f r ap _ _ _ _ _ ha s₁, mov_store ge f r₁ ap _ _ _ _ _ ha s₂,
        lea_store ge f r₂ ap _ _ _ (overflowDisp p size) _ _ ha
          (by change plus (r (.IR .RSP)) _ = _; rw [hs]; exact lea_overflow ap sp p size) s₃,
        lea_store ge f r₃ ap _ _ _ (saveDisp size) _ _ ha
          (by change plus (r (.IR .RSP)) _ = _; rw [hs]; exact lea_save ap sp size) s₄]
    rfl
  · intro i hi
    cases i
    · exact (hi rfl).elim
    all_goals rfl
  · intro i; rfl

/-- The code constructed by the actual Asmexpand emitter establishes the
    initial cursor at precisely the fixed-parameter boundary. -/
theorem expanded_start_correct (ge : Asm.genv) (s : Emitter) (r : regset) (m : Mem)
    (ap sp : Address) (p : Position)
    (hp : p = start.consume (proj_sig_args s.current_function.fn_sig))
    (hvar : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (h1 : offset_in_range (overflowDisp p s.current_function_stacksize) = true)
    (h2 : offset_in_range (saveDisp s.current_function_stacksize) = true)
    (h : Available ap m) (ha : r (.IR .RDX) = ap.ptr 0) (hs : r (.IR .RSP) = sp.ptr 0) :
    ∃ code r' m', (expand_builtin_va_start_elf64 .RDX).run s = .ok ((), { s with
      current_code := code.reverse ++ s.current_code }) ∧
      straight ge s.current_function code r m = .Next r' m' ∧
      p.Valid ∧ Updated (areas ap sp s.current_function_stacksize) p m m' ∧
      (∀ i, i ≠ Ireg.RAX → r' (.IR i) = r (.IR i)) ∧
      (∀ i, r' (.FR i) = r (.FR i)) := by
  obtain ⟨r',m',hr,hm,hi,hf⟩ := start_correct ge s.current_function r m ap sp
    s.current_function_stacksize p h ha hs
  exact ⟨startCode p s.current_function_stacksize,r',m',va_start s hvar p hp h1 h2,hr,
    hp.symm ▸ start_valid.consume _,hm,hi,hf⟩

end LCC.Runtime.X86.Vararg
