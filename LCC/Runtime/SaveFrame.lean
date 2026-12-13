/-
  Composition of the emitted variadic frame adjustment, nested helper
  call and store of the caller's original stack pointer.
-/
import LCC.Runtime.SaveCall

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

def chain (sz : Int) (link : Ptrofs) : List Instruction :=
  [.Pleaq .RAX (linear_addr .RSP (fullSize sz)),
   .Pmovq_mr (linear_addr .RSP (POfs.unsigned link)) .RAX]

/-- Run the emitted fragment with the resolved helper image. The
    three-instruction prefix contains CFI. The suffix is ordinary Asm. -/
def runFrame [InternStringOracle] (im : Image) (ge : Asm.genv) (f : Asm.Function)
    (r : regset) (m : Mem) : List Instruction → Outcome
  | i::j::k::.Pcall_s id sg::tail =>
    if id = intern_string "__compcert_va_saveregs" ∧ sg = va_saveregs_sig then
      match runSetup ge f r m [i,j,k] with
      | .Stuck => .Stuck
      | .Next rs m₁ =>
        match callSave im rs m₁ with
        | none => .Stuck
        | some (rs',m₂) => straight ge f tail rs' m₂
    else .Stuck
  | _ => .Stuck

private theorem frame_after [InternStringOracle] (im : Image) (ge : Asm.genv)
    (f : Asm.Function) (r rs rs' : regset) (m m' : Mem) (sz : Int) (link : Ptrofs)
    (hp : runSetup ge f r m (beforeSave sz) = .Next rs m)
    (hc : callSave im rs m = some (rs',m')) :
    runFrame im ge f r m (prologue sz link) = straight ge f (chain sz link) rs' m' := by
  simp only [prologue,beforeSave,List.cons_append,List.nil_append,runFrame,
    and_self, if_true] at *
  simp only [hp,hc]
  rfl

def linkAddress (sp : Address) (link : Ptrofs) : Address :=
  ⟨sp.b,sp.off + POfs.unsigned link⟩

def LinkFits (sz : Int) (link : Ptrofs) : Prop :=
  POfs.unsigned link + 8 ≤ sz - 8 ∧ POfs.unsigned link % 8 = 0

private theorem link_layout {sp : Address} {sz : Int} {m m₁ : Mem} {link : Ptrofs}
    (hd : DirectFrame sz) (hs : StackReady sp sz m) (hl : LinkFits sz link)
    (hu : Mem.unchanged_on (preserved sp sz) m m₁) :
    sp.fits (fullSize sz - 8) ∧ Apart (linkAddress sp link) 8 (saveAddress sp sz) 176 ∧
      Mem.valid_access m₁ .Mint64 sp.b (sp.off + POfs.unsigned link) .Writable := by
  have h₀ : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  have hbound := (save_bounds hd).2.1
  have hfit := hs.fit
  have ha := hs.aligned
  unfold Address.fits slotBelow at hfit
  dsimp only at hfit
  obtain ⟨hhi,hal⟩ := hl
  refine ⟨by unfold Address.fits; omega, .inr (.inl ?_), ⟨?_,?_⟩⟩
  · simp only [linkAddress,saveAddress]
    omega
  · intro i hi
    simp only [size_chunk] at hi
    apply Mem.perm_unchanged_on hu
    · simp only [preserved,Address.outside,slotBelow,saveAddress]
      exact ⟨.inr (.inr (by omega)),.inr (.inl (by omega))⟩
    · apply hs.writable
      unfold fullSize
      omega
  · change 8 ∣ sp.off + POfs.unsigned link
    omega

private theorem link_store {sp : Address} {sz : Int} {m m₁ : Mem} {link : Ptrofs}
    (hd : DirectFrame sz) (hs : StackReady sp sz m) (hl : LinkFits sz link)
    (hu : Mem.unchanged_on (preserved sp sz) m m₁) :
    ∃ m₂, Mem.storev .Mint64 m₁ (sp.ptr (POfs.unsigned link)) (sp.ptr (fullSize sz)) = some m₂ ∧
      Mem.loadv .Mint64 m₂ (sp.ptr (POfs.unsigned link)) = some (sp.ptr (fullSize sz)) ∧
      Mem.unchanged_on ((linkAddress sp link).outside 8) m₁ m₂ := by
  have h₀ : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  have hbound := (save_bounds hd).2.1
  have hhi := hl.1
  obtain ⟨hf,_,hv⟩ := link_layout hd hs hl hu
  obtain ⟨m₂,hm⟩ := Mem.valid_access_store _ _ _ _ (sp.ptr (fullSize sz)) hv
  have hsize : POfs.unsigned link + size_chunk .Mint64 ≤ fullSize sz - 8 := by
    simp only [size_chunk,fullSize]
    omega
  refine ⟨m₂,?_,?_,Mem.store_unchanged_on _ hm ?_⟩
  · rw [Address.store hf _ _ _ _ h₀ hsize]
    exact hm
  · rw [Address.load hf _ _ _ h₀ hsize]
    exact Mem.load_store_same _ _ _ _ _ _ hm
  · intro i hlo hhi
    simp only [size_chunk] at hhi
    simp [Address.outside,linkAddress]
    omega

private theorem rsp_addr (ge : Asm.genv) (r : regset) (sp : Address) (n : Int)
    (hr : r (.IR .RSP) = sp.ptr 0) :
    eval_addrmode64 ge (linear_addr .RSP n) r = sp.ptr n := by
  change Val.addl (r (.IR .RSP)) (.Vlong (I64.add I64.zero (I64.repr n))) = _
  rw [I64.add_zero_l,hr]
  change plus _ n = _
  rw [Address.plus_ptr,Int.zero_add]

private theorem run_chain (ge : Asm.genv) (f : Asm.Function) (r : regset) (m m' : Mem)
    (sp : Address) (sz : Int) (link : Ptrofs)
    (hrsp : r (.IR .RSP) = sp.ptr 0)
    (hm : Mem.storev .Mint64 m (sp.ptr (POfs.unsigned link)) (sp.ptr (fullSize sz)) = some m') :
    ∃ rs, straight ge f (chain sz link) r m = .Next rs m' ∧
      rs (.IR .RSP) = sp.ptr 0 ∧ rs (.IR .RAX) = sp.ptr (fullSize sz) := by
  let rs := nextinstr (Pregmap.set (.IR .RAX) (sp.ptr (fullSize sz)) r)
  have hlea : exec_instr ge f (.Pleaq .RAX (linear_addr .RSP (fullSize sz))) r m =
      .Next rs m := by
    change Outcome.Next (nextinstr (Pregmap.set _ (eval_addrmode64 ge _ r) r)) m = _
    rw [rsp_addr ge r sp _ hrsp]
  have hstore : exec_store ge .Mint64 m (linear_addr .RSP (POfs.unsigned link))
      rs (.IR .RAX) [] = .Next (nextinstr_nf rs) m' := by
    unfold exec_store
    have hea : eval_addrmode ge (linear_addr .RSP (POfs.unsigned link)) rs =
        sp.ptr (POfs.unsigned link) := rsp_addr ge rs sp _ hrsp
    rw [hea,show rs (.IR .RAX) = sp.ptr (fullSize sz) by rfl,hm]
    rfl
  refine ⟨nextinstr_nf rs,?_,hrsp,rfl⟩
  rw [chain,straight,hlea]
  change (match exec_store ge .Mint64 m (linear_addr .RSP (POfs.unsigned link))
      rs (.IR .RAX) [] with
    | .Stuck => Outcome.Stuck | .Next r' m' => Outcome.Next r' m') = _
  rw [hstore]

private theorem Slot.after_chain {t : Slot} {r : regset} {a l : Address} {m m' : Mem}
    (h : t.recorded a r m) (hp : t.placed) (hd : Apart l 8 a 176)
    (hu : Mem.unchanged_on (l.outside 8) m m') : t.recorded a r m' := by
  apply Mem.load_unchanged_on hu _ h
  intro i lo hi
  have hlo := hp.1
  have hhi := hp.2.1
  have hsize := t.size r
  exact hd.swap.out (by omega) (by omega)

/-- Complete direct prologue execution, from the incoming register map.
    The saved arguments agree with the original caller values after the
    final link store. RSP is the adjusted frame base and RAX reconstructs
    the caller's pre-CALL pointer in the target's modular arithmetic. -/
theorem prologue_correct [InternStringOracle] (s : Emitter) (im : Image) (ge : Asm.genv)
    (r : regset) (m : Mem) (sz : Int) (ra link : Ptrofs) (sp : Address)
    (count : Int) (b : Block) (pc : Ptrofs)
    (hv : s.current_function.fn_sig.sig_cc.cc_vararg.isSome = true)
    (hc : checkSave im = true) (hd : DirectFrame sz) (hl : LinkFits sz link)
    (hs : StackReady sp sz m) (hr : r (.IR .RSP) = sp.ptr (fullSize sz - 8))
    (hal : r (.IR .RAX) = .Vint (I32.repr count)) (hcount : 0 ≤ count ∧ count ≤ 8)
    (hpc : r .PC = .Vptr b pc) :
    ∃ code rs m',
      (expand_instruction (.Pallocframe sz ra link)).run s = .ok ((), { s with
        current_code := code.reverse ++ s.current_code
        current_function_stacksize := fullSize sz }) ∧
      runFrame im ge s.current_function r m code = .Next rs m' ∧
      rs (.IR .RSP) = sp.ptr 0 ∧ rs (.IR .RAX) = sp.ptr (fullSize sz) ∧
      Mem.loadv .Mint64 m' (sp.ptr (POfs.unsigned link)) = some (sp.ptr (fullSize sz)) ∧
      (∀ t ∈ slots (count != 0), t.recorded (saveAddress sp sz) r m') ∧
      Mem.unchanged_on (fun b i => preserved sp sz b i ∧
        (linkAddress sp link).outside 8 b i) m m' := by
  obtain ⟨rs,hsetup,hrsp,h10,hal',hpc',hregs⟩ := setup_correct ge s.current_function r m sz sp hr
  rw [hpc] at hpc'
  obtain ⟨rs',m₁,hcall,_,hrsp',_,hslots,hu⟩ := callSave_correct im rs m sz sp count b
    (POfs.add (POfs.add pc POfs.one) POfs.one) hc hd hs hrsp h10 (hal'.trans hal) hcount hpc'
  have hd' := (link_layout hd hs hl hu).2.1
  obtain ⟨m₂,hstore,hload,hu'⟩ := link_store hd hs hl hu
  obtain ⟨rs'',hex,hsp,hax⟩ := run_chain ge s.current_function rs' m₁ m₂ sp sz link hrsp' hstore
  refine ⟨prologue sz link,rs'',m₂,allocframe s sz ra link hd hv,
    (frame_after _ _ _ _ _ _ _ _ _ _ hsetup hcall).trans hex,hsp,hax,hload,?_,?_⟩
  · intro t ht
    have hv := Slot.same (hregs _ (slot_subset _ _ ht)) (hslots _ ht)
    exact Slot.after_chain hv ((slots_valid _).1 _ ht) hd' hu'
  · exact Mem.unchanged_on_trans
      (Mem.unchanged_on_implies _ _ _ _ hu (fun _ _ h _ => h.1))
      (Mem.unchanged_on_implies _ _ _ _ hu' (fun _ _ h _ => h.2))

end LCC.Runtime.X86.Vararg
