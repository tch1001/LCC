/-
  Execute the stack push and return enclosing the decoded saveregs body.
  The caller and save area share a single physical Mem stack block.
-/
import LCC.Runtime.SavePrologue

namespace LCC.Runtime.X86.Vararg

open Asm Asmexpand Asmexpandaux

def slotBelow (sp : Address) : Address := ⟨sp.b,sp.off - 8⟩

/-- Aligned and writable from the nested CALL slot through the byte
    immediately below the enclosing return address. -/
structure StackReady (sp : Address) (sz : Int) (m : Mem) : Prop where
  fit : (slotBelow sp).fits (fullSize sz)
  aligned : sp.off % 16 = 0
  writable : Mem.range_perm m sp.b (sp.off - 8) (sp.off + (fullSize sz - 8)) .Cur .Writable

theorem stack_layout {sp : Address} {sz : Int} {m : Mem} (hd : DirectFrame sz)
    (h : StackReady sp sz m) :
    (slotBelow sp).fits 8 ∧ SaveArea (saveAddress sp sz) m ∧
    Apart (slotBelow sp) 8 (saveAddress sp sz) 176 ∧
    Mem.valid_access m .Mint64 sp.b (sp.off - 8) .Writable := by
  obtain ⟨hlo,_,hal,_⟩ := save_bounds hd
  have hf := h.fit
  have ha := h.aligned
  unfold Address.fits slotBelow fullSize at hf
  dsimp only at hf
  refine ⟨?_,⟨?_,?_,?_⟩,?_,⟨?_,?_⟩⟩
  · simp only [Address.fits,slotBelow]; omega
  · simp only [Address.fits,saveAddress]; omega
  · simp only [saveAddress]; omega
  · intro i hi
    simp only [saveAddress] at hi
    apply h.writable
    unfold fullSize
    omega
  · exact .inr (.inl (by simp only [slotBelow,saveAddress]; omega))
  · intro i hi
    apply h.writable
    unfold fullSize
    simp only [size_chunk] at hi
    omega
  · change 8 ∣ sp.off - 8
    omega

/-- Register state after the physical CALL. The helper image is already
    supplied, so the internal PC is absent from its scalar semantics. -/
def pushed (r : regset) : regset :=
  Pregmap.set (.IR .RSP) (Val.subl (r (.IR .RSP)) (.Vlong (I64.repr 8))) r

def popped (r : regset) (ra : Val) : regset
  | .PC => ra
  | .IR .RSP => plus (r (.IR .RSP)) 8
  | .CR _ => .Vundef
  | p => r p

def callSave (im : Image) (r : regset) (m : Mem) : Option (regset × Mem) := do
  let rs := pushed r
  let ra := Val.offset_ptr (r .PC) POfs.one
  let m₁ ← Mem.storev .Mint64 m (rs (.IR .RSP)) ra
  let m₂ ← runSave im rs m₁
  let ret ← Mem.loadv .Mint64 m₂ (rs (.IR .RSP))
  return (popped rs ret,m₂)

private theorem pushed_sp {sp : Address} {r : regset} (hr : r (.IR .RSP) = sp.ptr 0) :
    pushed r (.IR .RSP) = (slotBelow sp).ptr 0 := by
  change Val.subl (r (.IR .RSP)) _ = _
  rw [hr,minus_ptr]
  simp only [Address.ptr,slotBelow,Int.add_zero,Int.zero_add,Int.sub_eq_add_neg]

private theorem popped_sp {sp : Address} {r : regset} (hr : r (.IR .RSP) = sp.ptr 0)
    (ret : Val) : popped (pushed r) ret (.IR .RSP) = sp.ptr 0 := by
  change plus (pushed r (.IR .RSP)) 8 = _
  rw [pushed_sp hr,Address.plus_ptr]
  simp [Address.ptr,slotBelow]

private theorem store_return {sp : Address} {sz : Int} {m : Mem}
    (hd : DirectFrame sz) (h : StackReady sp sz m) (b : Block) (o : Ptrofs) :
    ∃ m₁, Mem.storev .Mint64 m ((slotBelow sp).ptr 0) (.Vptr b o) = some m₁ ∧
      Mem.loadv .Mint64 m₁ ((slotBelow sp).ptr 0) = some (.Vptr b o) ∧
      SaveArea (saveAddress sp sz) m₁ ∧
      Mem.unchanged_on ((slotBelow sp).outside 8) m m₁ := by
  obtain ⟨hf,hs,_,hv⟩ := stack_layout hd h
  obtain ⟨m₁,hm⟩ := Mem.valid_access_store _ _ _ _ (.Vptr b o) hv
  refine ⟨m₁,?_⟩
  rw [Address.store hf _ .Mint64 0 _ (by decide) (by decide),
      Address.load hf _ .Mint64 0 (by decide) (by decide)]
  simp only [slotBelow,Int.add_zero]
  refine ⟨hm,Mem.load_store_same _ _ _ _ _ _ hm,⟨hs.fit,hs.aligned,?_⟩,
    Mem.store_unchanged_on _ hm ?_⟩
  · intro i hi
    exact Mem.perm_store_1 _ _ _ _ _ _ hm _ _ _ _ (hs.writable i hi)
  · intro i hlo hhi
    simp only [size_chunk] at hhi
    simp [Address.outside]
    omega

private theorem call_after (im : Image) (r : regset) (m m₁ m₂ : Mem) (ra : Val)
    (hp : Mem.storev .Mint64 m (pushed r (.IR .RSP)) (Val.offset_ptr (r .PC) POfs.one) = some m₁)
    (he : runSave im (pushed r) m₁ = some m₂)
    (hr : Mem.loadv .Mint64 m₂ (pushed r (.IR .RSP)) = some ra) :
    callSave im r m = some (popped (pushed r) ra,m₂) := by
  simp only [callSave,hp,Option.bind_eq_bind,Option.bind_some,he,hr,Option.pure_def]

private theorem saved_return {a slot : Address} {m m' : Mem} {ra : Val}
    (hf : slot.fits 8) (hd : Apart slot 8 a 176) (hu : Mem.unchanged_on (a.outside 176) m m')
    (h : Mem.loadv .Mint64 m (slot.ptr 0) = some ra) :
    Mem.loadv .Mint64 m' (slot.ptr 0) = some ra := by
  rw [Address.load hf _ .Mint64 0 (by decide) (by decide)] at h ⊢
  apply Mem.load_unchanged_on hu _ h
  intro i lo hi
  simp only [size_chunk] at hi
  exact hd.out (by omega) (by omega)

theorem slot_subset (v : Bool) (t : Slot) (ht : t ∈ slots v) : t ∈ slots true := by
  cases v
  · exact List.mem_append_left _ ht
  · exact ht

theorem Slot.same {t : Slot} {r r' : regset} {m : Mem} {a : Address}
    (hr : r t.reg = r' t.reg) (h : t.recorded a r m) : t.recorded a r' m := by
  unfold recorded chunk at *
  rw [hr] at h
  exact h

private theorem pushed_slot (r : regset) : ∀ t ∈ slots true, pushed r t.reg = r t.reg := by
  simp only [slots,if_true,gpSlots,fpSlots,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  repeat' constructor

def preserved (sp : Address) (sz : Int) (b : Block) (i : Int) : Prop :=
  (slotBelow sp).outside 8 b i ∧ (saveAddress sp sz).outside 176 b i

theorem callSave_correct (im : Image) (r : regset) (m : Mem) (sz : Int) (sp : Address)
    (count : Int) (b : Block) (pc : Ptrofs)
    (hc : checkSave im = true) (hd : DirectFrame sz) (hs : StackReady sp sz m)
    (hrsp : r (.IR .RSP) = sp.ptr 0) (h10 : r (.IR .R10) = (saveAddress sp sz).ptr 0)
    (hal : r (.IR .RAX) = .Vint (I32.repr count)) (hcount : 0 ≤ count ∧ count ≤ 8)
    (hpc : r .PC = .Vptr b pc) :
    ∃ rs m', callSave im r m = some (rs,m') ∧
      rs .PC = .Vptr b (POfs.add pc POfs.one) ∧ rs (.IR .RSP) = sp.ptr 0 ∧
      SaveArea (saveAddress sp sz) m' ∧
      (∀ t ∈ slots (count != 0), t.recorded (saveAddress sp sz) r m') ∧
      Mem.unchanged_on (preserved sp sz) m m' := by
  obtain ⟨hf,_,hdisj,_⟩ := stack_layout hd hs
  obtain ⟨m₁,hpush,hload,hs₁,hu₁⟩ := store_return hd hs b (POfs.add pc POfs.one)
  obtain ⟨m₂,hex,hs₂,hslots,hu⟩ :=
    save_correct _ (pushed r) _ _ hs₁ h10 hal hcount
  have hu₂ := outside_saved hu
  have hload' := saved_return hf hdisj hu₂ hload
  have hcall := call_after im r m m₁ m₂ (.Vptr b (POfs.add pc POfs.one))
    (by rw [pushed_sp hrsp,hpc]; exact hpush)
    ((runSave_eq im (pushed r) m₁ hc).trans hex)
    (by rw [pushed_sp hrsp]; exact hload')
  refine ⟨_,m₂,hcall,rfl,popped_sp hrsp _,hs₂,?_,?_⟩
  · intro t ht
    exact Slot.same (pushed_slot r _ (slot_subset _ t ht)) (hslots t ht)
  · exact Mem.unchanged_on_trans
      (Mem.unchanged_on_implies _ _ _ _ hu₁ (fun _ _ h _ => h.1))
      (Mem.unchanged_on_implies _ _ _ _ hu₂ (fun _ _ h _ => h.2))

end LCC.Runtime.X86.Vararg
