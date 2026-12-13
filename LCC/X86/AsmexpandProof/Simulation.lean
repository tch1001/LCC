/-
  Local frame simulation, independent of execution fuel. The source uses a
  fresh block per frame and a virtual RA. Expanded code uses one pre-existing
  stack, with the return address already pushed by its caller.
-/
import LCC.X86.AsmexpandProof.Frame
import LCC.Backend.Stackingproof

namespace LCC.AsmexpandProof

open Asm Ireg

/-- Frame layout constraints for a non-variadic SysV function. -/
structure Layout (size : Int) (ra link : Ptrofs) : Prop where
  bounded : size ≤ I64.modulus
  ret : POfs.unsigned ra + 8 = size
  separate : POfs.unsigned link + 8 ≤ POfs.unsigned ra
  raAligned : 8 ∣ POfs.unsigned ra
  linkAligned : 8 ∣ POfs.unsigned link

/-- The source RA and target RA need not have the same instruction offset.
    The source link can be null at program entry. The target link is always
    the address just above the return slot. -/
structure FrameMatch (size : Int) (ra link : Ptrofs) (sb tb : Block) (entry : Ptrofs)
    (parent saved tsaved : Val) (rs trs : regset) (m tm : Mem) : Prop where
  sp : rs (.IR RSP) = .Vptr sb POfs.zero
  tsp : trs (.IR RSP) = .Vptr tb (base entry size)
  frame : Mem.range_perm m sb 0 size .Cur .Freeable
  prev : Mem.loadv Mptr m (.Vptr sb link) = some parent
  ret : Mem.loadv Mptr m (.Vptr sb ra) = some saved
  tprev : Mem.loadv Mptr tm (.Vptr tb (POfs.add (base entry size) link)) =
    some (.Vptr tb (caller entry))
  tret : Mem.loadv Mptr tm (.Vptr tb entry) = some tsaved

theorem load_ptr_store {m m' : Mem} {b : Block} {o : Ptrofs} {v : Val}
    (hs : Mem.storev Mptr m (.Vptr b o) v = some m')
    (ht : Val.load_result Mptr v = v) :
    Mem.loadv Mptr m' (.Vptr b o) = some v := by
  simp only [Mem.storev] at hs
  simp only [Mem.loadv]
  split at hs
  · rename_i hb
    rw [if_pos hb, Mem.load_store_same _ _ _ _ _ _ hs, ht]
  · contradiction

private theorem load_ptr_other {m m' : Mem} {b : Block} {o other : Ptrofs} {v : Val}
    (hs : Mem.storev Mptr m (.Vptr b o) v = some m')
    (hsep : POfs.unsigned o + 8 ≤ POfs.unsigned other ∨
      POfs.unsigned other + 8 ≤ POfs.unsigned o) :
    Mem.loadv Mptr m' (.Vptr b other) = Mem.loadv Mptr m (.Vptr b other) := by
  have hs' := Mem.storev_store _ _ _ _ _ _ hs
  simp only [Mem.loadv, Mem.load_store_other _ _ _ _ _ _ hs' Mptr b
    (POfs.unsigned other) (.inr hsep.symm)]

theorem valid_store_ptr {m : Mem} {b : Block} {o : Ptrofs} (v : Val)
    (hb : POfs.unsigned o + 8 ≤ I64.modulus)
    (hv : Mem.valid_access m Mptr b (POfs.unsigned o) .Writable) :
    ∃ m', Mem.storev Mptr m (.Vptr b o) v = some m' := by
  change POfs.unsigned o + size_chunk Mptr ≤ I64.modulus at hb
  simp only [Mem.storev, if_pos hb]
  exact Mem.valid_access_store _ _ _ _ _ hv

private theorem ptr_zero (b : Block) (o : Ptrofs) :
    Val.offset_ptr (.Vptr b POfs.zero) o = .Vptr b o := by
  change Val.Vptr b (I64.add I64.zero o) = _
  rw [I64.add_zero_l]

theorem fresh_source_frame (ge : genv) (f : Asm.Function)
    (rs : regset) (m : Mem) {size : Int} {ra link : Ptrofs}
    (hl : Layout size ra link)
    (hp : Val.load_result Mptr (rs (.IR RSP)) = rs (.IR RSP))
    (hr : Val.load_result Mptr (rs .RA) = rs .RA) :
    ∃ sb rs' m',
      exec_instr ge f (.Pallocframe size ra link) rs m = .Next rs' m' ∧
      rs' .PC = Val.offset_ptr (rs .PC) POfs.one ∧
      rs' (.IR RSP) = .Vptr sb POfs.zero ∧ rs' (.IR RAX) = rs (.IR RSP) ∧
      Mem.range_perm m' sb 0 size .Cur .Freeable ∧
      Mem.loadv Mptr m' (.Vptr sb link) = some (rs (.IR RSP)) ∧
      Mem.loadv Mptr m' (.Vptr sb ra) = some (rs .RA) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → r ≠ .IR RAX → rs' r = rs r := by
  rcases halloc : Mem.alloc m 0 size with ⟨sbMem, sb⟩
  have valid : ∀ o : Ptrofs, POfs.unsigned o + 8 ≤ size → 8 ∣ POfs.unsigned o →
      Mem.valid_access sbMem Mptr sb (POfs.unsigned o) .Writable := by
    intro o hb hal
    exact Mem.valid_access_implies _ _ _ _ _ _
      (Mem.valid_access_alloc_same _ _ _ _ _ halloc _ _ (I64.unsigned_range o).1 hb hal)
      (.perm_F_any _)
  have hb := hl.bounded
  have hs := hl.separate
  have he := hl.ret
  obtain ⟨m₂, h₂⟩ := valid_store_ptr (rs (.IR RSP)) (o := link)
    (by omega) (valid link (by omega) hl.linkAligned)
  have store₂ := Mem.storev_store _ _ _ _ _ _ h₂
  obtain ⟨m₃, h₃⟩ := valid_store_ptr (rs .RA) (o := ra) (by omega)
    (Mem.store_valid_access_1 _ _ _ _ _ _ store₂ _ _ _ _
      (valid ra (by omega) hl.raAligned))
  have store₃ := Mem.storev_store _ _ _ _ _ _ h₃
  have hstep := exec_allocframe_success size ra link rs m sbMem m₂ m₃ sb halloc
    (by rw [ptr_zero]; exact h₂) (by rw [ptr_zero]; exact h₃)
  refine ⟨sb, _, m₃, hstep, rfl, rfl, rfl, ?_, ?_, load_ptr_store h₃ hr, ?_⟩
  · intro o ho
    exact Mem.perm_store_1 _ _ _ _ _ _ store₃ _ _ _ _
      (Mem.perm_store_1 _ _ _ _ _ _ store₂ _ _ _ _
        (Mem.perm_alloc_2 _ _ _ _ _ halloc o .Cur ho))
  · rw [load_ptr_other h₃ (.inr hs)]
    exact load_ptr_store h₂ hp
  · intro r hd hsp hax
    rw [Asmgenproof.nextinstr_inv1 hd]
    simp [Pregmap.set, hsp, hax]

/-- Sufficient stack space, link alignment, and no overlap with the return
    slot follow from the layout and an aligned, non-wrapping call site. -/
theorem link_access {size : Int} {ra link entry : Ptrofs} {tb : Block} {tm : Mem}
    (hl : Layout size ra link)
    (hal : POfs.unsigned entry % 16 = 8)
    (hroom : adjustment size ≤ POfs.unsigned entry)
    (hperm : Mem.range_perm tm tb (POfs.unsigned entry - adjustment size)
      (POfs.unsigned entry) .Cur .Writable) :
    let addr := POfs.add (base entry size) link
    POfs.unsigned addr + 8 ≤ POfs.unsigned entry ∧
      Mem.valid_access tm Mptr tb (POfs.unsigned addr) .Writable := by
  have hl0 : 0 ≤ POfs.unsigned link := (I64.unsigned_range link).1
  have he : POfs.unsigned entry ≤ I64.max_unsigned := (I64.unsigned_range_2 entry).2
  have hs := hl.separate
  have hr := hl.ret
  have halloc := adjustment_spec (size := size) (by omega)
  have hlink := hl.linkAligned
  let addr := POfs.add (base entry size) link
  have heq : POfs.unsigned addr =
      POfs.unsigned entry - adjustment size + POfs.unsigned link := by
    have heq' : POfs.repr (POfs.unsigned entry - adjustment size + POfs.unsigned link) =
        addr := by
      change BitVec.ofInt 64 _ = entry - BitVec.ofInt 64 (adjustment size) + link
      rw [BitVec.ofInt_add, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        ← BitVec.sub_eq_add_neg]
      rw [show BitVec.ofInt 64 (POfs.unsigned entry) = entry from I64.repr_unsigned entry,
        show BitVec.ofInt 64 (POfs.unsigned link) = link from I64.repr_unsigned link]
    rw [← heq']
    exact I64.unsigned_repr _ (by omega) (by omega)
  change POfs.unsigned addr + 8 ≤ _ ∧ Mem.valid_access tm Mptr tb (POfs.unsigned addr) _
  rw [heq]
  refine ⟨by omega, ?_, ?_⟩
  · intro o ho
    change _ ≤ o ∧ o < _ + 8 at ho
    exact hperm o (by omega)
  · change (8 : Int) ∣ _
    omega

/-- The source frame and the four-instruction target frame hold the two
    corresponding links and return addresses. Neither store can fail under
    these hypotheses. The size need only be 8-aligned, so the return slots
    can differ by alignment padding. -/
theorem enter_simulation (ge tge : genv) (f tf : Asm.Function)
    (rs trs : regset) (m tm : Mem) {size : Int} {ra link entry : Ptrofs}
    {tb : Block} {tsaved : Val}
    (hl : Layout size ra link)
    (hp : Val.load_result Mptr (rs (.IR RSP)) = rs (.IR RSP))
    (hr : Val.load_result Mptr (rs .RA) = rs .RA)
    (hsp : trs (.IR RSP) = .Vptr tb entry)
    (hsaved : Mem.loadv Mptr tm (.Vptr tb entry) = some tsaved)
    (hal : POfs.unsigned entry % 16 = 8)
    (hroom : adjustment size ≤ POfs.unsigned entry)
    (hperm : Mem.range_perm tm tb (POfs.unsigned entry - adjustment size)
      (POfs.unsigned entry) .Cur .Writable) :
    ∃ sb rs' trs' m' tm',
      exec_instr ge f (.Pallocframe size ra link) rs m = .Next rs' m' ∧
      Straight tge tf (prologue size link) trs tm trs' tm' ∧
      FrameMatch size ra link sb tb entry (rs (.IR RSP)) (rs .RA) tsaved
        rs' trs' m' tm' ∧
      rs' (.IR RAX) = rs (.IR RSP) ∧ trs' (.IR RAX) = .Vptr tb (caller entry) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → r ≠ .IR RAX →
        rs' r = rs r ∧ trs' r = trs r := by
  obtain ⟨sb, rs', m', he, _, hsp', hax, free, prev, ret, hinv⟩ :=
    fresh_source_frame ge f rs m hl hp hr
  obtain ⟨hbound, hvalid⟩ := link_access hl hal hroom hperm
  have hmax : POfs.unsigned entry < I64.modulus := (I64.unsigned_range entry).2
  obtain ⟨tm', hs⟩ := valid_store_ptr (.Vptr tb (caller entry))
    (o := POfs.add (base entry size) link) (Int.le_trans hbound (Int.le_of_lt hmax)) hvalid
  obtain ⟨trs', ht, htsp, htax, htinv⟩ := enter_correct tge tf hsp hs
  refine ⟨sb, rs', trs', m', tm', he, ht,
    ⟨hsp', htsp, free, prev, ret, load_ptr_store hs rfl, ?_⟩, hax, htax, ?_⟩
  · rw [load_ptr_other hs (.inl hbound)]
    exact hsaved
  · exact fun r hd h₁ h₂ => ⟨hinv r hd h₁ h₂, htinv r hd h₁ h₂⟩

/-- RET loads the return slot after ADD has restored the entry stack
    pointer. The adjusted pointer after the pop is the stored caller link. -/
theorem pop_correct {rs : regset} {m : Mem} {tb : Block} {entry : Ptrofs}
    {saved : Val} (hsp : rs (.IR RSP) = .Vptr tb entry)
    (hs : Mem.loadv Mptr m (.Vptr tb entry) = some saved) :
    popReturn rs m = .Next (Pregmap.set .PC saved
      (Pregmap.set (.IR RSP) (.Vptr tb (caller entry)) rs)) m := by
  simp only [popReturn, hsp, hs, Val.addl, Archi.ptr64, if_true, POfs.of_int64_eq]
  rfl

/-- The exit diagram can be used after any body reestablishing FrameMatch.
    The source deallocates its block and jumps through virtual RA. The
    target adds to RSP and pops the real return slot. -/
theorem leave_simulation (ge tge : genv) (f tf : Asm.Function)
    {size : Int} {ra link : Ptrofs} {sb tb : Block} {entry : Ptrofs}
    {parent saved tsaved : Val} {rs trs : regset} {m tm : Mem}
    (h : FrameMatch size ra link sb tb entry parent saved tsaved rs trs m tm) :
    ∃ rs₁ trs₁ rs₂ trs₂ m',
      exec_instr ge f (.Pfreeframe size ra link) rs m = .Next rs₁ m' ∧
      Straight tge tf (epilogue size) trs tm trs₁ tm ∧
      exec_instr ge f .Pret rs₁ m' = .Next rs₂ m' ∧
      exec tge tf .Pret trs₁ tm = .Next trs₂ tm ∧
      rs₂ .PC = saved ∧ trs₂ .PC = tsaved ∧
      rs₂ (.IR RSP) = parent ∧ trs₂ (.IR RSP) = .Vptr tb (caller entry) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → rs₂ r = rs r ∧ trs₂ r = trs r := by
  obtain ⟨m', hf⟩ := Mem.range_perm_free m sb 0 size h.frame
  let rs₁ := nextinstr (Pregmap.set .RA saved (Pregmap.set (.IR RSP) parent rs))
  have hs : exec_instr ge f (.Pfreeframe size ra link) rs m = .Next rs₁ m' := by
    simp only [exec_instr, h.sp, ptr_zero, h.ret, h.prev, hf]
    rfl
  obtain ⟨trs₁, ht, htsp, hi⟩ := leave_correct tge tf tm h.tsp
  let rs₂ := Pregmap.set .PC saved rs₁
  let trs₂ := Pregmap.set .PC tsaved (Pregmap.set (.IR RSP) (.Vptr tb (caller entry)) trs₁)
  refine ⟨rs₁, trs₁, rs₂, trs₂, m', hs, ht, rfl, pop_correct htsp h.tret,
    rfl, rfl, rfl, rfl, ?_⟩
  intro r hd hn
  have hpc := Asmgenproof.data_diff hd (r' := .PC) rfl
  have hra := Asmgenproof.data_diff hd (r' := .RA) rfl
  have hne : rs₁ r = rs r := by
    unfold rs₁
    rw [Asmgenproof.nextinstr_inv1 hd]
    simp [Pregmap.set, hn, hra]
  simp [rs₂, trs₂, Pregmap.set, hpc, hn, hne, hi r hd hn]

/-- A call places its return address at the entry SP used above. This lemma
    works for both direct and indirect calls, with the target already
    evaluated in the caller's register state. -/
theorem push_correct {rs : regset} {tm : Mem} {tb cb : Block}
    {entry pc : Ptrofs} (dst : Val)
    (hsp : rs (.IR RSP) = .Vptr tb (caller entry)) (hpc : rs .PC = .Vptr cb pc)
    (hb : POfs.unsigned entry + 8 ≤ I64.modulus)
    (hv : Mem.valid_access tm Mptr tb (POfs.unsigned entry) .Writable) :
    ∃ rs' tm', pushReturn dst rs tm = .Next rs' tm' ∧
      rs' .PC = dst ∧ rs' (.IR RSP) = .Vptr tb entry ∧
      Mem.loadv Mptr tm' (.Vptr tb entry) = some (.Vptr cb (POfs.add pc POfs.one)) ∧
      ∀ o, Mem.perm tm tb o .Cur .Writable → Mem.perm tm' tb o .Cur .Writable := by
  obtain ⟨tm', hs⟩ := valid_store_ptr (.Vptr cb (POfs.add pc POfs.one)) hb hv
  have he : POfs.sub (caller entry) (I64.repr 8) = entry := BitVec.add_sub_cancel ..
  refine ⟨Pregmap.set .PC dst (Pregmap.set (.IR RSP) (.Vptr tb entry) rs), tm',
    ?_, rfl, rfl, load_ptr_store hs rfl, ?_⟩
  · simp only [pushReturn, hsp, hpc, Val.subl, Val.offset_ptr, Archi.ptr64,
      if_true, POfs.of_int64_eq, he, hs]
  · exact fun o => Mem.perm_store_1 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ hs)
      tb o .Cur .Writable

/-- The verified stack-layout algorithm supplies the required offsets. -/
theorem layout_make_env (b : Bounds.bounds)
    (hb : (Stacklayout.make_env b).fe_size ≤ POfs.max_unsigned) :
    let fe := Stacklayout.make_env b
    Layout fe.fe_size (POfs.repr fe.fe_ofs_retaddr) (POfs.repr fe.fe_ofs_link) := by
  let arg := Stacklayout.fe_ofs_arg + 4 * b.bound_outgoing
  let link := LCC.align arg 8
  let save := Bounds.size_callee_save_area b (link + 8)
  let localOfs := LCC.align save 8
  let dataOfs := LCC.align (localOfs + 4 * b.bound_local) 8
  let ra := LCC.align (dataOfs + b.bound_stack_data) 8
  have harg : 0 ≤ arg := by
    have h := b.bound_outgoing_pos
    change 0 ≤ 0 + 4 * b.bound_outgoing
    omega
  have hlink : arg ≤ link := align_le _ _ (by decide)
  have hsave : link + 8 ≤ save := Bounds.size_callee_save_area_incr b _
  have hlocal : save ≤ localOfs := align_le _ _ (by decide)
  have hdata : localOfs + 4 * b.bound_local ≤ dataOfs := align_le _ _ (by decide)
  have hra : dataOfs + b.bound_stack_data ≤ ra := align_le _ _ (by decide)
  have hlo := b.bound_local_pos
  have hdo := b.bound_stack_data_pos
  change ra + 8 ≤ I64.max_unsigned at hb
  change Layout (ra + 8) (POfs.repr ra) (POfs.repr link)
  have hr : POfs.unsigned (POfs.repr ra) = ra :=
    I64.unsigned_repr ra (by omega) (by omega)
  have hl : POfs.unsigned (POfs.repr link) = link :=
    I64.unsigned_repr link (by omega) (by omega)
  constructor
  · exact Int.le_trans hb (show I64.max_unsigned ≤ I64.modulus by decide)
  · rw [hr]
  · rw [hr, hl]; omega
  · rw [hr]; exact align_divides _ _ (by decide)
  · rw [hl]; exact align_divides _ _ (by decide)

/-- The actual verified Linear → Mach → Asm pipeline starts every
    successfully translated function with a frame of this layout. -/
theorem generated_layout {lf : Linear.Function} {mf : Mach.Function} {f : Asm.Function}
    (hs : Stacking.transf_function lf = .ok mf)
    (hg : Asmgen.transf_function mf = .ok f) :
    Layout mf.fn_stacksize mf.fn_retaddr_ofs mf.fn_link_ofs ∧
    ∃ body, f.fn_code =
      .Pallocframe mf.fn_stacksize mf.fn_retaddr_ofs mf.fn_link_ofs :: body := by
  constructor
  · rw [Stackingproof.unfold_transf_function hs]
    exact layout_make_env _ (Stackingproof.size_no_overflow hs)
  · unfold Asmgen.transf_function at hg
    obtain ⟨tf, ht, htf⟩ := Res.bind_inversion hg
    unfold Asmgen.transl_function at ht
    obtain ⟨body, _, hbody⟩ := Res.bind_inversion ht
    split at htf <;> try contradiction
    cases htf
    cases hbody
    exact ⟨body, rfl⟩

end LCC.AsmexpandProof
