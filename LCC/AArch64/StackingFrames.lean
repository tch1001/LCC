/- AArch64 save and restore, prologue and epilogue, and matching stacks.
   Specialization of backend/Stackingproof.v for both ABIs. -/
import LCC.AArch64.StackingSlots

namespace LCC.AArch64.Stackingproof
open Bounds Separation

variable [abi : ABI]

/-! ## Saving callee-save registers -/

section Operational

variable [ExternalCalls] [Mach.Origin]

/-- Correctness of the recursive callee-save store sequence. -/
theorem save_callee_save_rec_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (tge : Mach.genv) (j : Meminj) (cs : List Mach.Stackframe)
    (fb sp : Block) (ls : Locmap.t)
    (ls_temp_undef : ∀ ty r, r ∈ destroyed_by_setstack ty → ls (.R r) = .Vundef)
    (wt_ls : ∀ r, Val.has_type (ls (.R r)) (mreg_type r)) :
    ∀ (k : Mach.code) (l : List mreg) (pos : Int) (rs : Mach.regset)
      (m : Mem) (P : Massert),
      (∀ r, r ∈ l → is_callee_save r = true) →
      (sepconj (range sp pos (Stacklayout.size_callee_save_area_rec l pos)) P).m_pred m →
      agree_regs j ls rs →
      ∃ rs' m',
        Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
          (.State cs fb (.Vptr sp POfs.zero)
            (Stacking.save_callee_save_rec l pos k) rs m) E0
          (.State cs fb (.Vptr sp POfs.zero) k rs' m') ∧
        (sepconj (contains_callee_saves j sp pos l ls) P).m_pred m' ∧
        (∀ ofs kind perm, Mem.perm m sp ofs kind perm →
          Mem.perm m' sp ofs kind perm) ∧
        agree_regs j ls rs' := by
  intro k l
  induction l generalizing k with
  | nil =>
      intro pos rs m P _ hsep hagree
      refine ⟨rs, m, .refl _, ?_, ?_, hagree⟩
      · simp only [contains_callee_saves]
        exact (sep_pure True P m).2 ⟨trivial, sep_drop hsep⟩
      · intro _ _ _ hp
        exact hp
  | cons r l ih =>
      intro pos rs m P hcallee hsep hagree
      let ty := mreg_type r
      let sz := typesize ty
      let pos₁ := align pos sz
      have hsz : 0 < sz := typesize_pos ty
      have hrec : pos₁ + sz ≤
          Stacklayout.size_callee_save_area_rec l (pos₁ + sz) :=
        Stacklayout.size_callee_save_area_rec_incr l (pos₁ + sz)
      have hpos₁ : pos ≤ pos₁ := align_le pos sz hsz
      have halign : align_chunk (chunk_of_type ty) ∣ pos₁ := by
        have hchunksz : align_chunk (chunk_of_type ty) ∣ sz := by
          unfold sz
          rw [← size_type_chunk]
          exact align_size_chunk_divides (chunk_of_type ty)
        exact Int.dvd_trans hchunksz (align_divides pos sz hsz)
      have hdrop :
          (sepconj (range sp pos₁
            (Stacklayout.size_callee_save_area_rec l (pos₁ + sz))) P).m_pred m :=
        range_drop_left ⟨hpos₁, by omega⟩ hsep
      have hsplit := range_split (b := sp) (lo := pos₁)
        (mid := pos₁ + sz)
        (hi := Stacklayout.size_callee_save_area_rec l (pos₁ + sz))
        (P := P) ⟨by omega, hrec⟩ hdrop
      have hassoc :
          (sepconj (range sp pos₁ (pos₁ + size_chunk (chunk_of_type ty)))
            (sepconj
              (range sp (pos₁ + sz)
                (Stacklayout.size_callee_save_area_rec l (pos₁ + sz))) P)).m_pred m := by
        rw [size_type_chunk]
        exact m_pred_morph_imp
          (sep_assoc_imp₁ (range sp pos₁ (pos₁ + sz))
            (range sp (pos₁ + sz)
              (Stacklayout.size_callee_save_area_rec l (pos₁ + sz))) P) hsplit
      have hcontains := range_contains hassoc halign
      have hspec : Val.inject j (ls (.R r))
          (Val.load_result (chunk_of_type ty) (rs r)) :=
        load_result_inject j ty _ _ (hagree r) (wt_ls r)
      obtain ⟨m₁, hstore, hsep₁⟩ :=
        contains_set_stack (spec := fun v' => Val.inject j (ls (.R r)) v')
          (v := rs r) hcontains hspec
      let rs₁ := Mach.undef_regs (destroyed_by_setstack ty) rs
      have hagree₁ : agree_regs j ls rs₁ := by
        intro r₀
        unfold rs₁
        by_cases hmem : r₀ ∈ destroyed_by_setstack ty
        · rw [ls_temp_undef ty r₀ hmem]
          rw [Mach.undef_regs_same r₀ (destroyed_by_setstack ty) rs hmem]
          exact .val_inject_undef _
        · rw [Mach.undef_regs_other r₀ (destroyed_by_setstack ty) rs hmem]
          exact hagree r₀
      have hsepRec :
          (sepconj
            (range sp (pos₁ + sz)
              (Stacklayout.size_callee_save_area_rec l (pos₁ + sz)))
            (sepconj
              (contains (chunk_of_type ty) sp pos₁
                (fun v' => Val.inject j (ls (.R r)) v')) P)).m_pred m₁ :=
        (sep_swap _ _ P).1.1 m₁ hsep₁
      obtain ⟨rs₂, m₂, hexec, hsaved, hperms, hagree₂⟩ :=
        ih k (pos₁ + sz) rs₁ m₁
          (sepconj
            (contains (chunk_of_type ty) sp pos₁
              (fun v' => Val.inject j (ls (.R r)) v')) P)
          (fun r' hr' => hcallee r' (List.mem_cons_of_mem r hr'))
          hsepRec hagree₁
      have hstep : Mach.Step abi.kind return_address_offset tge
          (.State cs fb (.Vptr sp POfs.zero)
            (.Msetstack r (POfs.repr pos₁) ty ::
              Stacking.save_callee_save_rec l (pos₁ + sz) k) rs m) E0
          (.State cs fb (.Vptr sp POfs.zero)
            (Stacking.save_callee_save_rec l (pos₁ + sz) k) rs₁ m₁) :=
        .exec_Msetstack cs fb (.Vptr sp POfs.zero) r (POfs.repr pos₁) ty
          (Stacking.save_callee_save_rec l (pos₁ + sz) k) rs m m₁ rs₁
          hstore rfl
      refine ⟨rs₂, m₂, ?_, ?_, ?_, hagree₂⟩
      · exact Smallstep.Star.step hstep hexec rfl
      · simp only [contains_callee_saves]
        have hswap := (sep_swap
          (contains_callee_saves j sp (pos₁ + sz) l ls)
          (contains (chunk_of_type ty) sp pos₁
            (fun v' => Val.inject j (ls (.R r)) v')) P).1.1 m₂ hsaved
        exact m_pred_morph_imp
          (sep_assoc_imp₂
            (contains (chunk_of_type ty) sp pos₁
              (fun v' => Val.inject j (ls (.R r)) v'))
            (contains_callee_saves j sp (pos₁ + sz) l ls) P) hswap
      · intro ofs kind perm hp
        apply hperms
        have hstorev : Mem.storev (chunk_of_type ty) m
            (.Vptr sp (POfs.repr pos₁)) (rs r) = some m₁ := by
          unfold Mach.store_stack at hstore
          change Mem.storev (chunk_of_type ty) m
            (.Vptr sp (POfs.add POfs.zero (POfs.repr pos₁))) (rs r) =
              some m₁ at hstore
          rw [POfs.add_commut, POfs.add_zero] at hstore
          exact hstore
        have hraw := Mem.storev_store (chunk_of_type ty) sp
          (POfs.repr pos₁) (rs r) m m₁ hstorev
        exact Mem.perm_store_1 (chunk_of_type ty) m sp
          (POfs.unsigned (POfs.repr pos₁)) (rs r) m₁ hraw
          sp ofs kind perm hp

end Operational

/-! ## Simplification of loads and stores -/

omit abi in
/-- Replacing boolean loads by unsigned-byte loads only makes their result
more defined. -/
theorem simplify_load_correct (chunk : MemoryChunk) (m : Mem) (a v : Val)
    (hload : Mem.loadv chunk m a = some v) :
    ∃ v', Mem.loadv (Stacking.simplify_load chunk) m a = some v' ∧
      Val.lessdef v v' := by
  cases a with
  | Vundef => simp [Mem.loadv] at hload
  | Vint i => simp [Mem.loadv] at hload
  | Vlong i => simp [Mem.loadv] at hload
  | Vfloat f => simp [Mem.loadv] at hload
  | Vsingle f => simp [Mem.loadv] at hload
  | Vptr b ofs =>
      cases chunk with
      | Mbool =>
          simp only [Mem.loadv] at hload ⊢
          simp only [size_chunk, Stacking.simplify_load] at hload ⊢
          by_cases hbound : POfs.unsigned ofs + 1 ≤ I64.modulus
          · rw [if_pos hbound] at hload ⊢
            rw [Mem.load_bool_int8_unsigned] at hload
            cases hu : Mem.load .Mint8unsigned m b (POfs.unsigned ofs) with
            | none => simp [hu] at hload
            | some v' =>
                simp [hu] at hload
                subst v
                exact ⟨v', rfl, Val.norm_bool_is_lessdef v'⟩
          · rw [if_neg hbound] at hload
            contradiction
      | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned |
        Mint32 | Mint64 | Mfloat32 | Mfloat64 | Many32 | Many64 =>
          exact ⟨v, by simpa [Stacking.simplify_load] using hload,
            .lessdef_refl v⟩

omit abi in
/-- Store simplification preserves the resulting memory exactly. -/
theorem simplify_store_correct (chunk : MemoryChunk) (m : Mem) (a v : Val)
    (m' : Mem) (hstore : Mem.storev chunk m a v = some m') :
    Mem.storev (Stacking.simplify_store chunk) m a v = some m' := by
  cases a with
  | Vundef => simp [Mem.storev] at hstore
  | Vint i => simp [Mem.storev] at hstore
  | Vlong i => simp [Mem.storev] at hstore
  | Vfloat f => simp [Mem.storev] at hstore
  | Vsingle f => simp [Mem.storev] at hstore
  | Vptr b ofs =>
      simp only [Mem.storev] at hstore ⊢
      cases chunk with
      | Mbool =>
          simp only [size_chunk, Stacking.simplify_store] at hstore ⊢
          by_cases hbound : POfs.unsigned ofs + 1 ≤ I64.modulus
          · rw [if_pos hbound] at hstore ⊢
            rw [← Mem.store_bool_unsigned_8]
            exact hstore
          · rw [if_neg hbound] at hstore
            contradiction
      | Mint8signed =>
          simp only [size_chunk, Stacking.simplify_store] at hstore ⊢
          by_cases hbound : POfs.unsigned ofs + 1 ≤ I64.modulus
          · rw [if_pos hbound] at hstore ⊢
            rw [← Mem.store_signed_unsigned_8]
            exact hstore
          · rw [if_neg hbound] at hstore
            contradiction
      | Mint16signed =>
          simp only [size_chunk, Stacking.simplify_store] at hstore ⊢
          by_cases hbound : POfs.unsigned ofs + 2 ≤ I64.modulus
          · rw [if_pos hbound] at hstore ⊢
            rw [← Mem.store_signed_unsigned_16]
            exact hstore
          · rw [if_neg hbound] at hstore
            contradiction
      | Mint8unsigned | Mint16unsigned | Mint32 | Mint64 | Mfloat32 |
        Mfloat64 | Many32 | Many64 =>
          simpa [Stacking.simplify_store] using hstore

omit abi in
theorem simplify_load_destroyed (chunk : MemoryChunk) (addr : Addressing) :
    destroyed_by_load (Stacking.simplify_load chunk) addr =
      destroyed_by_load chunk addr := by
  cases chunk <;> rfl

omit abi in
theorem simplify_store_destroyed (chunk : MemoryChunk) (addr : Addressing) :
    destroyed_by_store (Stacking.simplify_store chunk) addr =
      destroyed_by_store chunk addr := by
  cases chunk <;> rfl

section Operational

variable [ExternalCalls] [Mach.Origin]

/-- Correctness of frame allocation, link/return-address stores, and the
callee-save prologue. -/
theorem function_prologue_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (ge : Linear.genv) (tge : Mach.genv)
    {f : Linear.Function} {tf : Mach.Function}
    (htrans : Stacking.transf_function f = .ok tf)
    {j : Meminj} {ls ls₀ ls₁ : Locmap.t} {rs rs₁ : Mach.regset}
    {m₁ m₁' m₂ : Mem} {sp : Block} {parent ra : Val}
    {cs : List Mach.Stackframe} {fb : Block} {k : Mach.code} {P : Massert}
    (hagregs : agree_regs j ls rs)
    (hagcallee : agree_callee_save ls ls₀)
    (hagargs : Lineartyping.agree_outgoing_arguments f.fn_sig ls ls₀)
    (htyregs : ∀ r, Val.has_type (ls (.R r)) (mreg_type r))
    (hls₁ : ls₁ = LTL.undef_regs destroyed_at_function_entry
      (LTL.call_regs ls))
    (hrs₁ : rs₁ = Mach.undef_regs destroyed_at_function_entry rs)
    (halloc : Mem.alloc m₁ 0 f.fn_stacksize = (m₂, sp))
    (htyparent : Val.has_type parent Tptr) (htyra : Val.has_type ra Tptr)
    (hsep : (sepconj (minjection j m₁)
      (sepconj (globalenv_inject ge j) P)).m_pred m₁') :
    ∃ j' rs' m₂' sp' m₃' m₄' m₅',
      Mem.alloc m₁' 0 tf.fn_stacksize = (m₂', sp') ∧
      Mach.store_stack m₂' (.Vptr sp' POfs.zero) Tptr tf.fn_link_ofs
        parent = some m₃' ∧
      Mach.store_stack m₃' (.Vptr sp' POfs.zero) Tptr tf.fn_retaddr_ofs
        ra = some m₄' ∧
      Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
        (.State cs fb (.Vptr sp' POfs.zero)
          (Stacking.save_callee_save
            (Stacklayout.make_env (Bounds.function_bounds f)) k) rs₁ m₄') E0
        (.State cs fb (.Vptr sp' POfs.zero) k rs' m₅') ∧
      agree_regs j' ls₁ rs' ∧
      agree_locs f ls₁ ls₀ ∧
      (sepconj (frame_contents f j' sp' ls₁ ls₀ parent ra)
        (sepconj (minjection j' m₂)
          (sepconj (globalenv_inject ge j') P))).m_pred m₅' ∧
      j' sp = some
        (sp', (Stacklayout.make_env (Bounds.function_bounds f)).fe_stack_data) ∧
      inject_incr j j' := by
  let b := Bounds.function_bounds f
  let fe := Stacklayout.make_env b
  have htf := unfold_transf_function htrans
  subst tf
  have hlayoutRange := Stacklayout.frame_env_range b
  have hlayoutAlign := Stacklayout.frame_env_aligned b
  have hstack0 : 0 ≤ fe.fe_stack_data := by
    simpa [fe] using hlayoutRange.1
  have hstackHi : fe.fe_stack_data + b.bound_stack_data ≤ fe.fe_size := by
    simpa [fe] using hlayoutRange.2
  have hargAlign : (8 : Int) ∣ Stacklayout.fe_ofs_arg := hlayoutAlign.1
  have hlocalAlign : (8 : Int) ∣ fe.fe_ofs_local := by
    simpa [fe] using hlayoutAlign.2.1
  have hstackAlign : (8 : Int) ∣ fe.fe_stack_data := by
    simpa [fe] using hlayoutAlign.2.2.1
  have hlinkAlign : align_chunk Mptr ∣ fe.fe_ofs_link := by
    simpa [fe] using hlayoutAlign.2.2.2.1
  have hretAlign : align_chunk Mptr ∣ fe.fe_ofs_retaddr := by
    simpa [fe] using hlayoutAlign.2.2.2.2.1
  cases halloc' : Mem.alloc m₁' 0 fe.fe_size with
  | mk m₂' sp' =>
    have hsize : 0 ≤ fe.fe_size ∧ fe.fe_size ≤ POfs.max_unsigned := by
      constructor
      · exact Int.le_trans hstack0 (Int.le_trans
          (by have := b.bound_stack_data_pos; omega) hstackHi)
      · simpa [fe] using size_no_overflow htrans
    have hhiEq : fe.fe_stack_data + max 0 f.fn_stacksize =
        fe.fe_stack_data + b.bound_stack_data := by
      simp [b, Bounds.function_bounds, Int.max_comm]
    obtain ⟨j', hallocSep, hincr, hsame⟩ :=
      alloc_parallel_rule_2 (ge := ge) hsep halloc halloc'
        hstackAlign rfl hhiEq.symm hsize hstack0 hstackHi
    let Q : Massert :=
      sepconj (range sp' 0 fe.fe_stack_data)
        (range sp' (fe.fe_stack_data + b.bound_stack_data) fe.fe_size)
    let R : Massert :=
      sepconj (minjection j' m₂) (sepconj (globalenv_inject ge j') P)
    have hQR : (sepconj Q R).m_pred m₂' := by
      apply m_pred_morph_imp
        (sep_assoc_imp₂ (range sp' 0 fe.fe_stack_data)
          (range sp' (fe.fe_stack_data + b.bound_stack_data) fe.fe_size) R)
      simpa [Q, R, fe, b] using hallocSep
    have hremember : (sepconj (mconj Q Q) R).m_pred m₂' :=
      mconj_intro hQR hQR
    have hdivided := Stacklayout.frame_env_separated b sp' m₂' R
      (by simpa [R, fe, b] using hallocSep)
    let localRange := range sp' fe.fe_ofs_local
      (fe.fe_ofs_local + 4 * b.bound_local)
    let outgoingRange := range sp' Stacklayout.fe_ofs_arg
      (Stacklayout.fe_ofs_arg + 4 * b.bound_outgoing)
    let linkRange := range sp' fe.fe_ofs_link
      (fe.fe_ofs_link + size_chunk Mptr)
    let retRange := range sp' fe.fe_ofs_retaddr
      (fe.fe_ofs_retaddr + size_chunk Mptr)
    let saveRange := range sp' fe.fe_ofs_callee_save
      (Stacklayout.size_callee_save_area b fe.fe_ofs_callee_save)
    have hlinkFront :
        (sepconj linkRange
          (sepconj outgoingRange
            (sepconj localRange
              (sepconj retRange (sepconj saveRange R))))).m_pred m₂' :=
      (sep_swap3 localRange outgoingRange linkRange
        (sepconj retRange (sepconj saveRange R))).1.1 m₂'
        (by simpa [localRange, outgoingRange, linkRange, retRange,
          saveRange, fe, b] using hdivided)
    have hlinkContains := range_contains hlinkFront hlinkAlign
    have hparentResult :
        (fun v' => v' = parent) (Val.load_result Mptr parent) := by
      simpa [chunk_of_Tptr] using Val.load_result_same parent Tptr htyparent
    obtain ⟨m₃', hstoreParent, hafterParent⟩ :=
      contains_set_stack (spec := fun v' => v' = parent)
        (spec₁ := fun _ => True) (v := parent) (ty := Tptr)
        (by simpa [chunk_of_Tptr, linkRange] using hlinkContains)
        (by simpa [chunk_of_Tptr] using hparentResult)
    let linkValue := hasvalue Mptr sp' fe.fe_ofs_link parent
    have hparentOrder :
        (sepconj localRange
          (sepconj outgoingRange
            (sepconj linkValue
              (sepconj retRange (sepconj saveRange R))))).m_pred m₃' :=
      (sep_swap3 linkValue outgoingRange localRange
        (sepconj retRange (sepconj saveRange R))).1.1 m₃'
        (by simpa [linkValue, linkRange, hasvalue, chunk_of_Tptr]
          using hafterParent)
    have hretFront :
        (sepconj retRange
          (sepconj outgoingRange
            (sepconj linkValue
              (sepconj localRange (sepconj saveRange R))))).m_pred m₃' :=
      (sep_swap4 localRange outgoingRange linkValue retRange
        (sepconj saveRange R)).1.1 m₃' hparentOrder
    have hretContains := range_contains hretFront hretAlign
    have hraResult : (fun v' => v' = ra) (Val.load_result Mptr ra) := by
      simpa [chunk_of_Tptr] using Val.load_result_same ra Tptr htyra
    obtain ⟨m₄', hstoreRa, hafterRa⟩ :=
      contains_set_stack (spec := fun v' => v' = ra)
        (spec₁ := fun _ => True) (v := ra) (ty := Tptr)
        (by simpa [chunk_of_Tptr, retRange] using hretContains)
        (by simpa [chunk_of_Tptr] using hraResult)
    let retValue := hasvalue Mptr sp' fe.fe_ofs_retaddr ra
    have hraOrder :
        (sepconj localRange
          (sepconj outgoingRange
            (sepconj linkValue
              (sepconj retValue (sepconj saveRange R))))).m_pred m₄' :=
      (sep_swap4 retValue outgoingRange linkValue localRange
        (sepconj saveRange R)).1.1 m₄'
        (by simpa [retValue, retRange, hasvalue, chunk_of_Tptr] using hafterRa)
    have hsaveFront :
        (sepconj saveRange
          (sepconj outgoingRange
            (sepconj linkValue
              (sepconj retValue (sepconj localRange R))))).m_pred m₄' :=
      (sep_swap5 localRange outgoingRange linkValue retValue saveRange R).1.1
        m₄' hraOrder
    let saveTail : Massert :=
      sepconj outgoingRange
        (sepconj linkValue (sepconj retValue (sepconj localRange R)))
    have htemp : ∀ ty r, r ∈ destroyed_by_setstack ty →
        ls₁ (.R r) = .Vundef := by
      intro ty r hr
      rw [hls₁]
      apply LTL_undef_regs_same
      exact destroyed_by_setstack_function_entry ty r hr
    have hty₁ : ∀ r, Val.has_type (ls₁ (.R r)) (mreg_type r) := by
      intro r
      rw [hls₁]
      apply undef_regs_type
      simpa [LTL.call_regs] using htyregs r
    have hagree₁ : agree_regs j' ls₁ rs₁ := by
      rw [hls₁, hrs₁]
      exact agree_regs_undef_regs destroyed_at_function_entry
        (agree_regs_call_regs (agree_regs_inject_incr hagregs hincr))
    obtain ⟨rs', m₅', hsaveExec₀, hafterSave₀, hsavePerm, hagregs'⟩ :=
      save_callee_save_rec_correct return_address_offset tge j' cs fb sp' ls₁
        htemp hty₁ k b.used_callee_save fe.fe_ofs_callee_save rs₁ m₄'
        saveTail b.used_callee_save_prop
        (by simpa [saveRange, saveTail, Stacklayout.size_callee_save_area, fe, b]
          using hsaveFront) hagree₁
    have hsavedEq : ∀ r, r ∈ b.used_callee_save →
        ls₀ (.R r) = ls₁ (.R r) := by
      intro r hr
      have hsave := b.used_callee_save_prop r hr
      have hnot : r ∉ destroyed_at_function_entry := by
        intro hmem
        exact (List.any_eq_false.mp destroyed_at_function_entry_caller_save
          r hmem) hsave
      rw [hls₁, LTL_undef_regs_others r destroyed_at_function_entry
        (LTL.call_regs ls) hnot]
      exact (hagcallee (.R r) hsave).symm
    have hafterSave :
        (sepconj
          (contains_callee_saves j' sp' fe.fe_ofs_callee_save
            b.used_callee_save ls₀) saveTail).m_pred m₅' :=
      (sepconj_morph_imp (contains_callee_saves_exten hsavedEq).1
        (massert_imp_refl saveTail)).1 m₅' hafterSave₀
    have hsaveExec :
        Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
          (.State cs fb (.Vptr sp' POfs.zero)
            (Stacking.save_callee_save fe k) rs₁ m₄') E0
          (.State cs fb (.Vptr sp' POfs.zero) k rs' m₅') := by
      simpa [Stacking.save_callee_save, Stacklayout.make_env, fe, b]
        using hsaveExec₀
    have hsavedOrder :
        (sepconj localRange
          (sepconj outgoingRange
            (sepconj linkValue
              (sepconj retValue
                (sepconj
                  (contains_callee_saves j' sp' fe.fe_ofs_callee_save
                    b.used_callee_save ls₀) R))))).m_pred m₅' :=
      (sep_swap5
        (contains_callee_saves j' sp' fe.fe_ofs_callee_save
          b.used_callee_save ls₀)
        outgoingRange linkValue retValue localRange R).1.1 m₅'
        (by simpa [saveTail, fe, b] using hafterSave)
    have hlocalInit := initial_locations (j := j') (sl := Slot.Local)
      (ls := ls₁) hsavedOrder hlocalAlign
      (fun ofs ty => by
        rw [hls₁, LTL_undef_regs_slot]
        rfl)
    let localContents := contains_locations j' sp' fe.fe_ofs_local
      b.bound_local .Local ls₁
    have houtFront :
        (sepconj outgoingRange
          (sepconj localContents
            (sepconj linkValue
              (sepconj retValue
                (sepconj
                  (contains_callee_saves j' sp' fe.fe_ofs_callee_save
                    b.used_callee_save ls₀) R))))).m_pred m₅' :=
      (sep_swap localContents outgoingRange
        (sepconj linkValue
          (sepconj retValue
            (sepconj
              (contains_callee_saves j' sp' fe.fe_ofs_callee_save
                b.used_callee_save ls₀) R)))).1.1 m₅'
        (by simpa [localContents, localRange, fe, b] using hlocalInit)
    have houtInit := initial_locations (j := j') (sl := Slot.Outgoing)
      (ls := ls₁) houtFront hargAlign
      (fun ofs ty => by
        rw [hls₁, LTL_undef_regs_slot]
        rfl)
    let outgoingContents := contains_locations j' sp'
      Stacklayout.fe_ofs_arg b.bound_outgoing .Outgoing ls₁
    have hframeOne :
        (sepconj (frame_contents_1 f j' sp' ls₁ ls₀ parent ra) R).m_pred m₅' := by
      have hordered := (sep_swap outgoingContents localContents
        (sepconj linkValue
          (sepconj retValue
            (sepconj
              (contains_callee_saves j' sp' fe.fe_ofs_callee_save
                b.used_callee_save ls₀) R)))).1.1 m₅'
        (by simpa [outgoingContents, outgoingRange, fe, b] using houtInit)
      let saveContents := contains_callee_saves j' sp'
        fe.fe_ofs_callee_save b.used_callee_save ls₀
      have hA :
          (sepconj localContents
            (sepconj outgoingContents
              (sepconj linkValue
                (sepconj (sepconj retValue saveContents) R)))).m_pred m₅' :=
        m_pred_morph_imp
          (sepconj_morph_imp (massert_imp_refl localContents)
            (sepconj_morph_imp (massert_imp_refl outgoingContents)
              (sepconj_morph_imp (massert_imp_refl linkValue)
                (sep_assoc_imp₂ retValue saveContents R))))
          (by simpa [saveContents, fe, b] using hordered)
      have hB :
          (sepconj localContents
            (sepconj outgoingContents
              (sepconj (sepconj linkValue (sepconj retValue saveContents)) R))).m_pred m₅' :=
        m_pred_morph_imp
          (sepconj_morph_imp (massert_imp_refl localContents)
            (sepconj_morph_imp (massert_imp_refl outgoingContents)
              (sep_assoc_imp₂ linkValue (sepconj retValue saveContents) R))) hA
      have hC :
          (sepconj localContents
            (sepconj
              (sepconj outgoingContents
                (sepconj linkValue (sepconj retValue saveContents))) R)).m_pred m₅' :=
        m_pred_morph_imp
          (sepconj_morph_imp (massert_imp_refl localContents)
            (sep_assoc_imp₂ outgoingContents
              (sepconj linkValue (sepconj retValue saveContents)) R)) hB
      have hD :
          (sepconj
            (sepconj localContents
              (sepconj outgoingContents
                (sepconj linkValue (sepconj retValue saveContents)))) R).m_pred m₅' :=
        m_pred_morph_imp
          (sep_assoc_imp₂ localContents
            (sepconj outgoingContents
              (sepconj linkValue (sepconj retValue saveContents))) R) hC
      simpa [frame_contents_1, localContents, outgoingContents,
        linkValue, retValue, saveContents, fe, b] using hD
    have rawParent : Mem.store (chunk_of_type Tptr) m₂' sp'
        (POfs.unsigned (POfs.repr fe.fe_ofs_link)) parent = some m₃' := by
      have hv : Mem.storev (chunk_of_type Tptr) m₂'
          (.Vptr sp' (POfs.repr fe.fe_ofs_link)) parent = some m₃' := by
        unfold Mach.store_stack at hstoreParent
        change Mem.storev (chunk_of_type Tptr) m₂'
          (.Vptr sp' (POfs.add POfs.zero (POfs.repr fe.fe_ofs_link)))
          parent = some m₃' at hstoreParent
        rw [POfs.add_commut, POfs.add_zero] at hstoreParent
        exact hstoreParent
      exact Mem.storev_store _ _ _ _ _ _ hv
    have rawRa : Mem.store (chunk_of_type Tptr) m₃' sp'
        (POfs.unsigned (POfs.repr fe.fe_ofs_retaddr)) ra = some m₄' := by
      have hv : Mem.storev (chunk_of_type Tptr) m₃'
          (.Vptr sp' (POfs.repr fe.fe_ofs_retaddr)) ra = some m₄' := by
        unfold Mach.store_stack at hstoreRa
        change Mem.storev (chunk_of_type Tptr) m₃'
          (.Vptr sp' (POfs.add POfs.zero (POfs.repr fe.fe_ofs_retaddr)))
          ra = some m₄' at hstoreRa
        rw [POfs.add_commut, POfs.add_zero] at hstoreRa
        exact hstoreRa
      exact Mem.storev_store _ _ _ _ _ _ hv
    have hpermAll : ∀ ofs kind perm, Mem.perm m₂' sp' ofs kind perm →
        Mem.perm m₅' sp' ofs kind perm := by
      intro ofs kind perm hp
      apply hsavePerm
      apply Mem.perm_store_1 _ _ _ _ _ _ rawRa
      apply Mem.perm_store_1 _ _ _ _ _ _ rawParent
      exact hp
    have hQ₂ : Q.m_pred m₂' := sep_proj1 (mconj_proj2 hremember)
    have hQ₅ : Q.m_pred m₅' := by
      apply sep_preserved hQ₂
      · intro hl
        exact range_preserved hl
          (fun i kind perm _ _ hp => hpermAll i kind perm hp)
      · intro hr
        exact range_preserved hr
          (fun i kind perm _ _ hp => hpermAll i kind perm hp)
    have hfinal := frame_mconj hremember hframeOne hQ₅
    have haglocs : agree_locs f ls₁ ls₀ := by
      constructor
      · intro r hnot
        have hsave : is_callee_save r = true := by
          cases hs : is_callee_save r with
          | false => exact (hnot (caller_save_reg_within_bounds f r hs)).elim
          | true => rfl
        have hnotentry : r ∉ destroyed_at_function_entry := by
          intro hr
          exact (List.any_eq_false.mp destroyed_at_function_entry_caller_save
            r hr) hsave
        rw [hls₁, LTL_undef_regs_others r destroyed_at_function_entry
          (LTL.call_regs ls) hnotentry]
        exact hagcallee (.R r) hsave
      · intro ofs ty hmem
        rw [hls₁, LTL_undef_regs_slot]
        exact hagargs ty ofs (incoming_slot_in_parameters ofs ty f.fn_sig hmem)
    refine ⟨j', rs', m₂', sp', m₃', m₄', m₅', ?_, hstoreParent,
      hstoreRa, ?_, ?_, haglocs, ?_, ?_, hincr⟩
    · rfl
    · simpa [hls₁, hrs₁, fe, b] using hsaveExec
    · simpa [hls₁] using hagregs'
    · simpa [frame_contents, Q, R, fe, b] using hfinal
    · simpa [fe, b] using hsame

end Operational

section Operational

variable [ExternalCalls] [Mach.Origin]

/-- Correctness of the complete callee-save sequence emitted at function
entry. -/
theorem save_callee_save_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (tge : Mach.genv) (f : Linear.Function) (j : Meminj)
    (ls ls₀ : Locmap.t) (rs : Mach.regset) (sp : Block)
    (cs : List Mach.Stackframe) (fb : Block) (k : Mach.code)
    (m : Mem) (P : Massert)
    (hsep : (sepconj
      (range sp
        (Stacklayout.make_env (Bounds.function_bounds f)).fe_ofs_callee_save
        (Stacklayout.size_callee_save_area (Bounds.function_bounds f)
          (Stacklayout.make_env
            (Bounds.function_bounds f)).fe_ofs_callee_save)) P).m_pred m)
    (hty : ∀ r, Val.has_type (ls (.R r)) (mreg_type r))
    (hcallee : agree_callee_save ls ls₀)
    (hagree : agree_regs j ls rs) :
    let ls₁ := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)
    let rs₁ := Mach.undef_regs destroyed_at_function_entry rs
    ∃ rs' m',
      Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
        (.State cs fb (.Vptr sp POfs.zero)
          (Stacking.save_callee_save
            (Stacklayout.make_env (Bounds.function_bounds f)) k) rs₁ m) E0
        (.State cs fb (.Vptr sp POfs.zero) k rs' m') ∧
      (sepconj
        (contains_callee_saves j sp
          (Stacklayout.make_env
            (Bounds.function_bounds f)).fe_ofs_callee_save
          (Bounds.function_bounds f).used_callee_save ls₀) P).m_pred m' ∧
      (∀ ofs kind perm, Mem.perm m sp ofs kind perm →
        Mem.perm m' sp ofs kind perm) ∧
      agree_regs j ls₁ rs' := by
  let b := Bounds.function_bounds f
  let fe := Stacklayout.make_env b
  let ls₁ := LTL.undef_regs destroyed_at_function_entry (LTL.call_regs ls)
  let rs₁ := Mach.undef_regs destroyed_at_function_entry rs
  have htemp : ∀ ty r, r ∈ destroyed_by_setstack ty →
      ls₁ (.R r) = .Vundef := by
    intro ty r hr
    unfold ls₁
    apply LTL_undef_regs_same
    exact destroyed_by_setstack_function_entry ty r hr
  have hty₁ : ∀ r, Val.has_type (ls₁ (.R r)) (mreg_type r) := by
    intro r
    unfold ls₁
    apply undef_regs_type
    simpa [LTL.call_regs] using hty r
  have hagree₁ : agree_regs j ls₁ rs₁ := by
    exact agree_regs_undef_regs destroyed_at_function_entry
      (agree_regs_call_regs hagree)
  have hused : ∀ r, r ∈ b.used_callee_save → is_callee_save r = true :=
    b.used_callee_save_prop
  obtain ⟨rs', m', hexec, hsaved, hperms, hagree'⟩ :=
    save_callee_save_rec_correct return_address_offset tge j cs fb sp ls₁
      htemp hty₁ k b.used_callee_save fe.fe_ofs_callee_save rs₁ m P
      hused (by simpa [Stacklayout.size_callee_save_area, b, fe] using hsep) hagree₁
  have heq : ∀ r, r ∈ b.used_callee_save → ls₀ (.R r) = ls₁ (.R r) := by
    intro r hr
    have hsave := b.used_callee_save_prop r hr
    have hnot : r ∉ destroyed_at_function_entry := by
      intro hmem
      have hn := List.any_eq_false.mp
        destroyed_at_function_entry_caller_save r hmem
      exact hn hsave
    unfold ls₁
    rw [LTL_undef_regs_others r destroyed_at_function_entry
      (LTL.call_regs ls) hnot]
    change ls₀ (.R r) = ls (.R r)
    exact (hcallee (.R r) hsave).symm
  have hsaved' :
      (sepconj
        (contains_callee_saves j sp fe.fe_ofs_callee_save
          b.used_callee_save ls₀) P).m_pred m' :=
    (sepconj_morph_imp (contains_callee_saves_exten heq).1
      (massert_imp_refl P)).1 m' hsaved
  exact ⟨rs', m', by simpa [Stacking.save_callee_save,
      Stacklayout.make_env, b, fe, ls₁, rs₁]
      using hexec,
    by simpa [b, fe] using hsaved', hperms,
    by simpa [ls₁] using hagree'⟩

end Operational

/-! ## Restoring callee-save registers -/

/-- Agreement required for registers outside the inferred used-register
set during the restore sequence. -/
def agree_unused (f : Linear.Function) (j : Meminj)
    (ls₀ : Locmap.t) (rs : Mach.regset) : Prop :=
  ∀ r, ¬Bounds.mreg_within_bounds (Bounds.function_bounds f) r →
    Val.inject j (ls₀ (.R r)) (rs r)

section Operational

variable [ExternalCalls] [Mach.Origin]

/-- Correctness of the recursive callee-save reload sequence. -/
theorem restore_callee_save_rec_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (tge : Mach.genv) (f : Linear.Function) (j : Meminj)
    (cs : List Mach.Stackframe) (fb sp : Block) (ls₀ : Locmap.t) (m : Mem) :
    ∀ (l : List mreg) (ofs : Int) (rs : Mach.regset) (k : Mach.code),
      (contains_callee_saves j sp ofs l ls₀).m_pred m →
      agree_unused f j ls₀ rs →
      (∀ r, r ∈ l →
        Bounds.mreg_within_bounds (Bounds.function_bounds f) r) →
      ∃ rs',
        Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
          (.State cs fb (.Vptr sp POfs.zero)
            (Stacking.restore_callee_save_rec l ofs k) rs m) E0
          (.State cs fb (.Vptr sp POfs.zero) k rs' m) ∧
        (∀ r, r ∈ l → Val.inject j (ls₀ (.R r)) (rs' r)) ∧
        (∀ r, r ∉ l → rs' r = rs r) ∧
        agree_unused f j ls₀ rs' := by
  intro l
  induction l with
  | nil =>
      intro ofs rs k _ hagree _
      refine ⟨rs, .refl _, ?_, ?_, hagree⟩
      · intro r hr
        simp at hr
      · intro r _
        rfl
  | cons r l ih =>
      intro ofs rs k hcontents hagree hwithin
      let ty := mreg_type r
      let sz := typesize ty
      let ofs₁ := align ofs sz
      have hfirst :
          (contains (chunk_of_type ty) sp ofs₁
            (fun v => Val.inject j (ls₀ (.R r)) v)).m_pred m := by
        simpa [contains_callee_saves, ty, sz, ofs₁] using sep_proj1 hcontents
      obtain ⟨v, hload, hinj⟩ := contains_get_stack hfirst
      have htail :
          (contains_callee_saves j sp (ofs₁ + sz) l ls₀).m_pred m := by
        simpa [contains_callee_saves, ty, sz, ofs₁] using sep_proj2 hcontents
      let rs₁ := Mach.Regmap.set r v rs
      have hagree₁ : agree_unused f j ls₀ rs₁ := by
        intro r₀ hnot
        have hrwithin := hwithin r (by simp)
        have hne : r₀ ≠ r := by
          intro heq
          subst r₀
          exact hnot hrwithin
        unfold rs₁
        change Val.inject j (ls₀ (.R r₀))
          (Mach.Regmap.get r₀ (Mach.Regmap.set r v rs))
        rw [Mach.Regmap.gso r₀ r v rs hne]
        exact hagree r₀ hnot
      obtain ⟨rs', hexec, hinList, houtside, hagree'⟩ :=
        ih (ofs₁ + sz) rs₁ k htail hagree₁
          (fun r' hr' => hwithin r' (List.mem_cons_of_mem r hr'))
      have hstep : Mach.Step abi.kind return_address_offset tge
          (.State cs fb (.Vptr sp POfs.zero)
            (.Mgetstack (POfs.repr ofs₁) ty r ::
              Stacking.restore_callee_save_rec l (ofs₁ + sz) k) rs m) E0
          (.State cs fb (.Vptr sp POfs.zero)
            (Stacking.restore_callee_save_rec l (ofs₁ + sz) k) rs₁ m) :=
        .exec_Mgetstack cs fb (.Vptr sp POfs.zero) (POfs.repr ofs₁) ty r
          (Stacking.restore_callee_save_rec l (ofs₁ + sz) k) rs m v hload
      refine ⟨rs', Smallstep.Star.step hstep hexec rfl, ?_, ?_, hagree'⟩
      · intro r₀ hmem
        by_cases htailmem : r₀ ∈ l
        · exact hinList r₀ htailmem
        · have heq : r₀ = r := by
            rcases List.mem_cons.mp hmem with heq | hmem'
            · exact heq
            · exact (htailmem hmem').elim
          subst r₀
          rw [houtside r htailmem]
          unfold rs₁
          change Val.inject j (ls₀ (.R r))
            (Mach.Regmap.get r (Mach.Regmap.set r v rs))
          rw [Mach.Regmap.gss]
          exact hinj
      · intro r₀ hnot
        have hnotTail : r₀ ∉ l := fun hr => hnot (by simp [hr])
        rw [houtside r₀ hnotTail]
        unfold rs₁
        change Mach.Regmap.get r₀ (Mach.Regmap.set r v rs) = rs r₀
        apply Mach.Regmap.gso
        intro heq
        subst r₀
        exact hnot (by simp)

/-- Correctness of the full callee-save reload sequence. -/
theorem restore_callee_save_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (tge : Mach.genv) (f : Linear.Function) {m : Mem} {j : Meminj}
    {sp : Block} {ls ls₀ : Locmap.t} {pa ra : Val} {P : Massert}
    {rs : Mach.regset} {k : Mach.code} {cs : List Mach.Stackframe} {fb : Block}
    (hframe : (sepconj (frame_contents f j sp ls ls₀ pa ra) P).m_pred m)
    (hunused : agree_unused f j ls₀ rs) :
    ∃ rs',
      Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
        (.State cs fb (.Vptr sp POfs.zero)
          (Stacking.restore_callee_save
            (Stacklayout.make_env (Bounds.function_bounds f)) k) rs m) E0
        (.State cs fb (.Vptr sp POfs.zero) k rs' m) ∧
      (∀ r, is_callee_save r = true →
        Val.inject j (ls₀ (.R r)) (rs' r)) ∧
      (∀ r, is_callee_save r = false → rs' r = rs r) := by
  let b := Bounds.function_bounds f
  let fe := Stacklayout.make_env b
  have hfc := sep_proj1 (mconj_proj1 hframe)
  simp only [frame_contents_1] at hfc
  have hsaves := sep_proj2 (sep_proj2 (sep_proj2 (sep_proj2 hfc)))
  obtain ⟨rs', hexec, hinList, houtside, _⟩ :=
    restore_callee_save_rec_correct return_address_offset tge f j cs fb sp
      ls₀ m b.used_callee_save fe.fe_ofs_callee_save rs k
      (by simpa [b, fe] using hsaves) hunused
      (fun r hr _ => hr)
  refine ⟨rs', ?_, ?_, ?_⟩
  · simpa [Stacking.restore_callee_save, Stacklayout.make_env, b, fe]
      using hexec
  · intro r hcallee
    by_cases hmem : r ∈ b.used_callee_save
    · exact hinList r hmem
    · rw [houtside r hmem]
      apply hunused r
      intro hwithin
      exact hmem (hwithin hcallee)
  · intro r hcaller
    apply houtside r
    intro hmem
    have := b.used_callee_save_prop r hmem
    rw [hcaller] at this
    contradiction

/-- Correctness of the full function epilogue: reload saved registers, read
the metadata, and free the translated frame in parallel. -/
theorem function_epilogue_correct
    (return_address_offset : Mach.Function → Mach.code → Ptrofs → Prop)
    (tge : Mach.genv) {f : Linear.Function} {tf : Mach.Function}
    (htrans : Stacking.transf_function f = .ok tf)
    {m' : Mem} {j : Meminj} {sp' : Block} {ls ls₀ : Locmap.t}
    {pa ra : Val} {P : Massert} {m : Mem} {rs : Mach.regset}
    {sp : Block} {m₁ : Mem} {k : Mach.code}
    {cs : List Mach.Stackframe} {fb : Block}
    (hsep : (sepconj (frame_contents f j sp' ls ls₀ pa ra)
      (sepconj (minjection j m) P)).m_pred m')
    (hagregs : agree_regs j ls rs) (haglocs : agree_locs f ls ls₀)
    (hinj : j sp = some
      (sp', (Stacklayout.make_env (Bounds.function_bounds f)).fe_stack_data))
    (hfree : Mem.free m sp 0 f.fn_stacksize = some m₁) :
    ∃ rs₁ m₁',
      Mach.load_stack m' (.Vptr sp' POfs.zero) Tptr tf.fn_link_ofs = some pa ∧
      Mach.load_stack m' (.Vptr sp' POfs.zero) Tptr tf.fn_retaddr_ofs = some ra ∧
      Mem.free m' sp' 0 tf.fn_stacksize = some m₁' ∧
      Smallstep.Star (Mach.Step abi.kind return_address_offset) tge
        (.State cs fb (.Vptr sp' POfs.zero)
          (Stacking.restore_callee_save
            (Stacklayout.make_env (Bounds.function_bounds f)) k) rs m') E0
        (.State cs fb (.Vptr sp' POfs.zero) k rs₁ m') ∧
      agree_regs j (LTL.return_regs ls₀ ls) rs₁ ∧
      agree_callee_save (LTL.return_regs ls₀ ls) ls₀ ∧
      (sepconj (minjection j m₁) P).m_pred m₁' := by
  let b := Bounds.function_bounds f
  let fe := Stacklayout.make_env b
  have htf := unfold_transf_function htrans
  subst tf
  have hrangesOuter := mconj_proj2 hsep
  have hfreeInput :
      (sepconj (range sp' 0 fe.fe_stack_data)
        (sepconj
          (range sp' (fe.fe_stack_data + b.bound_stack_data) fe.fe_size)
          (sepconj (minjection j m) P))).m_pred m' := by
    apply m_pred_morph_imp
      (sep_assoc_imp₁ (range sp' 0 fe.fe_stack_data)
        (range sp' (fe.fe_stack_data + b.bound_stack_data) fe.fe_size)
        (sepconj (minjection j m) P))
    simpa [frame_contents, b, fe] using hrangesOuter
  have hhiEq : fe.fe_stack_data + b.bound_stack_data =
      fe.fe_stack_data + max 0 f.fn_stacksize := by
    simp [b, Bounds.function_bounds, Int.max_comm]
  obtain ⟨m₁', hfree', hsep'⟩ :=
    free_parallel_rule hfreeInput hfree hinj rfl hhiEq
  have hunused : agree_unused f j ls₀ rs := by
    intro r hnot
    rw [← haglocs.agree_unused_reg r hnot]
    exact hagregs r
  obtain ⟨rs₁, hrestore, hcallee, hcaller⟩ :=
    restore_callee_save_correct return_address_offset tge f hsep hunused
  have hloadParent := frame_get_parent hsep
  have hloadRa := frame_get_retaddr hsep
  have hagregs' : agree_regs j (LTL.return_regs ls₀ ls) rs₁ := by
    intro r
    unfold LTL.return_regs
    by_cases hs : is_callee_save r = true
    · simp [hs]
      exact hcallee r hs
    · have hf : is_callee_save r = false := by
        cases h : is_callee_save r <;> simp_all
      simp [hf]
      rw [hcaller r hf]
      exact hagregs r
  have hagcallee' : agree_callee_save (LTL.return_regs ls₀ ls) ls₀ := by
    intro l hl
    cases l with
    | R r =>
        change is_callee_save r = true at hl
        unfold LTL.return_regs
        simp [hl]
    | S sl ofs ty =>
        change sl ≠ Slot.Outgoing at hl
        cases sl with
        | Local => rfl
        | Incoming => rfl
        | Outgoing => exact (hl rfl).elim
  refine ⟨rs₁, m₁', ?_, ?_, ?_, ?_, hagregs', hagcallee', hsep'⟩
  · simpa [fe, b] using hloadParent
  · simpa [fe, b] using hloadRa
  · simpa [fe, b] using hfree'
  · exact hrestore

end Operational

variable [Mach.Origin]

/-! ## Call-stack invariants -/

/-- The separating assertion describing all activation records represented by
the source and target call stacks. -/
def stack_contents (j : Meminj) :
    List Linear.Stackframe → List Mach.Stackframe → Massert
  | [], [] => pure True
  | .Stackframe f _ ls _ :: cs,
      .Stackframe _ (.Vptr sp' _) _ _ :: cs' =>
      sepconj
        (frame_contents f j sp' ls (Linear.parent_locset cs)
          (Mach.parent_sp cs') (Mach.parent_ra cs'))
        (stack_contents j cs cs')
  | _, _ => pure False

/-- The non-memory part of the correspondence between Linear and Mach call
stacks. -/
inductive match_stacks (tge : Mach.genv) (j : Meminj) :
    List Linear.Stackframe → List Mach.Stackframe → Signature → Prop where
  | empty (sg : Signature) (htail : tailcall_possible sg) :
      match_stacks tge j [] [] sg
  | cons (f : Linear.Function) (sp : Block) (ls : Locmap.t)
      (c : Linear.code) (cs : List Linear.Stackframe) (fb sp' : Block)
      (ra : Val) (c' : Mach.code) (cs' : List Mach.Stackframe)
      (sg : Signature) (trf : Mach.Function)
      (htail : c <:+ f.fn_code)
      (hfind : Genv.find_funct_ptr tge fb = some (.Internal trf))
      (htrans : Stacking.transf_function f = .ok trf)
      (hcode : Stacking.transl_code
        (Stacklayout.make_env (Bounds.function_bounds f)) c = c')
      (hinj : j sp = some
        (sp', (Stacklayout.make_env
          (Bounds.function_bounds f)).fe_stack_data))
      (htyRa : Val.has_type ra Tptr)
      (haglocs : agree_locs f ls (Linear.parent_locset cs))
      (hargs : ∀ ofs ty,
        Loc.S .Outgoing ofs ty ∈ regs_of_rpairs (loc_arguments abi.kind sg) →
        Bounds.slot_within_bounds (Bounds.function_bounds f)
          .Outgoing ofs ty)
      (hstack : match_stacks tge j cs cs' f.fn_sig) :
      match_stacks tge j
        (.Stackframe f (.Vptr sp POfs.zero) ls c :: cs)
        (.Stackframe fb (.Vptr sp' POfs.zero) ra c' :: cs') sg

/-- Stack-frame assertions are monotone when the memory injection grows. -/
theorem stack_contents_change_meminj {m : Mem} {j j' : Meminj}
    (hincr : inject_incr j j') :
    ∀ {cs cs' P},
      (sepconj (stack_contents j cs cs') P).m_pred m →
      (sepconj (stack_contents j' cs cs') P).m_pred m := by
  intro cs
  induction cs with
  | nil =>
      intro cs' P h
      cases cs' <;> exact h
  | cons frame cs ih =>
      intro cs' P h
      cases frame with
      | Stackframe f sp ls c =>
          cases cs' with
          | nil => exact h
          | cons frame' cs' =>
              cases frame' with
              | Stackframe fb tsp ra c' =>
                  cases tsp with
                  | Vptr sp' ofs =>
                      simp only [stack_contents] at h ⊢
                      have hassoc := m_pred_morph_imp
                        (sep_assoc_imp₁
                          (frame_contents f j sp' ls
                            (Linear.parent_locset cs)
                            (Mach.parent_sp cs') (Mach.parent_ra cs'))
                          (stack_contents j cs cs') P) h
                      have hframe := frame_contents_incr hassoc hincr
                      have hswap := (sep_swap
                        (frame_contents f j' sp' ls
                          (Linear.parent_locset cs)
                          (Mach.parent_sp cs') (Mach.parent_ra cs'))
                        (stack_contents j cs cs') P).1.1 m hframe
                      have htail := ih hswap
                      have hswap' := (sep_swap
                        (stack_contents j' cs cs')
                        (frame_contents f j' sp' ls
                          (Linear.parent_locset cs)
                          (Mach.parent_sp cs') (Mach.parent_ra cs')) P).1.1 m htail
                      exact m_pred_morph_imp
                        (sep_assoc_imp₂
                          (frame_contents f j' sp' ls
                            (Linear.parent_locset cs)
                            (Mach.parent_sp cs') (Mach.parent_ra cs'))
                          (stack_contents j' cs cs') P) hswap'
                  | _ => exact h

omit [Mach.Origin] in
/-- The non-memory call-stack relation is monotone under injection growth. -/
theorem match_stacks_change_meminj {tge : Mach.genv} {j j' : Meminj}
    (hincr : inject_incr j j') {cs cs' sg}
    (hstack : match_stacks tge j cs cs' sg) :
    match_stacks tge j' cs cs' sg := by
  induction hstack with
  | empty sg htail => exact .empty sg htail
  | cons f sp ls c cs fb sp' ra c' cs' sg trf htail hfind htrans
      hcode hinj htyRa haglocs hargs hstack ih =>
      exact .cons f sp ls c cs fb sp' ra c' cs' sg trf htail hfind
        htrans hcode (hincr sp sp' _ hinj) htyRa haglocs hargs ih

omit [Mach.Origin] in
/-- A matched stack can be viewed at any tail-call-compatible current
signature. -/
theorem match_stacks_change_sig {tge : Mach.genv} {sg₁ : Signature}
    {j : Meminj} {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks tge j cs cs' sg)
    (htail₁ : tailcall_possible sg₁) :
    match_stacks tge j cs cs' sg₁ := by
  cases hstack with
  | empty _ _ => exact .empty sg₁ htail₁
  | cons f sp ls c cs fb sp' ra c' cs' _ trf htail hfind htrans
      hcode hinj htyRa haglocs hargs hrest =>
      apply match_stacks.cons f sp ls c cs fb sp' ra c' cs' sg₁ trf
        htail hfind htrans hcode hinj htyRa haglocs
      · intro ofs ty hmem
        exact (htail₁ (.S .Outgoing ofs ty) hmem).elim
      · exact hrest

/-- The caller stack pointer carried by a matched target stack is pointer
typed. -/
theorem match_stacks_type_sp {tge : Mach.genv} {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks tge j cs cs' sg) :
    Val.has_type (Mach.parent_sp cs') Tptr := by
  cases hstack with
  | empty => exact Mach.Origin.sp_type
  | cons =>
      simp only [Mach.parent_sp]
      exact Val.Vptr_has_type _ _

omit [Mach.Origin] in
/-- The return address carried by a matched target stack is pointer typed. -/
theorem match_stacks_type_retaddr {tge : Mach.genv} {j : Meminj}
    {cs : List Linear.Stackframe} {cs' : List Mach.Stackframe}
    {sg : Signature} (hstack : match_stacks tge j cs cs' sg) :
    Val.has_type (Mach.parent_ra cs') Tptr := by
  cases hstack with
  | empty => exact Val.Vnullptr_has_type
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htyRa => exact htyRa

/-! ## Syntactic properties of the translation -/

omit [Mach.Origin] in
omit abi in
/-- Saving callee-save registers does not introduce labels. -/
theorem find_label_save_callee_save (lbl : Mach.label) :
    ∀ (l : List mreg) (ofs : Int) (k : Mach.code),
      Mach.find_label lbl (Stacking.save_callee_save_rec l ofs k) =
        Mach.find_label lbl k := by
  intro l
  induction l with
  | nil => intro ofs k; rfl
  | cons r l ih =>
      intro ofs k
      simp only [Stacking.save_callee_save_rec, Mach.find_label,
        Mach.is_label, Bool.false_eq_true, if_false]
      exact ih _ _

omit [Mach.Origin] in
omit abi in
/-- Restoring callee-save registers does not introduce labels. -/
theorem find_label_restore_callee_save (lbl : Mach.label) :
    ∀ (l : List mreg) (ofs : Int) (k : Mach.code),
      Mach.find_label lbl (Stacking.restore_callee_save_rec l ofs k) =
        Mach.find_label lbl k := by
  intro l
  induction l with
  | nil => intro ofs k; rfl
  | cons r l ih =>
      intro ofs k
      simp only [Stacking.restore_callee_save_rec, Mach.find_label,
        Mach.is_label, Bool.false_eq_true, if_false]
      exact ih _ _

omit [Mach.Origin] in
omit abi in
/-- One-step unfolding equation for translated code. -/
theorem transl_code_eq (fe : frame_env)
    (i : Linear.Instruction) (c : Linear.code) :
    Stacking.transl_code fe (i :: c) =
      Stacking.transl_instr fe i (Stacking.transl_code fe c) := by
  rfl

omit [Mach.Origin] in
omit abi in
/-- Label lookup commutes with translation of Linear code. -/
theorem find_label_transl_code (fe : frame_env)
    (lbl : Linear.label) : ∀ c,
    Mach.find_label lbl (Stacking.transl_code fe c) =
      Option.map (Stacking.transl_code fe) (Linear.find_label lbl c) := by
  intro c
  induction c with
  | nil => rfl
  | cons i c ih =>
      rw [transl_code_eq]
      cases i with
      | Lgetstack sl ofs ty dst =>
          cases sl <;> simp [Stacking.transl_instr, Mach.find_label,
            Mach.is_label, Linear.find_label, Linear.is_label, ih]
      | Lsetstack src sl ofs ty =>
          cases sl <;> simp [Stacking.transl_instr, Mach.find_label,
            Mach.is_label, Linear.find_label, Linear.is_label, ih]
      | Lop op args res =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lload chunk addr args dst =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lstore chunk addr args src =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lcall sig ros =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Ltailcall sig ros =>
          simp only [Stacking.transl_instr, Stacking.restore_callee_save]
          rw [find_label_restore_callee_save]
          simpa [Mach.find_label, Mach.is_label, Linear.find_label,
            Linear.is_label] using ih
      | Lbuiltin ef args res =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Llabel lbl' =>
          by_cases heq : lbl = lbl'
          · simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
              Linear.find_label, Linear.is_label, heq]
          · simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
              Linear.find_label, Linear.is_label, heq, ih]
      | Lgoto lbl' =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lcond cond args lbl' =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Ljumptable arg table =>
          simp [Stacking.transl_instr, Mach.find_label, Mach.is_label,
            Linear.find_label, Linear.is_label, ih]
      | Lreturn =>
          simp only [Stacking.transl_instr, Stacking.restore_callee_save]
          rw [find_label_restore_callee_save]
          simpa [Mach.find_label, Mach.is_label, Linear.find_label,
            Linear.is_label] using ih

omit [Mach.Origin] in
/-- A source label found in a successfully transformed function is found at
the corresponding translated continuation in the target function. -/
theorem transl_find_label {f : Linear.Function} {tf : Mach.Function}
    (lbl : Linear.label) (c : Linear.code)
    (htrans : Stacking.transf_function f = .ok tf)
    (hfind : Linear.find_label lbl f.fn_code = some c) :
    Mach.find_label lbl tf.fn_code = some
      (Stacking.transl_code
        (Stacklayout.make_env (Bounds.function_bounds f)) c) := by
  rw [unfold_transf_function htrans]
  simp only [Stacking.transl_body, Stacking.save_callee_save]
  rw [find_label_save_callee_save, find_label_transl_code, hfind]
  rfl

omit [Mach.Origin] in
omit abi in
/-- A continuation returned by source label lookup is a suffix of the source
code. -/
theorem find_label_tail {lbl : Linear.label} {c c' : Linear.code}
    (hfind : Linear.find_label lbl c = some c') : c' <:+ c := by
  induction c with
  | nil => simp [Linear.find_label] at hfind
  | cons i c ih =>
      simp only [Linear.find_label] at hfind
      cases hi : Linear.is_label lbl i with
      | true =>
          simp only [hi, if_true, Option.some.injEq] at hfind
          subst c'
          exact List.suffix_cons i c
      | false =>
          simp only [hi, Bool.false_eq_true, if_false] at hfind
          exact (ih hfind).trans (List.suffix_cons i c)

omit [Mach.Origin] in
omit abi in
/-- The continuation is a suffix of the callee-save save sequence. -/
theorem is_tail_save_callee_save :
    ∀ (l : List mreg) (ofs : Int) (k : Mach.code),
      k <:+ Stacking.save_callee_save_rec l ofs k := by
  intro l
  induction l with
  | nil => intro ofs k; exact ⟨[], rfl⟩
  | cons r l ih =>
      intro ofs k
      simp only [Stacking.save_callee_save_rec]
      exact (ih _ _).trans (List.suffix_cons _ _)

omit [Mach.Origin] in
omit abi in
/-- The continuation is a suffix of the callee-save restore sequence. -/
theorem is_tail_restore_callee_save :
    ∀ (l : List mreg) (ofs : Int) (k : Mach.code),
      k <:+ Stacking.restore_callee_save_rec l ofs k := by
  intro l
  induction l with
  | nil => intro ofs k; exact ⟨[], rfl⟩
  | cons r l ih =>
      intro ofs k
      simp only [Stacking.restore_callee_save_rec]
      exact (ih _ _).trans (List.suffix_cons _ _)

omit [Mach.Origin] in
omit abi in
/-- Translating one instruction only prepends instructions to its
continuation. -/
theorem is_tail_transl_instr (fe : frame_env)
    (i : Linear.Instruction) (k : Mach.code) :
    k <:+ Stacking.transl_instr fe i k := by
  cases i with
  | Lgetstack sl ofs ty dst =>
      cases sl <;> simp only [Stacking.transl_instr]
      all_goals first | exact List.suffix_cons _ _ | exact ⟨[], rfl⟩
  | Lsetstack src sl ofs ty =>
      cases sl <;> simp only [Stacking.transl_instr]
      all_goals first | exact List.suffix_cons _ _ | exact ⟨[], rfl⟩
  | Ltailcall sig ros =>
      simp only [Stacking.transl_instr, Stacking.restore_callee_save]
      exact (List.suffix_cons _ _).trans
        (is_tail_restore_callee_save _ _ _)
  | Lreturn =>
      simp only [Stacking.transl_instr, Stacking.restore_callee_save]
      exact (List.suffix_cons _ _).trans
        (is_tail_restore_callee_save _ _ _)
  | _ =>
      simp only [Stacking.transl_instr]
      exact List.suffix_cons _ _

omit [Mach.Origin] in
omit abi in
/-- Translation preserves the code-suffix relation. -/
theorem is_tail_transl_code (fe : frame_env)
    {c₁ c₂ : Linear.code} (htail : c₁ <:+ c₂) :
    Stacking.transl_code fe c₁ <:+ Stacking.transl_code fe c₂ := by
  rcases htail with ⟨pre, rfl⟩
  induction pre with
  | nil => exact ⟨[], rfl⟩
  | cons i pre ih =>
      rw [List.cons_append, transl_code_eq]
      exact ih.trans (is_tail_transl_instr fe i _)

omit [Mach.Origin] in
/-- A translated source suffix is a suffix of the complete transformed
function body. -/
theorem is_tail_transf_function {f : Linear.Function} {tf : Mach.Function}
    {c : Linear.code} (htrans : Stacking.transf_function f = .ok tf)
    (htail : c <:+ f.fn_code) :
    Stacking.transl_code
        (Stacklayout.make_env (Bounds.function_bounds f)) c <:+ tf.fn_code := by
  rw [unfold_transf_function htrans]
  simp only [Stacking.transl_body, Stacking.save_callee_save]
  exact (is_tail_transl_code _ htail).trans
    (is_tail_save_callee_save _ _ _)



end LCC.AArch64.Stackingproof
