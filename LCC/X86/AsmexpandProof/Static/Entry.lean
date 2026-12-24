/-
  Calls, function entry and function exit in the expanded program, on the
  shared stack block.
-/
import LCC.X86.AsmexpandProof.Static.Registers
import LCC.X86.AsmexpandProof.Simulation

namespace LCC.AsmexpandProof.Static
open Asm Asmgen Asmgenproof Smallstep Ireg

attribute [local instance] origin

variable {F : Open.Meaning} {H : Raw.Marks} {ge : genv} {xf : Asm.Function} {fb : Block} {rs : regset} {k : code}
    {j : Meminj} {m tm : Mem} {bound stk : Block} {N q : Int}

theorem unsigned_small {a : Int} (lo : 0 ≤ a) (hi : a ≤ POfs.max_unsigned) : POfs.unsigned (POfs.repr a) = a :=
  I64.unsigned_repr a lo hi

theorem repr_add (a b : Int) : POfs.add (POfs.repr a) (POfs.repr b) = POfs.repr (a + b) := (POfs.repr_add a b).symm

theorem repr_sub (a b : Int) : POfs.sub (POfs.repr a) (POfs.repr b) = POfs.repr (a - b) := by
  rw [Int.sub_eq_add_neg]
  simp only [POfs.sub, POfs.repr, I64.sub, I64.repr, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem offset_at (b : Block) (a : Int) (o : Ptrofs) :
    Val.offset_ptr (.Vptr b (POfs.repr a)) o = .Vptr b (POfs.repr (a + POfs.unsigned o)) := by
  have h : POfs.repr (POfs.unsigned o) = o := I64.repr_unsigned o
  conv => lhs; rw [← h]
  simp only [Val.offset_ptr, repr_add]

theorem base_at (size : Int) (q : Int) : base (POfs.repr (q - 8)) size = POfs.repr (q - extent size) := by
  rw [base, repr_sub]
  exact congrArg _ (by unfold extent; omega)

theorem caller_at (q : Int) : caller (POfs.repr (q - 8)) = POfs.repr q := by
  rw [caller, repr_add]
  exact congrArg _ (by omega)

theorem storev_at (ch : MemoryChunk) (tm : Mem) (b : Block) (v : Val) {a : Int} (lo : 0 ≤ a)
    (hi : a + size_chunk ch ≤ POfs.max_unsigned) :
    Mem.storev ch tm (.Vptr b (POfs.repr a)) v = Mem.store ch tm b a v := by
  have pos := size_chunk_pos ch
  have top : I64.modulus = POfs.max_unsigned + 1 := rfl
  simp only [Mem.storev, unsigned_small lo (by omega)]
  rw [if_pos (by omega)]

theorem loadv_at (ch : MemoryChunk) (tm : Mem) (b : Block) {a : Int} (lo : 0 ≤ a)
    (hi : a + size_chunk ch ≤ POfs.max_unsigned) :
    Mem.loadv ch tm (.Vptr b (POfs.repr a)) = Mem.load ch tm b a := by
  have pos := size_chunk_pos ch
  have top : I64.modulus = POfs.max_unsigned + 1 := rfl
  simp only [Mem.loadv, unsigned_small lo (by omega)]
  rw [if_pos (by omega)]

theorem pointer_size : size_chunk Mptr = 8 := rfl

/-! ## Entry -/

private theorem undefined_bytes (j : Meminj) (n : Nat) (l : List Memval) (h : l.length = n) :
    ListForall2 (memval_inject j) (List.replicate n .Undef) l := by
  induction l generalizing n with
  | nil =>
    subst h
    exact .nil
  | cons a l ih =>
    subst h
    exact .cons (.undef _) (ih _ rfl)

/-- Entry of a function. The frame is taken from the free bytes below the
    stack pointer, on whose top is the return address. -/
theorem At.enter [Mode] {f : Mach.Function} {b : Block} {psp pra : Val} {m₁ m₂ m₃ : Mem}
    (loc : At H ge xf fb rs (.Pallocframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: k))
    (ok : frameOk f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs = true)
    (shared : Shared bound stk N j m tm) (small : N ≤ POfs.max_unsigned)
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr (q - 8))) (al : q % 16 = 0) (hi : q ≤ N)
    (room : extent f.fn_stacksize ≤ q) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x)
    (held : Holds tm stk (q - 8) pra) (same : Val.inject j pra pra)
    (alloc : Mem.alloc m 0 f.fn_stacksize = (m₁, b))
    (saveSP : Mach.store_stack m₁ (.Vptr b POfs.zero) Tptr f.fn_link_ofs psp = some m₂)
    (saveRA : Mach.store_stack m₂ (.Vptr b POfs.zero) Tptr f.fn_retaddr_ofs (saved f.fn_stacksize pra) = some m₃)
    (parent : Val.inject j psp (.Vptr stk (POfs.repr q))) :
    ∃ t tm' j' δ, Plus (Raw.Step F H) ge (.State rs tm) E0 (.State t tm') ∧ At H ge xf fb t k ∧
      t (.IR RSP) = .Vptr stk (POfs.repr δ) ∧ t (.IR RAX) = .Vptr stk (POfs.repr q) ∧
      (∀ r, data_preg r = true → r ≠ .IR RSP → r ≠ .IR RAX → t r = rs r) ∧
      Shared bound stk N j' m₃ tm' ∧ Frame stk j' m₃ tm' f b δ q pra ∧ Kept stk q j j' m m₃ tm tm' ∧
      ∀ x, 0 ≤ x → x < δ → Spare j' m₃ tm' stk x := by
  obtain ⟨s8, al8, _, hra, hlink⟩ := frameOk_spec ok
  have ext := extent_spec s8 al8
  have ladj : extent f.fn_stacksize = adjustment f.fn_stacksize + 8 := rfl
  have l0 : 0 ≤ POfs.unsigned f.fn_link_ofs := (I64.unsigned_range _).1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = q - extent f.fn_stacksize := ⟨_, rfl⟩
  obtain ⟨j', sh₁, incr, at_b, sp₁, less₁⟩ := shared.alloc alloc (δ := δ) (by omega) (by omega) small
    (fun x h₁ h₂ => free x (by omega) (by omega)) (by omega) (by omega)
  have own₁ : ∀ x, 0 ≤ x → x < f.fn_stacksize → Mem.perm m₁ b x .Cur .Freeable :=
    fun x h₁ h₂ => Mem.perm_alloc_2 _ _ _ _ _ alloc _ _ ⟨h₁, h₂⟩
  -- the back link
  obtain ⟨tm', s₂, sh₂, k₂⟩ := sh₁.store saveSP (Val.offset_ptr_inject _ _ _ f.fn_link_ofs (inject_base at_b))
    (val_inject_incr _ _ _ _ incr parent)
  have at_link := s₂
  rw [offset_at, show chunk_of_type Tptr = Mptr from rfl, storev_at _ _ _ _ (by omega) (by rw [pointer_size]; omega)] at at_link
  have held₂ : Holds tm' stk (q - 8) pra := held.keep fun i h₁ h₂ =>
    byteAt_store at_link (.inr (.inr (by have : size_chunk Mptr = 8 := rfl; omega)))
  -- the return address
  have at_ra := Mem.storev_store _ _ _ _ _ _ (show Mem.storev Mptr m₂ (.Vptr b (POfs.add POfs.zero f.fn_retaddr_ofs))
    (saved f.fn_stacksize pra) = some m₃ from saveRA)
  rw [show POfs.add POfs.zero f.fn_retaddr_ofs = f.fn_retaddr_ofs from I64.add_zero_l _] at at_ra
  obtain ⟨sh₃, k₃⟩ := sh₂.absorb at_ra at_b (by
    unfold saved
    have len : (encode_val Mptr pra).length = 8 := encode_val_length Mptr pra
    split
    · rw [len, show POfs.unsigned f.fn_retaddr_ofs + δ = q - 8 by omega, held₂]
      exact encode_val_inject _ _ _ _ (val_inject_incr _ _ _ _ incr same)
    · exact undefined_bytes j' 8 _ (Mem.getN_length _ _ _))
  have kept : ∀ lo, Kept stk lo j' j' m₁ m₃ tm tm' := fun lo =>
    (k₂ lo).trans (k₃ lo) (Int.le_refl _) (Int.le_refl _)
  have link_store : Mem.storev Mptr tm
      (.Vptr stk (POfs.add (base (POfs.repr (q - 8)) f.fn_stacksize) f.fn_link_ofs))
      (.Vptr stk (caller (POfs.repr (q - 8)))) = some tm' := by
    rw [base_at, caller_at, ← hδ]
    exact s₂
  obtain ⟨t, run, tsp, tax, other⟩ := enter_correct ge xf sp link_store
  obtain ⟨steps, next⟩ := loc.group (F := F) run rfl
  refine ⟨t, tm', j', δ, steps, next, ?_, ?_, other, sh₃, ?_, ?_, ?_⟩
  · rw [tsp, base_at, hδ]
  · rw [tax, caller_at]
  · refine ⟨at_b, by omega, by omega, by omega, ok, fun b₁ d x hj h₁ h₂ hp => ?_, fun odd => ⟨fun x h₁ h₂ => ?_, held₂⟩⟩
    · refine Classical.byContradiction fun ne => ?_
      have r := (kept 0).less b₁ d x hj (by omega) hp
      rcases sh₁.inj.mi_no_overlap b₁ stk d b stk δ x (x + d - δ) ne r.1 at_b r.2
        (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (own₁ (x + d - δ) (by omega) (by omega)) (by constructor))) with h | h
      · exact h rfl
      · omega
    · exact Kept.all kept x (sp₁ x (.inr (by omega)) (free x (by omega) h₂))
  · refine ⟨incr, fun x le hx => ?_, fun b' d x hj le hp => ?_⟩
    · exact (kept 0).spare x (by omega) (sp₁ x (.inr (by omega)) hx)
    · have r := (kept 0).less b' d x hj (by omega) hp
      exact less₁ b' d x r.1 (by omega) r.2
  · exact fun x h₁ h₂ => Kept.all kept x (sp₁ x (.inl h₂) (free x h₁ (by omega)))

/-! ## Exit -/

/-- The adjustment of the stack pointer at the end of a function. -/
theorem At.leave {f : Mach.Function} {δ : Int}
    (loc : At H ge xf fb rs (.Pfreeframe f.fn_stacksize f.fn_retaddr_ofs f.fn_link_ofs :: k))
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr δ)) (top : δ + extent f.fn_stacksize = q) :
    ∃ t, Plus (Raw.Step F H) ge (.State rs tm) E0 (.State t tm) ∧ At H ge xf fb t k ∧
      t (.IR RSP) = .Vptr stk (POfs.repr (q - 8)) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → t r = rs r := by
  have at_base : rs (.IR RSP) = .Vptr stk (base (POfs.repr (q - 8)) f.fn_stacksize) := by
    rw [sp, base_at, ← top, Int.add_sub_cancel]
  obtain ⟨t, run, tsp, other⟩ := leave_correct ge xf tm at_base
  obtain ⟨steps, next⟩ := loc.group (F := F) run rfl
  exact ⟨t, steps, next, tsp, other⟩

/-- `ret` goes to the return address and removes it from the stack. -/
theorem At.ret {v : Val} (loc : At H ge xf fb rs (.Pret :: k)) (sp : rs (.IR RSP) = .Vptr stk (POfs.repr (q - 8)))
    (load : Mem.loadv Mptr tm (.Vptr stk (POfs.repr (q - 8))) = some v) :
    ∃ t, Raw.Step F H ge (.State rs tm) E0 (.State t tm) ∧ t .PC = v ∧ t (.IR RSP) = .Vptr stk (POfs.repr q) ∧
      ∀ r, data_preg r = true → r ≠ .IR RSP → t r = rs r := by
  exact ⟨_, loc.step rfl (pop_correct sp load), rfl, congrArg _ (caller_at q), fun r hr hs =>
    (Pregmap.gso _ _ _ _ (data_diff hr rfl)).trans (Pregmap.gso _ _ _ _ hs)⟩

/-! ## Calls -/

/-- A call pushes the address of the next instruction. -/
theorem push_call [Mode] {dst : Val} {o : Ptrofs} (shared : Shared bound stk N j m tm) (small : N ≤ POfs.max_unsigned)
    (sp : rs (.IR RSP) = .Vptr stk (POfs.repr q)) (al : q % 8 = 0) (room : 8 ≤ q) (hi : q ≤ N)
    (pc : rs .PC = .Vptr fb o) (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    ∃ t tm', pushReturn dst rs tm = .Next t tm' ∧ t .PC = dst ∧ t (.IR RSP) = .Vptr stk (POfs.repr (q - 8)) ∧
      (∀ r, r ≠ .PC → r ≠ .IR RSP → t r = rs r) ∧ Shared bound stk N j m tm' ∧ Kept stk q j j m m tm tm' ∧
      (∀ x, Spare j m tm stk x → Spare j m tm' stk x) ∧
      Holds tm' stk (q - 8) (.Vptr fb (POfs.add o POfs.one)) := by
  obtain ⟨tm', s, sh, kept, keep, holds⟩ := shared.push (v := .Vptr fb (POfs.add o POfs.one)) free al room
  refine ⟨Pregmap.set .PC dst (Pregmap.set (.IR RSP) (.Vptr stk (POfs.repr (q - 8))) rs), tm', ?_, rfl, rfl,
    fun r h₁ h₂ => (Pregmap.gso _ _ _ _ h₁).trans (Pregmap.gso _ _ _ _ h₂), sh, kept, keep, holds⟩
  have e : Val.subl (.Vptr stk (POfs.repr q)) (.Vlong (I64.repr 8)) = .Vptr stk (POfs.repr (q - 8)) := by
    simp only [Val.subl, LCC.Archi.ptr64, if_true, POfs.of_int64_eq]
    exact congrArg _ (repr_sub q 8)
  simp only [pushReturn, sp, pc, e, Val.offset_ptr, storev_at Mptr tm stk _ (show 0 ≤ q - 8 by omega) (by rw [pointer_size]; omega), s]

theorem vectors_bound (ts : List Typ) (ir fr ofs : Int) (h : 0 ≤ fr ∧ fr ≤ 8) :
    0 ≤ (Asmexpand.next_arg_locations ir fr ofs ts).2.1 ∧ (Asmexpand.next_arg_locations ir fr ofs ts).2.1 ≤ 8 := by
  induction ts generalizing ir fr ofs with
  | nil => exact h
  | cons t ts ih =>
    cases t <;> simp only [Asmexpand.next_arg_locations] <;> split <;> exact ih _ _ _ (by omega)

/-- The program counter is at `i`, and `k` follows. -/
def Next (H : Raw.Marks) (ge : genv) (xf : Asm.Function) (fb : Block) (rs : regset) (i : Instruction) (k : code) : Prop :=
  Genv.find_funct_ptr ge fb = some (.Internal xf) ∧ list_length_z xf.fn_code ≤ POfs.max_unsigned ∧
    ∃ o, rs .PC = .Vptr fb o ∧ Here H fb xf o (i :: expandCode k) (false :: expandMarks k)

theorem Next.step {i : Instruction} {t : regset} {tm' : Mem} (h : Next H ge xf fb rs i k)
    (he : exec ge xf i rs tm = .Next t tm') : Raw.Step F H ge (.State rs tm) E0 (.State t tm') := by
  obtain ⟨hf, _, o, hp, ht⟩ := h
  exact ht.step hp hf he

/-- The bound on vector registers, in front of a call. Only RAX changes. -/
theorem At.fixup {i : Instruction} {sg : Signature} (loc : At H ge xf fb rs (i :: k))
    (shape : Static.group i = Static.fixup sg ++ [i]) (un : marksOf i = (Static.group i).map fun _ => false) :
    ∃ t, Star (Raw.Step F H) ge (.State rs tm) E0 (.State t tm) ∧ Next H ge xf fb t i k ∧
      (∀ r, data_preg r = true → (r ≠ .IR RAX ∨ Static.fixup sg = []) → t r = rs r) ∧
      (sg.sig_cc.cc_vararg.isSome = true → ∃ n : Fin 9, t (.IR RAX) = .Vint (I32.repr n)) := by
  obtain ⟨hf, len, o, hp, ht⟩ := loc
  rw [expandCode_cons, expandMarks_cons, un, shape, List.map_append, List.append_assoc, List.append_assoc] at ht
  by_cases vec : (sg.sig_cc.cc_vararg.isSome || sg.sig_cc.cc_unproto) = true
  · have form : Static.fixup sg = [.Pmovl_ri RAX (I32.repr (Asmexpand.next_arg_locations 0 0 0 (proj_sig_args sg)).2.1)] := by
      unfold Static.fixup
      rw [if_pos vec]
    rw [form] at ht
    have bound := vectors_bound (proj_sig_args sg) 0 0 0 (by omega)
    have run : Straight ge xf [.Pmovl_ri RAX (I32.repr (Asmexpand.next_arg_locations 0 0 0 (proj_sig_args sg)).2.1)]
        rs tm (nextinstr_nf (Pregmap.set (.IR RAX) (.Vint (I32.repr (Asmexpand.next_arg_locations 0 0 0
          (proj_sig_args sg)).2.1)) rs)) tm := .one rfl rfl
    obtain ⟨steps, after⟩ := Straight.raw_steps (F := F) run len hp hf ht
    refine ⟨_, plus_star _ steps, ⟨hf, len, after⟩, fun r hr h => ?_, fun _ => ⟨⟨(Asmexpand.next_arg_locations 0 0 0 (proj_sig_args sg)).2.1.toNat, by omega⟩, ?_⟩⟩
    · rcases h with h | h
      · rw [nextinstr_nf_inv1 hr]
        exact Pregmap.gso _ _ _ _ h
      · rw [form] at h
        cases h
    · change Val.Vint _ = _
      rw [Int.toNat_of_nonneg bound.1]
  · have form : Static.fixup sg = [] := by
      unfold Static.fixup
      rw [if_neg vec]
    rw [form] at ht
    refine ⟨rs, Star.refl _, ⟨hf, len, o, hp, ht⟩, fun _ _ _ => rfl, fun h => ?_⟩
    rw [h] at vec
    exact absurd rfl vec

end LCC.AsmexpandProof.Static
