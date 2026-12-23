/- Activation records of ARM Stacking (backend/Stackingproof.v): the frame
   assertion, slot accesses, function entry and exit, and the call stack.
   One frame is a single assertion. Its footprint surrounds the area of
   the Cminor stack data, which belongs to the memory injection. -/
import LCC.ARM.StackingSlots
import LCC.ARM.Separation
import LCC.ARM.Lineartyping

namespace LCC.ARM.Stacking

open LCC.Separation LCC.ARM.Separation

variable {cfg : Config} {b : Bounds} {j j' : Meminj} {sp : Block} {ls ls' ls₀ ls₀' : Linear.locset}
  {rs rs' : Mach.regset} {parent ret : Val} {m m' m₁ m₂ : Mem} {P : Massert}
  {sl : Slot} {ofs : Int} {ty : Typ} {v tv : Val}

theorem chunk_bytes (t : Typ) : size_chunk (chunk_of_type t) = 4 * slot_typesize t := by
  cases t <;> rfl

/-! ## Contents of one frame -/

structure Frame (cfg : Config) (b : Bounds) (j : Meminj) (sp : Block) (ls ls₀ : Linear.locset)
    (parent ret : Val) (m : Mem) : Prop where
  size : (make_env b).fe_size ≤ I32.max_unsigned
  low : Mem.range_perm m sp 0 (make_env b).fe_stack_data .Cur .Freeable
  high : Mem.range_perm m sp ((make_env b).fe_stack_data + b.bound_stack_data)
    (make_env b).fe_size .Cur .Freeable
  cells : ∀ sl ofs ty, SlotOk b sl ofs ty →
    ∃ v, Memory.load cfg (chunk_of_type ty) m sp (position b sl ofs) = some v ∧
      Val.inject j (ls (.S sl ofs ty)) v
  link : Memory.load cfg (chunk_of_type Tptr) m sp (make_env b).fe_ofs_link = some parent
  ret : Memory.load cfg (chunk_of_type Tptr) m sp (make_env b).fe_ofs_retaddr = some ret
  saves : ∃ old : Mach.regset,
    Saved cfg m sp old b.used_callee_save (make_env b).fe_ofs_callee_save ∧
    ∀ r ∈ b.used_callee_save, Val.inject j (ls₀ (.R r)) (old r)

/-- Bytes of the target frame outside the injected stack data. -/
def around (b : Bounds) (sp : Block) (b' : Block) (o : Int) : Prop :=
  b' = sp ∧ (0 ≤ o ∧ o < (make_env b).fe_stack_data ∨
    (make_env b).fe_stack_data + b.bound_stack_data ≤ o ∧ o < (make_env b).fe_size)

/-- The order and the ends of the areas in a frame. -/
theorem areas (b : Bounds) :
    let f := make_env b
    0 ≤ f.fe_ofs_link ∧ f.fe_ofs_link + 4 = f.fe_ofs_retaddr ∧
    f.fe_ofs_retaddr + 4 ≤ f.fe_ofs_local ∧ f.fe_ofs_local ≤ f.fe_ofs_callee_save ∧
    f.fe_ofs_callee_save ≤ size_callee_save_area b f.fe_ofs_callee_save ∧
    size_callee_save_area b f.fe_ofs_callee_save ≤ f.fe_stack_data ∧
    f.fe_stack_data + b.bound_stack_data ≤ f.fe_size ∧ 0 ≤ b.bound_stack_data := by
  obtain ⟨a,_,c,d,e,g,h,i⟩ := frame_env_bounds b
  have := b.bound_local_pos
  exact ⟨a,c,d,by omega,g,h,i,b.bound_stack_data_pos⟩

theorem Saved.congr {old : Mach.regset} {regs : List Mreg} {p : Int}
    (h : ∀ c q, p ≤ q → q + size_chunk c ≤ size_callee_save_area_rec regs p →
      Memory.load cfg c m' sp q = Memory.load cfg c m sp q)
    (s : Saved cfg m sp old regs p) : Saved cfg m' sp old regs p := by
  induction regs generalizing p with
  | nil => trivial
  | cons r regs ih =>
    have pos := typesize_pos (mreg_type r)
    have le := align_le p _ pos
    have up := size_callee_save_area_rec_incr regs (align p (typesize (mreg_type r)) + typesize (mreg_type r))
    have sz : size_chunk (chunk_of_type (mreg_type r)) = typesize (mreg_type r) := by
      cases mreg_type r <;> rfl
    simp only [size_callee_save_area_rec] at h
    refine ⟨(h _ _ le (by omega)).trans s.1, ih (fun c q a z => h c q (by omega) z) s.2⟩

theorem SlotOk.below (h : SlotOk b sl ofs ty) :
    position b sl ofs + size_chunk (chunk_of_type ty) ≤ (make_env b).fe_stack_data := by
  obtain ⟨_,_,c⟩ := h.interval
  have := areas b
  dsimp only at this
  omega

theorem Frame.mono (h : Frame cfg b j sp ls ls₀ parent ret m)
    (perm : ∀ o, Mem.perm m sp o .Cur .Freeable → around b sp sp o → Mem.perm m' sp o .Cur .Freeable)
    (keep : ∀ c q, 0 ≤ q → q + size_chunk c ≤ (make_env b).fe_stack_data → 
      Memory.load cfg c m' sp q = Memory.load cfg c m sp q) :
    Frame cfg b j sp ls ls₀ parent ret m' := by
  have ar := areas b
  dsimp only at ar
  refine ⟨h.size,fun o i => perm o (h.low o i) ⟨rfl,.inl i⟩,fun o i => perm o (h.high o i) ⟨rfl,.inr i⟩,?_,?_,?_,?_⟩
  · intro sl ofs ty ok
    rw [keep _ _ ok.interval.1 ok.below]
    exact h.cells _ _ _ ok
  · rw [keep _ _ ar.1 (by change _ + 4 ≤ _; omega)]; exact h.link
  · rw [keep _ _ (by omega) (by change _ + 4 ≤ _; omega)]; exact h.ret
  · obtain ⟨old,s,i⟩ := h.saves
    exact ⟨old,s.congr (fun c q a z => keep c q (by omega) (by unfold size_callee_save_area at ar; omega)),i⟩

def frame (cfg : Config) (b : Bounds) (j : Meminj) (sp : Block) (ls ls₀ : Linear.locset)
    (parent ret : Val) : Massert where
  m_pred := Frame cfg b j sp ls ls₀ parent ret
  m_footprint := around b sp
  m_invar m m' h u := by
    apply h.mono
    · exact fun o p f => Mem.perm_unchanged_on u f p
    · intro c q lo hi
      have f : ∀ i, q ≤ i → i < q + size_chunk c → around b sp sp i :=
        fun i a z => ⟨rfl,.inl ⟨by omega,by omega⟩⟩
      have r : Mem.range_perm m sp q (q + size_chunk c) .Cur .Freeable :=
        fun i x => h.low i (by omega)
      have pos := size_chunk_pos c
      unfold Memory.load
      rw [Mem.loadbytes_unchanged_on_1 u (Mem.perm_valid_block _ _ _ _ _ (r q (by omega))) f]
  m_valid m b' o h f := by
    rw [f.1]
    exact f.2.elim (fun i => Mem.perm_valid_block _ _ _ _ _ (h.low o i))
      (fun i => Mem.perm_valid_block _ _ _ _ _ (h.high o i))

theorem frame_store {c : MemoryChunk} {q : Int} {j : Meminj} {ls ls₀ ls' ls₀' : Linear.locset}
    (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P) (st : Memory.store cfg c m sp q v = some m')
    (lo : 0 ≤ q) (hi : q + size_chunk c ≤ (make_env b).fe_stack_data)
    (f : Frame cfg b j' sp ls' ls₀' parent ret m') :
    m' ⊨ frame cfg b j' sp ls' ls₀' parent ret ** P := by
  refine ⟨f,?_,h.2.2⟩
  apply P.m_invar _ _ h.2.1
  exact Memory.store_unchanged_on st fun i a z g => h.2.2 sp i ⟨rfl,.inl ⟨by omega,by omega⟩⟩ g

theorem Frame.exten (h : Frame cfg b j sp ls ls₀ parent ret m)
    (up : ∀ v w, Val.inject j v w → Val.inject j' v w)
    (slots : ∀ sl ofs ty, sl ≠ .Incoming → ls' (.S sl ofs ty) = .Vundef ∨ ls' (.S sl ofs ty) = ls (.S sl ofs ty))
    (regs : ∀ r ∈ b.used_callee_save, ls₀' (.R r) = ls₀ (.R r)) :
    Frame cfg b j' sp ls' ls₀' parent ret m := by
  refine ⟨h.size,h.low,h.high,?_,h.link,h.ret,?_⟩
  · intro sl ofs ty ok
    obtain ⟨v,ld,i⟩ := h.cells _ _ _ ok
    refine ⟨v,ld,?_⟩
    rcases slots sl ofs ty (by rintro rfl; exact absurd ok.writable (by decide)) with e|e <;> rw [e]
    · exact .undef _
    · exact up _ _ i
  · obtain ⟨old,s,i⟩ := h.saves
    exact ⟨old,s,fun r hr => by rw [regs r hr]; exact up _ _ (i r hr)⟩

theorem frame_exten (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P)
    (up : ∀ v w, Val.inject j v w → Val.inject j' v w)
    (slots : ∀ sl ofs ty, sl ≠ .Incoming → ls' (.S sl ofs ty) = .Vundef ∨ ls' (.S sl ofs ty) = ls (.S sl ofs ty))
    (regs : ∀ r ∈ b.used_callee_save, ls₀' (.R r) = ls₀ (.R r)) :
    m ⊨ frame cfg b j' sp ls' ls₀' parent ret ** P :=
  ⟨h.1.exten up slots regs,h.2⟩

theorem at_zero (cfg : Config) (m : Mem) (sp : Block) (ty : Typ) {p : Int} (lo : 0 ≤ p)
    (hi : p ≤ I32.max_unsigned) :
    Mach.load_stack cfg m (.Vptr sp 0) ty (I32.repr p) = Memory.load cfg (chunk_of_type ty) m sp p := by
  change Memory.load cfg _ _ _ (I32.unsigned (I32.add I32.zero (I32.repr p))) = _
  rw [I32.add_zero_l,I32.unsigned_repr _ lo hi]

theorem store_at_zero (cfg : Config) (m : Mem) (sp : Block) (ty : Typ) (v : Val) {p : Int} (lo : 0 ≤ p)
    (hi : p ≤ I32.max_unsigned) :
    Mach.store_stack cfg m (.Vptr sp 0) ty (I32.repr p) v = Memory.store cfg (chunk_of_type ty) m sp p v := by
  change Memory.store cfg _ _ _ (I32.unsigned (I32.add I32.zero (I32.repr p))) _ = _
  rw [I32.add_zero_l,I32.unsigned_repr _ lo hi]

theorem Frame.get (h : Frame cfg b j sp ls ls₀ parent ret m) (ok : SlotOk b sl ofs ty) :
    ∃ v, Mach.load_stack cfg m (.Vptr sp 0) ty (I32.repr (position b sl ofs)) = some v ∧
      Val.inject j (ls (.S sl ofs ty)) v := by
  have := ok.interval
  have := size_chunk_pos (chunk_of_type ty)
  have := h.size
  rw [at_zero _ _ _ _ (by omega) (by omega)]
  exact h.cells _ _ _ ok

theorem Frame.get_link (h : Frame cfg b j sp ls ls₀ parent ret m) :
    Mach.load_stack cfg m (.Vptr sp 0) Tptr (I32.repr (make_env b).fe_ofs_link) = some parent := by
  have ar := areas b
  have := h.size
  dsimp only at ar
  rw [at_zero _ _ _ _ (by omega) (by omega)]
  exact h.link

theorem Frame.get_ret (h : Frame cfg b j sp ls ls₀ parent ret m) :
    Mach.load_stack cfg m (.Vptr sp 0) Tptr (I32.repr (make_env b).fe_ofs_retaddr) = some ret := by
  have ar := areas b
  have := h.size
  dsimp only at ar
  rw [at_zero _ _ _ _ (by omega) (by omega)]
  exact h.ret

/-- A store to a slot changes the frame like `Locmap.set`: overlapping
    slots of another shape become undefined. -/
theorem frame_set (h : m ⊨ frame cfg b j sp ls ls₀ parent ret ** P) (ok : SlotOk b sl ofs ty)
    (hv : Val.inject j v tv) :
    ∃ m', Mach.store_stack cfg m (.Vptr sp 0) ty (I32.repr (position b sl ofs)) tv = some m' ∧
      (m' ⊨ frame cfg b j sp (Locmap.set (.S sl ofs ty) v ls) ls₀ parent ret ** P) := by
  obtain ⟨lo,hi,where_⟩ := ok.interval
  have pos := size_chunk_pos (chunk_of_type ty)
  have big := h.1.size
  have low := ok.below
  have ar := areas b
  dsimp only at ar
  rw [store_at_zero _ _ _ _ _ lo (by omega)]
  obtain ⟨m',st⟩ := Memory.store_exists cfg (chunk_of_type ty) m sp (position b sl ofs) tv
    (fun x hx => Mem.perm_implies _ _ _ _ _ _ (h.1.low x (by omega)) (.perm_F_any _)) ok.alignment
  refine ⟨m',st,frame_store h st lo low ?_⟩
  have acc := Memory.store_access st
  have other : ∀ c q, q + size_chunk c ≤ position b sl ofs ∨
      position b sl ofs + size_chunk (chunk_of_type ty) ≤ q →
      Memory.load cfg c m' sp q = Memory.load cfg c m sp q := by
    intro c q d
    apply Memory.load_store_other st
    right
    intro x hx hy
    simp only [Intv.In] at hx hy
    omega
  have low' : Mem.range_perm m' sp 0 (make_env b).fe_stack_data .Cur .Freeable := fun o i => by
    have := h.1.low o i
    simpa only [Mem.perm,acc] using this
  refine ⟨h.1.size,low',fun o i => by
    have := h.1.high o i
    simpa only [Mem.perm,acc] using this,?_,?_,?_,?_⟩
  · intro s i t ht
    by_cases he : Loc.S sl ofs ty = .S s i t
    · cases he
      refine ⟨_,Memory.load_store_same st,?_⟩
      rw [Locmap.gss]
      exact hv.load_result _
    by_cases hd : Loc.diff (.S sl ofs ty) (.S s i t)
    · rw [Locmap.gso _ _ hd,Memory.load_store_other st _ _ _
        (.inr (Intv.disjoint_sym _ _ (ok.disjoint ht hd)))]
      exact h.1.cells _ _ _ ht
    · have := ht.interval
      have := ht.below
      obtain ⟨v,hv⟩ := Memory.load_exists cfg (chunk_of_type t) (m := m') (b := sp)
        (ofs := position b s i) (fun x hx => Mem.perm_implies _ _ _ _ _ _ (low' x (by omega)) (.perm_F_any _))
        ht.alignment
      exact ⟨v,hv,by simp only [Locmap.set,if_neg he,if_neg hd]; exact .undef _⟩
  · rw [other _ _ (by change _ + 4 ≤ _ ∨ _; omega)]; exact h.1.link
  · rw [other _ _ (by change _ + 4 ≤ _ ∨ _; omega)]; exact h.1.ret
  · obtain ⟨old,s,i⟩ := h.1.saves
    refine ⟨old,s.congr (fun c q a z => ?_),i⟩
    apply other
    omega

end LCC.ARM.Stacking
