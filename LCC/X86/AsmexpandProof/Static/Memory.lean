/-
  One memory block for the whole stack, as on AArch64. Before the expansion
  each frame is a block of its own; afterwards it is a range of the stack
  block. The bytes of the stack block that no live frame covers are spare:
  the target can write them, and the source can neither reach nor change them.
-/
import LCC.X86.AsmexpandProof.Write

namespace LCC.AsmexpandProof.Static
open Asm

/-- The proof covers three machines: that of `Raw.semantics`, that of
    `Heap.semantics`, in which `malloc` and `free` change the memory, and that
    of `Write.semantics`, in which other external functions write memory too. -/
class Mode where
  heap : Bool
  writes : Option Open.Change := none

variable [Mode]

/-- Bytes of the stack block that belong to no live frame. -/
def Spare (j : Meminj) (m tm : Mem) (stk : Block) (x : Int) : Prop :=
  Mem.perm tm stk x .Cur .Freeable ∧ loc_out_of_reach j m stk x

/-- Global blocks below `bound` stay where they are; the stack is the next block
    `stk`, of `size` bytes. Without `malloc` it is also the last one. -/
structure Shared (bound stk : Block) (size : Int) (j : Meminj) (m tm : Mem) : Prop where
  inj : Mem.inject j m tm
  globals : ∀ b, Pos.lt b bound → j b = some (b, 0)
  apart : ∀ b b' d, j b = some (b', d) → Pos.lt b' bound → b' = b
  next : Pos.le bound m.nextblock
  stack : stk = bound
  valid : Mem.valid_block tm stk
  last : Mode.heap = false → stk.succ = tm.nextblock
  range : ∀ x k p, Mem.perm tm stk x k p → 0 ≤ x ∧ x < size
  wide : ∀ b x k p, Mem.perm tm b x k p → x < POfs.max_unsigned

def byteAt (m : Mem) (b : Block) (x : Int) : Memval := ZMap.get x (PMap.get b m.mem_contents)

/-- From `lo` on, what is spare before is spare after and keeps its contents,
    and the source reaches no new bytes. -/
structure Kept (stk : Block) (lo : Int) (j j' : Meminj) (m m' tm tm' : Mem) : Prop where
  incr : inject_incr j j'
  spare : ∀ x, lo ≤ x → Spare j m tm stk x → Spare j' m' tm' stk x ∧ byteAt tm' stk x = byteAt tm stk x
  less : ∀ b d x, j' b = some (stk, d) → lo ≤ x + d → Mem.perm m' b x .Max .Nonempty →
    j b = some (stk, d) ∧ Mem.perm m b x .Max .Nonempty

variable {bound stk : Block} {size lo : Int} {j j' j'' : Meminj} {m m' m'' tm tm' tm'' : Mem}

omit [Mode] in
theorem Kept.refl : Kept stk lo j j m m tm tm :=
  ⟨inject_incr_refl _, fun _ _ h => ⟨h, rfl⟩, fun _ _ _ hj _ h => ⟨hj, h⟩⟩

omit [Mode] in
theorem Kept.trans {lo' : Int} (h : Kept stk lo j j' m m' tm tm') (h' : Kept stk lo' j' j'' m' m'' tm' tm'') {top : Int}
    (a : lo ≤ top) (b : lo' ≤ top) : Kept stk top j j'' m m'' tm tm'' where
  incr := fun x y d hj => h'.incr _ _ _ (h.incr _ _ _ hj)
  spare := fun x le hx =>
    have h₁ := h.spare x (by omega) hx
    have h₂ := h'.spare x (by omega) h₁.1
    ⟨h₂.1, h₂.2.trans h₁.2⟩
  less := fun x d y hj le hp =>
    have h₁ := h'.less x d y hj (by omega) hp
    h.less x d y h₁.1 (by omega) h₁.2

omit [Mode] in
theorem Kept.weaken {top : Int} (h : Kept stk lo j j' m m' tm tm') (le : lo ≤ top) : Kept stk top j j' m m' tm tm' :=
  ⟨h.incr, fun x l => h.spare x (by omega), fun b d x hj l => h.less b d x hj (by omega)⟩

omit [Mode] in
/-- Everything spare stays spare. -/
theorem Kept.all (h : ∀ lo, Kept stk lo j j' m m' tm tm') (x : Int) (hx : Spare j m tm stk x) :
    Spare j' m' tm' stk x := ((h x).spare x (Int.le_refl _) hx).1

/-! ## Eight bytes with a return address -/

/-- The eight bytes at `x` hold `v`. -/
def Holds (tm : Mem) (stk : Block) (x : Int) (v : Val) : Prop :=
  Mem.getN 8 x (PMap.get stk tm.mem_contents) = encode_val Mptr v

omit [Mode] in
theorem Holds.keep {x : Int} {v : Val} (h : Holds tm stk x v)
    (same : ∀ i, x ≤ i → i < x + 8 → byteAt tm' stk i = byteAt tm stk i) : Holds tm' stk x v :=
  (Mem.getN_exten _ _ _ _ fun i hi => same i hi.1 (by omega)).trans h

omit [Mode] in
theorem Holds.of_store {x : Int} {v : Val} (s : Mem.store Mptr tm stk x v = some tm') : Holds tm' stk x v := by
  unfold Holds
  rw [Mem.store_mem_contents _ _ _ _ _ _ s, PMap.gss]
  have : (encode_val Mptr v).length = 8 := encode_val_length Mptr v
  rw [← this]
  exact Mem.getN_setN_same _ _ _

omit [Mode] in
theorem Holds.load {x : Int} {v : Val} (h : Holds tm stk x v) (al : x % 8 = 0)
    (perm : ∀ i, x ≤ i → i < x + 8 → Mem.perm tm stk i .Cur .Readable) (ty : Val.has_type v Tptr) :
    Mem.load Mptr tm stk x = some v := by
  have access : Mem.valid_access tm Mptr stk x .Readable :=
    ⟨fun i hi => perm i hi.1 hi.2, Int.dvd_of_emod_eq_zero al⟩
  unfold Mem.load
  rw [if_pos access]
  have : decode_val Mptr (encode_val Mptr v) = Val.load_result Mptr v :=
    decode_encode_val_similar v Mptr Mptr _ rfl rfl (decode_encode_val_general v Mptr Mptr)
  refine congrArg some ((congrArg (decode_val Mptr) h).trans (this.trans ?_))
  cases v <;> first | rfl | exact ty.elim

omit [Mode] in
/-- Stores elsewhere do not change a byte. -/
theorem byteAt_store {ch : MemoryChunk} {b : Block} {o x : Int} {v : Val} (s : Mem.store ch tm b o v = some tm')
    (out : b ≠ stk ∨ x < o ∨ o + size_chunk ch ≤ x) : byteAt tm' stk x = byteAt tm stk x := by
  unfold byteAt
  rw [Mem.store_mem_contents _ _ _ _ _ _ s, PMap.gsspec]
  split
  · next e =>
    subst e
    refine Mem.setN_outside _ _ _ _ ?_
    have := encode_val_length ch v
    have := size_chunk_conv ch
    rcases out with h | h | h
    · exact absurd rfl h
    · omega
    · omega
  · rfl

/-! ## Contents that the source cannot see -/

omit [Mode] in
/-- The target memory may change where the source has no access. -/
theorem inject_exten (h : Mem.inject j m tm) (next : tm'.nextblock = tm.nextblock)
    (access : tm'.mem_access = tm.mem_access)
    (same : ∀ b x, byteAt tm' b x = byteAt tm b x ∨ loc_out_of_reach j m b x) : Mem.inject j m tm' := by
  have perm : ∀ b x k p, Mem.perm tm' b x k p ↔ Mem.perm tm b x k p := by
    intro b x k p
    unfold Mem.perm
    rw [access]
  refine ⟨⟨fun b₁ b₂ d o k p hj hp => (perm _ _ _ _).mpr (h.mi_inj.mi_perm b₁ b₂ d o k p hj hp),
    h.mi_inj.mi_align, ?_⟩, h.mi_freeblocks, ?_, h.mi_no_overlap, h.mi_representable,
    fun b₁ o b₂ d k p hj hp => h.mi_perm_inv b₁ o b₂ d k p hj ((perm _ _ _ _).mp hp)⟩
  · intro b₁ o b₂ d hj hp
    rcases same b₂ (o + d) with e | out
    · change memval_inject j _ (byteAt tm' b₂ (o + d))
      rw [e]
      exact h.mi_inj.mi_memval b₁ o b₂ d hj hp
    · refine absurd ?_ (out b₁ d hj)
      rw [Int.add_sub_cancel]
      exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ hp (by constructor))
  · intro b b' d hj
    have := h.mi_mappedblocks b b' d hj
    unfold Mem.valid_block at this ⊢
    rwa [next]

theorem Shared.changes (h : Shared bound stk size j m tm) (next : tm'.nextblock = tm.nextblock)
    (access : tm'.mem_access = tm.mem_access) (q : Int)
    (same : ∀ b x, b ≠ stk ∨ q ≤ x → byteAt tm' b x = byteAt tm b x)
    (free : ∀ x, x < q → loc_out_of_reach j m stk x) :
    Shared bound stk size j m tm' ∧ Kept stk q j j m m tm tm' ∧
      ∀ x, Spare j m tm stk x → Spare j m tm' stk x := by
  have keep : ∀ x, Spare j m tm stk x → Spare j m tm' stk x := by
    refine fun x hx => ⟨?_, hx.2⟩
    have := hx.1
    unfold Mem.perm at this ⊢
    rwa [access]
  refine ⟨⟨inject_exten h.inj next access fun b x => ?_, h.globals, h.apart, h.next, h.stack,
    by unfold Mem.valid_block; rw [next]; exact h.valid, fun no => (h.last no).trans next.symm, ?_, ?_⟩,
    ⟨inject_incr_refl _, fun x le hx => ⟨keep x hx, same _ _ (.inr le)⟩, fun _ _ _ hj _ hp => ⟨hj, hp⟩⟩, keep⟩
  · by_cases out : b ≠ stk ∨ q ≤ x
    · exact .inl (same _ _ out)
    · obtain ⟨hb, hx⟩ := not_or.mp out
      cases Classical.not_not.mp hb
      exact .inr (free x (by omega))
  · intro x k p hp
    refine h.range x k p ?_
    unfold Mem.perm at hp ⊢
    rwa [access] at hp
  · intro b x k p hp
    refine h.wide b x k p ?_
    unfold Mem.perm at hp ⊢
    rwa [access] at hp

/-- Free bytes are out of reach, also where there is no stack. -/
theorem Shared.below (h : Shared bound stk size j m tm) {q : Int}
    (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) (x : Int) (lt : x < q) : loc_out_of_reach j m stk x := by
  by_cases pos : 0 ≤ x
  · exact (free x pos lt).2
  · intro b d hj hp
    have := h.range _ _ _ (Mem.perm_inject hj h.inj hp)
    omega

/-- A call pushes a return address into spare bytes. -/
theorem Shared.push (h : Shared bound stk size j m tm) {q : Int} {v : Val}
    (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) (al : q % 8 = 0) (room : 8 ≤ q) :
    ∃ tm', Mem.store Mptr tm stk (q - 8) v = some tm' ∧ Shared bound stk size j m tm' ∧
      Kept stk q j j m m tm tm' ∧ (∀ x, Spare j m tm stk x → Spare j m tm' stk x) ∧ Holds tm' stk (q - 8) v := by
  have access : Mem.valid_access tm Mptr stk (q - 8) .Writable :=
    ⟨fun i hi => Mem.perm_implies _ _ _ _ _ _ (free i (by omega)
      (by have : size_chunk Mptr = 8 := rfl; omega)).1 (by constructor),
      Int.dvd_of_emod_eq_zero (show (q - 8) % 8 = 0 by omega)⟩
  obtain ⟨tm', s⟩ := Mem.valid_access_store tm Mptr stk (q - 8) v access
  obtain ⟨sh, k⟩ := h.changes (Mem.nextblock_store _ _ _ _ _ _ s) (Mem.store_access _ _ _ _ _ _ s) q
    (fun b x out => by
      by_cases e : b = stk
      · subst e
        refine byteAt_store s (.inr (.inr ?_))
        have : size_chunk Mptr = 8 := rfl
        rcases out with h | h
        · exact absurd rfl h
        · omega
      · exact byteAt_store s (.inl fun h => e h.symm))
    (h.below free)
  exact ⟨tm', s, sh, k.1, k.2, .of_store s⟩

/-- An external function loses the bytes below the stack pointer. -/
theorem Shared.forget (h : Shared bound stk size j m tm) {q : Int}
    (free : ∀ x, 0 ≤ x → x < q → Spare j m tm stk x) :
    Shared bound stk size j m (forget stk (fun i => decide (i < q)) tm) ∧
      Kept stk q j j m m tm (forget stk (fun i => decide (i < q)) tm) ∧
      ∀ x, Spare j m tm stk x → Spare j m (forget stk (fun i => decide (i < q)) tm) stk x := by
  refine h.changes (tm' := AsmexpandProof.forget stk (fun i => decide (i < q)) tm) rfl rfl q (fun b x out => ?_) (h.below free)
  unfold byteAt
  rw [forget_get, if_neg]
  rintro ⟨rfl, lt⟩
  have := of_decide_eq_true lt
  rcases out with h | h
  · exact h rfl
  · omega

/-! ## Stores of the source -/

/-- Parallel stores at related addresses. -/
theorem Shared.store {chunk : MemoryChunk} {a a' v v' : Val} (h : Shared bound stk size j m tm)
    (s : Mem.storev chunk m a v = some m') (ha : Val.inject j a a') (hv : Val.inject j v v') :
    ∃ tm', Mem.storev chunk tm a' v' = some tm' ∧ Shared bound stk size j m' tm' ∧
      ∀ lo, Kept stk lo j j m m' tm tm' := by
  cases a <;> try (cases s; done)
  next b o =>
  cases ha with
  | @inject_ptr _ _ b' _ d hj e =>
  subst e
  have s₀ := Mem.storev_store _ _ _ _ _ _ s
  obtain ⟨tm', s', inj⟩ := Mem.storev_mapped_inject h.inj s (.inject_ptr _ _ _ _ _ hj rfl) hv
  have s₁ := Mem.storev_store _ _ _ _ _ _ s'
  have own := Mem.store_valid_access_3 _ _ _ _ _ _ s₀
  have pos := size_chunk_pos chunk
  rw [Mem.address_inject h.inj (own.1 _ ⟨Int.le_refl _, by omega⟩) hj] at s₁
  refine ⟨tm', s', ⟨inj, h.globals, h.apart, ?_, h.stack, Mem.store_valid_block_1 _ _ _ _ _ _ s₁ _ h.valid, ?_, ?_, ?_⟩,
    fun lo => ⟨inject_incr_refl _, fun x _ hx => ⟨⟨?_, ?_⟩, ?_⟩,
      fun _ _ _ hj _ hp => ⟨hj, Mem.perm_store_2 _ _ _ _ _ _ s₀ _ _ _ _ hp⟩⟩⟩
  · rw [Mem.nextblock_store _ _ _ _ _ _ s₀]
    exact h.next
  · rw [Mem.nextblock_store _ _ _ _ _ _ s₁]
    exact h.last
  · exact fun x k p hp => h.range x k p (Mem.perm_store_2 _ _ _ _ _ _ s₁ _ _ _ _ hp)
  · exact fun b x k p hp => h.wide b x k p (Mem.perm_store_2 _ _ _ _ _ _ s₁ _ _ _ _ hp)
  · exact Mem.perm_store_1 _ _ _ _ _ _ s₁ _ _ _ _ hx.1
  · exact fun b d hj hp => hx.2 b d hj (Mem.perm_store_2 _ _ _ _ _ _ s₀ _ _ _ _ hp)
  · refine byteAt_store s₁ ?_
    by_cases e : b' = stk
    · subst e
      refine .inr (Classical.byContradiction fun inside => hx.2 b d hj ?_)
      exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (own.1 (x - d) (by omega)) (by constructor))
    · exact .inl e

omit [Mode] in
private theorem setN_absorb {f : Meminj} {d : Int} {c' : ZMap.t Memval} {P : Int → Prop} :
    ∀ {vl : List Memval} {p : Int} {c : ZMap.t Memval},
      ListForall2 (memval_inject f) vl (Mem.getN vl.length (p + d) c') →
      (∀ i, P i → memval_inject f (ZMap.get i c) (ZMap.get (i + d) c')) →
      ∀ i, P i → memval_inject f (ZMap.get i (Mem.setN vl p c)) (ZMap.get (i + d) c') := by
  intro vl
  induction vl with
  | nil => exact fun _ h => h
  | cons a vl ih =>
    intro p c h old i hi
    have h : ListForall2 (memval_inject f) (a :: vl) (ZMap.get (p + d) c' :: Mem.getN vl.length (p + d + 1) c') := h
    cases h with
    | cons ha ht =>
      refine ih (c := ZMap.set p a c) (by rw [show p + 1 + d = p + d + 1 by omega]; exact ht) (fun k hk => ?_) i hi
      by_cases e : k = p
      · subst e
        rw [ZMap.gss]
        exact ha
      · rw [ZMap.gso _ _ _ _ e]
        exact old k hk

/-- The source writes what the target already has there. -/
theorem Shared.absorb {chunk : MemoryChunk} {b : Block} {o δ : Int} {v : Val} (h : Shared bound stk size j m tm)
    (s : Mem.store chunk m b o v = some m') (at_b : j b = some (stk, δ))
    (there : ListForall2 (memval_inject j) (encode_val chunk v)
      (Mem.getN (encode_val chunk v).length (o + δ) (PMap.get stk tm.mem_contents))) :
    Shared bound stk size j m' tm ∧ ∀ lo, Kept stk lo j j m m' tm tm := by
  have less : ∀ b x k p, Mem.perm m' b x k p → Mem.perm m b x k p := Mem.perm_store_2 _ _ _ _ _ _ s
  have more : ∀ b x k p, Mem.perm m b x k p → Mem.perm m' b x k p := Mem.perm_store_1 _ _ _ _ _ _ s
  have next := Mem.nextblock_store _ _ _ _ _ _ s
  refine ⟨⟨⟨⟨fun b₁ b₂ d x k p hj hp => h.inj.mi_inj.mi_perm b₁ b₂ d x k p hj (less _ _ _ _ hp),
    fun b₁ b₂ d x sz p hj hs hr => h.inj.mi_inj.mi_align b₁ b₂ d x sz p hj hs fun y hy => less _ _ _ _ (hr y hy),
    ?_⟩, ?_, h.inj.mi_mappedblocks, ?_, ?_, ?_⟩, h.globals, h.apart, next ▸ h.next, h.stack, h.valid, h.last, h.range, h.wide⟩,
    fun lo => ⟨inject_incr_refl _, fun x _ hx => ⟨⟨hx.1, fun b d hj hp => hx.2 b d hj (less _ _ _ _ hp)⟩, rfl⟩,
      fun _ _ _ hj _ hp => ⟨hj, less _ _ _ _ hp⟩⟩⟩
  · intro b₁ x b₂ d hj hp
    have old := fun y (hy : Mem.perm m b₁ y .Cur .Readable) => h.inj.mi_inj.mi_memval b₁ y b₂ d hj hy
    rw [Mem.store_mem_contents _ _ _ _ _ _ s, PMap.gsspec]
    split
    · next e =>
      subst e
      cases at_b.symm.trans hj
      exact setN_absorb there old x (less _ _ _ _ hp)
    · exact old x (less _ _ _ _ hp)
  · intro b₁ nv
    exact h.inj.mi_freeblocks b₁ fun v => nv (Mem.store_valid_block_1 _ _ _ _ _ _ s _ v)
  · intro b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ ne hj₁ hj₂ hp₁ hp₂
    exact h.inj.mi_no_overlap b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ ne hj₁ hj₂ (less _ _ _ _ hp₁) (less _ _ _ _ hp₂)
  · intro b₁ b' d x hj hp
    exact h.inj.mi_representable b₁ b' d x hj (hp.imp (less _ _ _ _) (less _ _ _ _))
  · intro b₁ x b₂ d k p hj hp
    refine (h.inj.mi_perm_inv b₁ x b₂ d k p hj hp).imp (more _ _ _ _) fun n hm => n (less _ _ _ _ hm)

/-- Parallel stores of bytes at related addresses. -/
theorem Shared.storebytes {b b' : Block} {o d : Int} {l l' : List Memval} (h : Shared bound stk size j m tm)
    (s₀ : Mem.storebytes m b o l = some m') (hj : j b = some (b', d)) (hl : ListForall2 (memval_inject j) l l') :
    ∃ tm', Mem.storebytes tm b' (o + d) l' = some tm' ∧ Shared bound stk size j m' tm' ∧
      ∀ lo, Kept stk lo j j m m' tm tm' := by
  obtain ⟨tm', s₁, inj⟩ := Mem.storebytes_mapped_inject h.inj s₀ hj hl
  have same : l.length = l'.length := by
    clear s₀ s₁
    induction hl with
    | nil => rfl
    | cons _ _ ih => simp only [List.length_cons, ih]
  have own := Mem.storebytes_range_perm _ _ _ _ _ s₀
  refine ⟨tm', s₁, ⟨inj, h.globals, h.apart, ?_, h.stack, Mem.storebytes_valid_block_1 _ _ _ _ _ s₁ _ h.valid, ?_, ?_, ?_⟩,
    fun lo => ⟨inject_incr_refl _, fun x _ hx => ⟨⟨?_, ?_⟩, ?_⟩,
      fun _ _ _ hj _ hp => ⟨hj, Mem.perm_storebytes_2 _ _ _ _ _ s₀ _ _ _ _ hp⟩⟩⟩
  · rw [Mem.nextblock_storebytes _ _ _ _ _ s₀]
    exact h.next
  · rw [Mem.nextblock_storebytes _ _ _ _ _ s₁]
    exact h.last
  · exact fun x k p hp => h.range x k p (Mem.perm_storebytes_2 _ _ _ _ _ s₁ _ _ _ _ hp)
  · exact fun b x k p hp => h.wide b x k p (Mem.perm_storebytes_2 _ _ _ _ _ s₁ _ _ _ _ hp)
  · exact Mem.perm_storebytes_1 _ _ _ _ _ s₁ _ _ _ _ hx.1
  · exact fun b d hj hp => hx.2 b d hj (Mem.perm_storebytes_2 _ _ _ _ _ s₀ _ _ _ _ hp)
  · unfold byteAt
    rw [Mem.storebytes_mem_contents _ _ _ _ _ s₁, PMap.gsspec]
    split
    · next e =>
      subst e
      refine Mem.setN_outside _ _ _ _ (Classical.byContradiction fun inside => hx.2 b d hj ?_)
      exact Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ (own (x - d) (by omega)) (by constructor))
    · rfl

omit [Mode] in
/-- The same writes at related addresses, with related bytes. -/
abbrev Patched (j : Meminj) : List Patch → List Patch → Prop :=
  ListForall2 fun x y => ∃ d, j x.1 = some (y.1, d) ∧ y.2.1 = x.2.1 + d ∧ ListForall2 (memval_inject j) x.2.2 y.2.2

omit [Mode] in
theorem patch_inject {ws us : List Patch} (r : Patched j ws us) : ∀ {m m' tm : Mem}, Mem.inject j m tm →
    patch ws m = some m' → ∃ tm', patch us tm = some tm' := by
  induction r with
  | nil => exact fun _ _ => ⟨_, rfl⟩
  | @cons x y ws us h _ ih =>
    intro m m' tm inj run
    obtain ⟨b, o, ys⟩ := x
    obtain ⟨b', o', ys'⟩ := y
    obtain ⟨d, hj, e, hl⟩ := h
    cases e
    obtain ⟨m₁, h₁, h₂⟩ := patch_cons.mp run
    obtain ⟨tm₁, h₁', inj₁⟩ := Mem.storebytes_mapped_inject inj h₁ hj hl
    obtain ⟨tm', h₂'⟩ := ih inj₁ h₂
    exact ⟨tm', patch_cons.mpr ⟨tm₁, h₁', h₂'⟩⟩

/-- Parallel writes at related addresses. -/
theorem Shared.patch {ws us : List Patch} (r : Patched j ws us) : ∀ {m m' tm : Mem}, Shared bound stk size j m tm →
    AsmexpandProof.patch ws m = some m' → ∃ tm', AsmexpandProof.patch us tm = some tm' ∧ Shared bound stk size j m' tm' ∧
      ∀ lo, Kept stk lo j j m m' tm tm' := by
  induction r with
  | nil =>
    intro m m' tm h run
    cases run
    exact ⟨tm, rfl, h, fun _ => .refl⟩
  | @cons x y ws us r _ ih =>
    intro m m' tm h run
    obtain ⟨b, o, ys⟩ := x
    obtain ⟨b', o', ys'⟩ := y
    obtain ⟨d, hj, e, hl⟩ := r
    cases e
    obtain ⟨m₁, h₁, h₂⟩ := patch_cons.mp run
    obtain ⟨tm₁, h₁', sh₁, k₁⟩ := h.storebytes h₁ hj hl
    obtain ⟨tm', h₂', sh, k₂⟩ := ih sh₁ h₂
    exact ⟨tm', patch_cons.mpr ⟨tm₁, h₁', h₂'⟩, sh, fun lo => (k₁ lo).trans (k₂ lo) (Int.le_refl _) (Int.le_refl _)⟩

/-! ## `malloc` and `free` -/

omit [Mode] in
/-- The blocks of `malloc` are below the end of the address space. -/
theorem allocator_wide [ExternalCalls] {ef : ExternalFunction} (alloc : Heap.allocator ef = true) {ge : Senv.T}
    {vs : List Val} {v : Val} (call : external_call ef ge vs m E0 v m')
    (wide : ∀ b x k p, Mem.perm m b x k p → x < POfs.max_unsigned) :
    ∀ b x k p, Mem.perm m' b x k p → x < POfs.max_unsigned := by
  cases ef <;> try contradiction
  · cases call with
    | intro sz m m₁ b m₂ ha hs =>
      intro b' x k p hp
      have hp := Mem.perm_store_2 _ _ _ _ _ _ hs _ _ _ _ hp
      by_cases e : b' = b
      · subst e
        exact Int.lt_of_lt_of_le (Mem.perm_alloc_3 _ _ _ _ _ ha _ _ _ hp).2 (I64.unsigned_range_2 sz).2
      · exact wide b' x k p (Mem.perm_alloc_4 _ _ _ _ _ ha _ _ _ _ hp e)
  · cases call with
    | ptr b lo sz m m' hl hf => exact fun b' x k p hp => wide b' x k p (Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ hp)
    | null => exact wide

/-- The two functions do the same in both memories, and no byte of the stack
    changes that is not in a live frame. -/
theorem Shared.allocator [ExternalCalls] {ef : ExternalFunction} (alloc : Heap.allocator ef = true)
    (heap : Mode.heap = true) (h : Shared bound stk size j m tm) {ge : Senv.T} {vs ws : List Val} {v : Val}
    (syms : symbols_inject j ge ge) (call : external_call ef ge vs m E0 v m') (args : Val.inject_list j vs ws) :
    ∃ j' w tm', external_call ef ge ws tm E0 w tm' ∧ Val.inject j' v w ∧ Shared bound stk size j' m' tm' ∧
      ∀ lo, Kept stk lo j j' m m' tm tm' := by
  obtain ⟨j', w, tm', call', hw, inj, _, same, incr, sep⟩ :=
    (external_call_spec ef).ec_mem_inject _ _ _ _ _ _ _ _ _ _ syms call h.inj args
  have less : ∀ {b x k p}, Mem.valid_block tm b → Mem.perm tm' b x k p → Mem.perm tm b x .Max p := fun {_ _ k _} hv hp =>
    (external_call_spec ef).ec_max_perm _ _ _ _ _ _ _ _ _ call' hv (by
      cases k with
      | Cur => exact Mem.perm_cur_max _ _ _ _ hp
      | Max => exact hp)
  have back : ∀ {b d x}, j' b = some (stk, d) → Mem.perm m' b x .Max .Nonempty →
      j b = some (stk, d) ∧ Mem.perm m b x .Max .Nonempty := by
    intro b d x hj hp
    cases e : j b with
    | none => exact absurd h.valid (sep _ _ _ e hj).2
    | some y =>
      obtain ⟨c, d'⟩ := y
      rw [incr _ _ _ e] at hj
      cases hj
      have hv : Mem.valid_block m b := Classical.byContradiction fun nv => by
        rw [h.inj.mi_freeblocks b nv] at e
        cases e
      exact ⟨rfl, (external_call_spec ef).ec_max_perm _ _ _ _ _ _ _ _ _ call hv hp⟩
  refine ⟨j', w, tm', call', hw, ⟨inj, fun b hb => incr _ _ _ (h.globals b hb), fun b b' d hj hb => ?_, ?_, h.stack,
    (external_call_spec ef).ec_valid_block _ _ _ _ _ _ _ call' h.valid, fun no => by rw [heap] at no; contradiction,
    fun x k p hp => h.range x .Max p (less h.valid hp), allocator_wide alloc call' h.wide⟩, fun lo => ⟨incr, fun x _ hx => ⟨⟨?_, ?_⟩, ?_⟩,
    fun b d x hj _ hp => back hj hp⟩⟩
  · cases e : j b with
    | none =>
      refine absurd ?_ (sep _ _ _ e hj).2
      exact Pos.lt_trans (h.stack ▸ hb) h.valid
    | some y =>
      obtain ⟨c, d'⟩ := y
      rw [incr _ _ _ e] at hj
      cases hj
      exact h.apart _ _ _ e hb
  · refine Classical.byContradiction fun no => ?_
    have low : Pos.lt _ _ := Nat.lt_of_not_le no
    exact Pos.lt_irrefl _ ((external_call_spec ef).ec_valid_block _ _ _ _ _ _ _ call (Pos.lt_le_trans low h.next))
  · exact (same.unchanged_on_perm _ _ _ _ hx.2 h.valid).mp hx.1
  · exact fun b d hj hp => hx.2 b d (back hj hp).1 (back hj hp).2
  · exact same.unchanged_on_contents _ _ hx.2 (Mem.perm_implies _ _ _ _ _ _ hx.1 (by constructor))

/-! ## Frames -/

/-- A frame of the source takes spare bytes. -/
theorem Shared.alloc {sz δ : Int} {b : Block} (h : Shared bound stk size j m tm)
    (a : Mem.alloc m 0 sz = (m', b)) (lo : 0 ≤ δ) (al : δ % 16 = 0) (small : size ≤ POfs.max_unsigned)
    (spare : ∀ x, δ ≤ x → x < δ + sz → Spare j m tm stk x) (fit : δ + sz ≤ size) (pos : 0 ≤ sz) :
    ∃ j', Shared bound stk size j' m' tm ∧ inject_incr j j' ∧ j' b = some (stk, δ) ∧
      (∀ x, (x < δ ∨ δ + sz ≤ x) → Spare j m tm stk x → Spare j' m' tm stk x) ∧
      ∀ b' d x, j' b' = some (stk, d) → δ + sz ≤ x + d → Mem.perm m' b' x .Max .Nonempty →
        j b' = some (stk, d) ∧ Mem.perm m b' x .Max .Nonempty := by
  obtain ⟨j', inj, incr, at_b, other⟩ := Mem.alloc_left_mapped_inject h.inj a h.valid
    ⟨lo, by omega⟩ (fun x k p hp => .inr (by have := h.range x k p hp; omega))
    (fun x k p h₁ h₂ => by
      have full := (spare (x + δ) (by omega) (by omega)).1
      have any := Mem.perm_implies _ _ _ _ _ p full (by constructor)
      cases k with
      | Cur => exact any
      | Max => exact Mem.perm_cur_max _ _ _ _ any)
    (by
      unfold Mem.inj_offset_aligned min_safe_alignment
      split <;> (try split) <;> (try split) <;> (try split) <;> omega)
    (fun b' d x k p hj hp h₁ h₂ => (spare (x + d) (by omega) (by omega)).2 b' d hj (by
      rw [Int.add_sub_cancel]
      have any := Mem.perm_implies _ _ _ _ _ .Nonempty hp (by constructor)
      cases k with
      | Cur => exact Mem.perm_cur_max _ _ _ _ any
      | Max => exact any))
  have fresh : b = m.nextblock := Mem.alloc_result _ _ _ _ _ a
  refine ⟨j', ⟨inj, ?_, ?_, ?_, h.stack, h.valid, h.last, h.range, h.wide⟩, incr, at_b, ?_, fun b₁ d x hj le hp => ?_⟩
  · exact fun b' hb => incr _ _ _ (h.globals b' hb)
  · intro b₁ b₂ d hj hb
    by_cases e : b₁ = b
    · subst e
      rw [at_b] at hj
      cases hj
      exact absurd (h.stack ▸ hb) (Pos.lt_irrefl _)
    · rw [other _ e] at hj
      exact h.apart _ _ _ hj hb
  · rw [Mem.nextblock_alloc _ _ _ _ _ a]
    exact Pos.le_trans h.next (Pos.le_succ _)
  · intro x out s
    refine ⟨s.1, fun b₁ d hj hp => ?_⟩
    by_cases e : b₁ = b
    · subst e
      rw [at_b] at hj
      cases hj
      have := Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
      omega
    · rw [other _ e] at hj
      exact s.2 _ _ hj (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ hp e)
  · by_cases e : b₁ = b
    · subst e
      rw [at_b] at hj
      cases hj
      have := Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
      omega
    · rw [other _ e] at hj
      exact ⟨hj, Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ hp e⟩

/-- A released frame becomes spare; the target memory does not change. -/
theorem Shared.free {sz δ : Int} {b : Block} (h : Shared bound stk size j m tm)
    (f : Mem.free m b 0 sz = some m') (at_b : j b = some (stk, δ)) :
    Shared bound stk size j m' tm ∧ (∀ lo, Kept stk lo j j m m' tm tm) ∧
      ∀ x, δ ≤ x → x < δ + sz → Spare j m' tm stk x := by
  have less : ∀ b x k p, Mem.perm m' b x k p → Mem.perm m b x k p :=
    fun b' x k p => Mem.perm_free_3 _ _ _ _ _ f b' x k p
  refine ⟨⟨Mem.free_left_inject h.inj f, h.globals, h.apart, ?_, h.stack, h.valid, h.last, h.range, h.wide⟩,
    fun lo => ⟨inject_incr_refl _,
      fun x _ hx => ⟨⟨hx.1, fun b d hj hp => hx.2 b d hj (less _ _ _ _ hp)⟩, rfl⟩,
      fun _ _ _ hj _ hp => ⟨hj, less _ _ _ _ hp⟩⟩, ?_⟩
  · rw [Mem.nextblock_free _ _ _ _ _ f]
    exact h.next
  · intro x h₁ h₂
    have own := Mem.free_range_perm _ _ _ _ _ f (x - δ) ⟨by omega, by omega⟩
    refine ⟨?_, fun b₁ d hj hp => ?_⟩
    · have := Mem.perm_inject at_b h.inj own
      rwa [Int.sub_add_cancel] at this
    · by_cases e : b₁ = b
      · subst e
        rw [at_b] at hj
        cases hj
        exact Mem.perm_free_2 _ _ _ _ _ f _ _ _ ⟨by omega, by omega⟩ hp
      · have := h.inj.mi_no_overlap b₁ stk d b stk δ (x - d) (x - δ) e hj at_b (less _ _ _ _ hp)
          (Mem.perm_cur_max _ _ _ _ (Mem.perm_implies _ _ _ _ _ _ own (by constructor)))
        rcases this with h | h
        · exact h rfl
        · omega

/-- The stack block is allocated before the program starts. -/
theorem Shared.initial (a : Mem.alloc m 0 size = (tm, stk)) (small : size ≤ POfs.max_unsigned)
    (wide : ∀ b x k p, Mem.perm m b x k p → x < POfs.max_unsigned)
    (inj : Mem.inject (Mem.flat_inj m.nextblock) m m) :
    Shared m.nextblock stk size (Mem.flat_inj m.nextblock) m tm ∧
      ∀ x, 0 ≤ x → x < size → Spare (Mem.flat_inj m.nextblock) m tm stk x := by
  have fresh : stk = m.nextblock := Mem.alloc_result _ _ _ _ _ a
  have flat : ∀ b b' d, Mem.flat_inj m.nextblock b = some (b', d) → b' = b ∧ Pos.lt b m.nextblock := by
    intro b b' d hj
    unfold Mem.flat_inj at hj
    split at hj
    · cases hj
      exact ⟨rfl, by assumption⟩
    · contradiction
  refine ⟨⟨Mem.alloc_right_inject inj a, ?_, fun b b' d hj _ => (flat b b' d hj).1, Pos.le_refl _,
    fresh, Mem.valid_new_block _ _ _ _ _ a, fun _ => by rw [Mem.nextblock_alloc _ _ _ _ _ a, fresh], ?_, ?_⟩, ?_⟩
  · intro b hb
    unfold Mem.flat_inj
    rw [if_pos hb]
  · exact fun x k p hp => Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
  · intro b x k p hp
    by_cases e : b = stk
    · subst e
      have := Mem.perm_alloc_3 _ _ _ _ _ a _ _ _ hp
      omega
    · exact wide b x k p (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ hp e)
  · intro x h₁ h₂
    refine ⟨Mem.perm_alloc_2 _ _ _ _ _ a _ _ ⟨h₁, h₂⟩, fun b d hj _ => ?_⟩
    obtain ⟨rfl, hb⟩ := flat _ _ _ hj
    exact Pos.lt_irrefl _ (fresh ▸ hb)

end LCC.AsmexpandProof.Static
