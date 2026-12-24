/-
  The memory of `malloc` in the arena.

  The program has rights to the blocks that it got, and to nothing else in
  the arena. So none of its steps changes the number of bytes in use, and new
  blocks are disjoint from everything that it can access.
-/
import LCC.AArch64.Machine.HeapCode

namespace LCC.AArch64.Machine
open Asm Smallstep SystemCalls

/-! ## Rights -/

/-- With the blocks that take the first `used` bytes. -/
def Zones.withHeap (z : Zones) (used : Nat) : Zones where
  readable x := z.readable x ∨ heapBase + 16 ≤ x.toNat ∧ x.toNat < heapBase + 16 + used
  writable x := z.writable x ∨ heapBase + 16 ≤ x.toNat ∧ x.toNat < heapBase + 16 + used
  executable := z.executable

/-- With the arena. -/
def Zones.withArena (z : Zones) : Zones where
  readable x := z.readable x ∨ heapBase ≤ x.toNat ∧ x.toNat < heapBase + heapSize
  writable x := z.writable x ∨ heapBase ≤ x.toNat ∧ x.toNat < heapBase + heapSize
  executable := z.executable

/-- Nothing else is in the arena. -/
structure Clear (z : Zones) : Prop where
  readable : ∀ x, z.readable x → ¬ (heapBase ≤ x.toNat ∧ x.toNat < heapBase + heapSize)
  writable : ∀ x, z.writable x → ¬ (heapBase ≤ x.toNat ∧ x.toNat < heapBase + heapSize)
  executable : ∀ x, z.executable x → ¬ (heapBase ≤ x.toNat ∧ x.toNat < heapBase + heapSize)

variable {z z' : Zones} {A A' : Place} {m m' m₁ m₂ : Mem} {mem mem' : Memory} {used : Nat} {img : Image}
  {library : Address → Option ExternalFunction} {ge : Genv} {b : Block} {a : Address}

theorem heap_size : heapSize = 2 ^ 30 := rfl
theorem heap_base : heapBase = 2 ^ 36 := rfl

theorem withHeap_arena (small : used + 16 ≤ heapSize) : (z.withHeap used).Le z.withArena :=
  ⟨fun _ h => h.imp_right fun h => ⟨by omega, by omega⟩, fun _ h => h.imp_right fun h => ⟨by omega, by omega⟩, fun _ h => h⟩

theorem arena_cell {k : Nat} (hk : k < 8) : (arena + BitVec.ofNat 64 k).toNat = heapBase + k := by
  rw [BitVec.toNat_add, arena_toNat, BitVec.toNat_ofNat, heap_base]
  omega

theorem cell_own : ∀ k < 8, z.withArena.readable (arena + BitVec.ofNat 64 k) ∧ z.withArena.writable (arena + BitVec.ofNat 64 k) := by
  intro k hk
  have := arena_cell hk
  have := heap_size
  exact ⟨.inr ⟨by omega, by omega⟩, .inr ⟨by omega, by omega⟩⟩

/-- The program cannot change the cell. -/
theorem cell_fixed (clear : Clear z) {k : Nat} (hk : k < 8) : (z.withHeap used).fixed (arena + BitVec.ofNat 64 k) := by
  have := arena_cell hk
  have := heap_size
  rintro (h | h)
  · exact clear.writable _ h ⟨by omega, by omega⟩
  · omega

theorem cellOf_congr (h : ∀ k < 8, mem' (arena + BitVec.ofNat 64 k) = mem (arena + BitVec.ofNat 64 k)) : cellOf mem' = cellOf mem := by
  rw [cellOf, cellOf, readBytes_congr h]

theorem cellOf_write (w : BitVec 64) : cellOf (writeBytes mem arena 8 w) = w :=
  read_word fun k hk => writeBytes_get _ _ _ _ _ hk (by decide)

/-- The same program with more rights, but none to change it. -/
theorem World.widen (h : World A z img library ge mem) (fixed : ∀ x, z.fixed x → z.readable x ∨ z.executable x → z'.fixed x)
    (readable : ∀ x, z.readable x → z'.readable x) (executable : ∀ x, z.executable x → z'.executable x) :
    World A z' img library ge mem := by
  refine ⟨h.symbol, fun b f hf => ?_, fun b ef hf => ?_, fun dbl bits a ha => ?_, h.devices⟩
  · obtain ⟨base, hb, hp⟩ := h.internal b f hf
    exact ⟨base, hb, hp.aligned, hp.check, hp.code, fun k hk => fixed _ (hp.fixed k hk) (.inr (hp.runs k hk)),
      fun k hk => executable _ (hp.runs k hk), hp.inside⟩
  · obtain ⟨a, ha, own, code⟩ := h.external b ef hf
    exact ⟨a, ha, own, code.word, code.place, fun k hk => fixed _ (code.fixed k hk) (.inr (code.runs k hk)),
      fun k hk => executable _ (code.runs k hk)⟩
  · obtain ⟨hr, hx⟩ := h.literal dbl bits a ha
    exact ⟨hr, fun k hk => ⟨fixed _ (hx k hk).1 (.inl (hx k hk).2), readable _ (hx k hk).2⟩⟩

/-- The same with a change outside of the code and the constants. -/
theorem World.change (h : World A z img library ge mem) (fixed : ∀ x, z.fixed x → z.readable x ∨ z.executable x → z'.fixed x)
    (readable : ∀ x, z.readable x → z'.readable x) (executable : ∀ x, z.executable x → z'.executable x)
    (same : ∀ x, z.fixed x → z.readable x ∨ z.executable x → mem' x = mem x) : World A z' img library ge mem' := by
  let y : Zones := ⟨z.readable, fun x => ¬ (z.fixed x ∧ (z.readable x ∨ z.executable x)), z.executable⟩
  have hy : ∀ x, y.fixed x → z.fixed x ∧ (z.readable x ∨ z.executable x) := fun _ => Classical.not_not.mp
  have h₁ : World A y img library ge mem := h.widen (fun _ f own => not_not_intro ⟨f, own⟩) (fun _ h => h) fun _ h => h
  exact (h₁.congr (mem' := mem') fun x hx => same x (hy x hx).1 (hy x hx).2).widen (fun x hx own => fixed x (hy x hx).1 own) readable executable

theorem Stub.widen {a : Address} {l : List Word} (h : Stub z mem a l) (fixed : ∀ x, z.fixed x → z.executable x → z'.fixed x)
    (executable : ∀ x, z.executable x → z'.executable x) : Stub z' mem a l :=
  ⟨h.word, h.place, fun k hk => fixed _ (h.fixed k hk) (h.runs k hk), fun k hk => executable _ (h.runs k hk)⟩

/-- More blocks, and another number of bytes in use. -/
theorem World.grow (clear : Clear z) {used' : Nat} (le : used ≤ used') (small : used' + 16 ≤ heapSize)
    (h : World A (z.withHeap used) img library ge mem) (w : BitVec 64) :
    World A (z.withHeap used') img library ge (writeBytes mem arena 8 w) := by
  refine h.change ?_ (fun _ h => h.imp_right fun h => ⟨h.1, by omega⟩) (fun _ h => h) ?_
  · rintro x fixed own (w | ⟨h₁, h₂⟩)
    · exact fixed (.inl w)
    · rcases own with (r | r) | r
      · exact clear.readable _ r ⟨by omega, by omega⟩
      · exact fixed (.inr r)
      · exact clear.executable _ r ⟨by omega, by omega⟩
  · intro x _ own
    refine writeBytes_other _ _ _ _ _ fun k hk e => ?_
    have := heap_size
    have := arena_cell hk
    rw [← e] at this
    rcases own with (r | r) | r
    · exact clear.readable _ r ⟨by omega, by omega⟩
    · omega
    · exact clear.executable _ r ⟨by omega, by omega⟩

/-- The code of the library in the whole arena. -/
theorem Stub.arena (clear : Clear z) {a : Address} {l : List Word} (h : Stub (z.withHeap used) mem a l) : Stub z.withArena mem a l := by
  refine h.widen (fun x fixed own => ?_) fun _ h => h
  rintro (w | w)
  · exact fixed (.inl w)
  · exact clear.executable _ own w

/-- The first rights are those without blocks. -/
theorem World.empty (h : World A z img library ge mem) : World A (z.withHeap 0) img library ge mem :=
  h.rights (fun _ h w => h (w.elim id fun w => by omega)) (fun _ h => .inl h) fun _ h => h

theorem Layout.empty (h : Layout A z m) : Layout A (z.withHeap 0) m :=
  ⟨h.placed, h.apart, fun b o a pos hp ha => .inl (h.readable b o a pos hp ha), fun b o a pos hp ha => .inl (h.writable b o a pos hp ha)⟩

/-! ## A new block -/

/-- The places with a new block. -/
def Place.new (A : Place) (b : Block) (a : Address) : Place := fun b' => if b' = b then some a else A b'

theorem address_toNat (a : Address) {o : Int} (h₁ : 0 ≤ o) (h₂ : a.toNat + o < 2 ^ 64) : (a + BitVec.ofInt 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem malloc_memory (clear : Clear z) {sz : Ptrofs} {v : Val} {w : BitVec 64} (rel : MemRel A m₁ mem) (lay : Layout A (z.withHeap used) m₁)
    (known : ∀ b a, A b = some a → Mem.valid_block m₁ b) (small : used + taken sz.toNat < heapSize) (even : used % 16 = 0)
    (ha : Mem.alloc m₁ (-(size_chunk Mptr)) (POfs.unsigned sz) = (m₂, b)) (hs : Mem.store Mptr m₂ b (-(size_chunk Mptr)) v = some m')
    (place : a.toNat = heapBase + 16 + used) :
    Extends A (A.new b a) ∧ MemRel (A.new b a) m' (writeBytes mem arena 8 w) ∧ Layout (A.new b a) (z.withHeap (used + taken sz.toNat)) m' ∧
      ∀ b' a', A.new b a b' = some a' → Mem.valid_block m' b' := by
  have fresh : ¬ Mem.valid_block m₁ b := by
    rw [Mem.alloc_result _ _ _ _ _ ha]
    exact Pos.lt_irrefl _
  have gives := le_taken sz.toNat
  have even' := taken_mod sz.toNat
  have size : heapSize = 2 ^ 30 := rfl
  have base : heapBase = 2 ^ 36 := rfl
  have header : size_chunk Mptr = 8 := rfl
  have request : POfs.unsigned sz = (sz.toNat : Int) := rfl
  have sub : Extends A (A.new b a) := by
    intro b' a' h
    rw [Place.new, if_neg (by rintro rfl; exact fresh (known _ _ h)), h]
  have perm : ∀ b' o p, Mem.perm m' b' o .Cur p → if b' = b then -8 ≤ o ∧ o < sz.toNat else Mem.perm m₁ b' o .Cur p := by
    intro b' o p hp
    have := Mem.perm_alloc_inv _ _ _ _ _ ha b' o _ _ (Mem.perm_store_2 _ _ _ _ _ _ hs _ _ _ _ hp)
    rwa [header, request] at this
  -- the locations of old blocks
  have old : ∀ b' o a', b' ≠ b → 0 ≤ o → Mem.perm m' b' o .Cur .Nonempty → A.new b a b' = some a' →
      A b' = some a' ∧ Mem.perm m₁ b' o .Cur .Nonempty ∧ (a' + BitVec.ofInt 64 o).toNat = a'.toNat + o ∧
      (z.withHeap used).readable (a' + BitVec.ofInt 64 o) := by
    intro b' o a' ne pos hp h
    rw [Place.new, if_neg ne] at h
    have hp := perm _ _ _ hp
    rw [if_neg ne] at hp
    obtain ⟨a'', h', -, room⟩ := lay.placed b' o (by omega) hp
    cases h.symm.trans h'
    exact ⟨h, hp, address_toNat _ pos (by omega), lay.readable _ _ _ pos hp h⟩
  have outside : ∀ (x : Address), (z.withHeap used).readable x → x.toNat < heapBase ∨ heapBase + 16 ≤ x.toNat ∧ x.toNat < heapBase + 16 + used ∨ heapBase + heapSize ≤ x.toNat := by
    rintro x (h | h)
    · have := clear.readable _ h
      omega
    · exact .inr (.inl h)
  refine ⟨sub, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- contents
    intro b' o a' pos hA hp
    have same : cell m' b' o = cell m₂ b' o := by
      rcases cell_store hs b' o with ⟨k, hk, -, e, -⟩ | ⟨-, e⟩
      · rw [encode_val_length] at hk
        have : size_chunk_nat Mptr = 8 := rfl
        omega
      · exact e
    rw [same]
    by_cases hb : b' = b
    · subst hb
      unfold cell
      rw [Mem.alloc_contents _ _ _ _ _ ha, ← Mem.alloc_result _ _ _ _ _ ha, PMap.gss, ZMap.gi]
      trivial
    · obtain ⟨hA', hp', e, own⟩ := old b' o a' hb pos (Mem.perm_implies _ _ _ _ _ _ hp (by constructor)) hA
      have hp₁ := perm _ _ _ hp
      rw [if_neg hb] at hp₁
      have value := rel b' o a' pos hA' hp₁
      rw [show cell m₂ b' o = cell m₁ b' o by
        unfold cell
        rw [Mem.alloc_contents _ _ _ _ _ ha, ← Mem.alloc_result _ _ _ _ _ ha, PMap.gso _ _ _ _ hb], writeBytes_other]
      · exact value.mono sub
      · intro k hk e'
        have := arena_cell hk
        rw [← e'] at this
        have := outside _ own
        omega
  · -- addresses
    intro b' o pos hp
    have hp := perm _ _ _ hp
    by_cases hb : b' = b
    · rw [if_pos hb] at hp
      exact ⟨a, if_pos hb, by omega, by omega⟩
    · rw [if_neg hb] at hp
      obtain ⟨a', h, rest⟩ := lay.placed b' o pos hp
      exact ⟨a', sub _ _ h, rest⟩
  · -- disjointness
    have := apart_symm (A := A.new b a) (P := fun b' o => 0 ≤ o ∧ Mem.perm m' b' o .Cur .Nonempty) b
      (fun b₁ b₂ o o' a₁ a₂ ne ne₂ h₁ h₂ hA₁ hA₂ => by
        obtain ⟨hA₂', hp₂, e₂, own₂⟩ := old b₂ o' a₂ ne₂ h₂.1 h₂.2 hA₂
        by_cases hb : b₁ = b
        · have hp := perm _ _ _ h₁.2
          rw [if_pos hb] at hp
          rw [Place.new, if_pos hb] at hA₁
          cases hA₁
          have := outside _ own₂
          have pos := h₁.1
          omega
        · obtain ⟨hA₁', hp₁, -, -⟩ := old b₁ o a₁ hb h₁.1 h₁.2 hA₁
          exact lay.apart _ _ _ _ _ _ ne h₁.1 h₂.1 hp₁ hp₂ hA₁' hA₂')
    exact fun b₁ b₂ o o' a₁ a₂ ne pos pos' hp hp' => this b₁ b₂ o o' a₁ a₂ ne ⟨pos, hp⟩ ⟨pos', hp'⟩
  · intro b' o a' pos hp hA
    by_cases hb : b' = b
    · have hp := perm _ _ _ hp
      rw [if_pos hb] at hp
      rw [Place.new, if_pos hb] at hA
      cases hA
      have := address_toNat a pos (by omega)
      exact .inr ⟨by omega, by omega⟩
    · exact (old b' o a' hb pos hp hA).2.2.2.imp_right fun h => ⟨h.1, by omega⟩
  · intro b' o a' pos hp hA
    have hp₁ := perm _ _ _ hp
    by_cases hb : b' = b
    · rw [if_pos hb] at hp₁
      rw [Place.new, if_pos hb] at hA
      cases hA
      have := address_toNat a pos (by omega)
      exact .inr ⟨by omega, by omega⟩
    · rw [if_neg hb] at hp₁
      rw [Place.new, if_neg hb] at hA
      exact (lay.writable b' o a' pos hp₁ hA).imp_right fun h => ⟨h.1, by omega⟩
  · intro b' a' hA
    have next : m'.nextblock = m₁.nextblock.succ := (Mem.nextblock_store _ _ _ _ _ _ hs).trans (Mem.nextblock_alloc _ _ _ _ _ ha)
    rw [Mem.valid_block, next]
    by_cases hb : b' = b
    · rw [hb, Mem.alloc_result _ _ _ _ _ ha]
      exact Pos.lt_succ _
    · rw [Place.new, if_neg hb] at hA
      exact Pos.lt_trans_succ (known _ _ hA)

/-- Less memory. -/
theorem free_memory {lo hi : Int} (rel : MemRel A m₁ mem) (lay : Layout A z m₁) (hf : Mem.free m₁ b lo hi = some m') :
    MemRel A m' mem ∧ Layout A z m' := by
  have perm := fun b' o p => Mem.perm_free_3 _ _ _ _ _ hf b' o .Cur p
  refine ⟨fun b' o a' pos hA hp => ?_, fun b' o pos hp => lay.placed b' o pos (perm _ _ _ hp),
    fun b₁ b₂ o o' a₁ a₂ ne pos pos' hp hp' => lay.apart b₁ b₂ o o' a₁ a₂ ne pos pos' (perm _ _ _ hp) (perm _ _ _ hp'),
    fun b' o a' pos hp => lay.readable b' o a' pos (perm _ _ _ hp), fun b' o a' pos hp => lay.writable b' o a' pos (perm _ _ _ hp)⟩
  unfold cell
  rw [Mem.free_contents _ _ _ _ _ hf]
  exact rel b' o a' pos hA (perm _ _ _ hp)

end LCC.AArch64.Machine
