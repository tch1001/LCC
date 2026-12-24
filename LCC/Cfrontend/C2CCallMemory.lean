/-
  The memory a caller sees while other functions run. An activation only
  allocates, stores in and frees its own blocks, all of them invalid in
  the memory it started from. Everything that was valid before stays put,
  whatever is executed in between and in whatever order.
-/
import LCC.Cfrontend.C2CLocalAlloc

namespace LCC.Cfrontend.C2CProof.Calls
open Ctypes Csyntax Direct

/-- Blocks of m keep their permissions and contents in m'. New blocks may
    have appeared. No condition is placed on them. -/
def Grows (m m' : Mem) : Prop := Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'

variable {m m₁ m₂ m₃ : Mem} {b : Block}

theorem Grows.refl (m : Mem) : Grows m m := Mem.unchanged_on_refl _ _

theorem Grows.valid (h : Grows m₁ m₂) (hb : Mem.valid_block m₁ b) : Mem.valid_block m₂ b :=
  Mem.valid_block_unchanged_on h hb

theorem Grows.trans (h : Grows m₁ m₂) (h' : Grows m₂ m₃) : Grows m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.unchanged_on_implies _ _ _ _ h' fun _ _ hb _ => h.valid hb)

theorem Grows.load (h : Grows m₁ m₂) {chunk : MemoryChunk} {ofs : Int} {v : Val}
    (hl : Mem.load chunk m₁ b ofs = some v) : Mem.load chunk m₂ b ofs = some v := by
  refine Mem.load_unchanged_on h (fun _ _ _ => ?_) hl
  exact Mem.perm_valid_block _ _ ofs .Cur .Readable
    ((Mem.load_valid_access _ _ _ _ _ hl).1 ofs
      (by have := size_chunk_pos chunk; omega))

theorem Grows.loadv (h : Grows m₁ m₂) {chunk : MemoryChunk} {a v : Val}
    (hl : Mem.loadv chunk m₁ a = some v) : Mem.loadv chunk m₂ a = some v := by
  cases a <;> try contradiction
  simp only [Mem.loadv] at hl ⊢
  split at hl
  · rename_i hc
    rw [if_pos hc]
    exact h.load hl
  · contradiction

theorem Grows.access (h : Grows m₁ m₂) {chunk : MemoryChunk} {ofs : Int} {p : Permission}
    (ha : Mem.valid_access m₁ chunk b ofs p) (hb : Mem.valid_block m₁ b) :
    Mem.valid_access m₂ chunk b ofs p :=
  ⟨fun i hi => Mem.perm_unchanged_on h hb (ha.1 i hi), ha.2⟩

/-- Allocation, a store in a block that is new since m₀, and freeing such
    blocks are the only memory operations of an activation. -/
theorem Grows.alloc (h : Grows m₁ m₂) {lo hi : Int} (ha : Mem.alloc m₂ lo hi = (m₃, b)) :
    Grows m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.alloc_unchanged_on _ ha)

theorem Grows.store (h : Grows m₁ m₂) {chunk : MemoryChunk} {ofs : Int} {v : Val}
    (hs : Mem.store chunk m₂ b ofs v = some m₃) (hb : ¬ Mem.valid_block m₁ b) : Grows m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.store_unchanged_on _ hs fun _ _ _ => hb)

theorem Grows.free (h : Grows m₁ m₂) {lo hi : Int}
    (hs : Mem.free m₂ b lo hi = some m₃) (hb : ¬ Mem.valid_block m₁ b) : Grows m₁ m₃ :=
  Mem.unchanged_on_trans h (Mem.free_unchanged_on _ hs fun _ _ _ => hb)

theorem Grows.free_list (h : Grows m₁ m₂) {xs : List (Block × Int × Int)}
    (hs : Mem.free_list m₂ xs = some m₃) (hb : ∀ x ∈ xs, ¬ Mem.valid_block m₁ x.1) :
    Grows m₁ m₃ := by
  induction xs generalizing m₂ with
  | nil => cases hs; exact h
  | cons x xs ih =>
    obtain ⟨b, lo, hi⟩ := x
    rw [Mem.free_list] at hs
    cases hf : Mem.free m₂ b lo hi <;> rw [hf] at hs
    · contradiction
    exact ih (h.free hf (hb _ (.head _))) hs fun x hx => hb x (.tail _ hx)

/-- The environment owns freeable, pairwise distinct int blocks, none of
    which existed in m₀. This is what a running activation maintains. -/
structure Owned (e : Csem.env) (m₀ m : Mem) : Prop where
  frame : Frame e m
  fresh : ∀ i b ty, PTree.get i e = some (b, ty) → ¬ Mem.valid_block m₀ b
  grows : Grows m₀ m

variable {e : Csem.env} {m₀ : Mem}

theorem frame_grow (h : Frame e m) (hg : Grows m m₁) : Frame e m₁ := by
  refine ⟨fun i b ty hi => ?_, h.unique⟩
  obtain ⟨ht, ha⟩ := h.access i b ty hi
  exact ⟨ht, hg.access ha
    (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_freeable_any _ _ _ _ _ ha))⟩

theorem Owned.grow (h : Owned e m₀ m) (hg : Grows m m₁) : Owned e m₀ m₁ :=
  ⟨frame_grow h.frame hg, h.fresh, h.grows.trans hg⟩

theorem Owned.empty (m : Mem) : Owned Csem.empty_env m m :=
  ⟨Frame.empty m, by simp [Csem.empty_env, PTree.gempty], Grows.refl m⟩

theorem Owned.add (h : Owned e m₀ m) (i : Ident) (ha : Mem.alloc m 0 4 = (m₁, b)) :
    Owned (PTree.set i (b, type_int32s) e) m₀ m₁ := by
  refine ⟨h.frame.add i ha, ?_, h.grows.alloc ha⟩
  intro j c ty hj
  by_cases he : j = i
  · subst j
    rw [PTree.gss] at hj
    cases hj
    exact fun hb => Mem.fresh_block_alloc _ _ _ _ _ ha (h.grows.valid hb)
  · rw [PTree.gso _ _ _ _ he] at hj
    exact h.fresh j c ty hj

/-- Storing in one of the owned blocks. -/
theorem Owned.store (h : Owned e m₀ m) {i : Ident} {v : Val} {ty : Ctypes.type}
    (hi : PTree.get i e = some (b, ty)) (hs : Mem.store .Mint32 m b 0 v = some m₁) :
    Owned e m₀ m₁ := by
  refine ⟨⟨fun j c ty' hj => ?_, h.frame.unique⟩, h.fresh, h.grows.store hs (h.fresh _ _ _ hi)⟩
  obtain ⟨ht, ha⟩ := h.frame.access j c ty' hj
  exact ⟨ht, Mem.store_valid_access_1 _ _ _ _ _ _ hs _ _ _ _ ha⟩

/-- Leaving the function. The caller's memory is intact afterwards. -/
theorem Owned.release (h : Owned e m₀ m) (ge : Csem.genv) :
    ∃ m', Mem.free_list m (Csem.blocks_of_env ge e) = some m' ∧ Grows m₀ m' := by
  obtain ⟨m', hf⟩ := h.frame.release ge
  refine ⟨m', hf, h.grows.free_list hf ?_⟩
  intro x hx
  obtain ⟨⟨i, b, ty⟩, hm, rfl⟩ := List.mem_map.mp hx
  exact h.fresh i b ty (PTree.elements_complete e i _ hm)

/-- Allocation of a whole declaration list. Exactly the declared names
    and the previous ones are bound afterwards. -/
theorem Owned.alloc (h : Owned e m₀ m) (ge : Csem.genv) (Γ : Scope) :
    let (e', m') := Cexec.do_alloc_variables ge e m (variables Γ)
    Owned e' m₀ m' ∧
      (∀ i, i ∈ Γ.map Prod.snd ∨ (∃ b, PTree.get i e = some (b, type_int32s)) →
        ∃ b, PTree.get i e' = some (b, type_int32s)) ∧
      ∀ i, i ∉ Γ.map Prod.snd → PTree.get i e = none → PTree.get i e' = none := by
  induction Γ generalizing e m with
  | nil => exact ⟨h, fun _ hi => hi.resolve_left (by simp), fun _ _ he => he⟩
  | cons p Γ ih =>
    obtain ⟨id, i⟩ := p
    let b := (Mem.alloc m 0 4).2
    have ha := h.add (m₁ := (Mem.alloc m 0 4).1) (b := b) i rfl
    obtain ⟨hf, hi, hn⟩ := ih ha
    refine ⟨hf, ?_, ?_⟩
    · intro j hj
      apply hi
      by_cases he : j = i
      · subst j
        exact .inr ⟨b, PTree.gss _ _ _⟩
      · rw [PTree.gso _ _ _ _ he]
        simpa [he] using hj
    · intro j hj he
      simp only [List.map_cons, List.mem_cons, not_or] at hj
      exact hn j hj.2 (by rw [PTree.gso _ _ _ _ hj.1]; exact he)

end LCC.Cfrontend.C2CProof.Calls
