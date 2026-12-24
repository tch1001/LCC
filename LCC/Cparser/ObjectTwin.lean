/-
  A new block and a part of an old one that hold the same bytes. This is the
  relation between a literal and the object it is assigned to, when the right
  side of a simulation writes to the object at once.
-/
import LCC.Cparser.ObjectScatter

namespace LCC.Mem

/-- `m'` is `m` with the bytes `vl` at `lo` in the block `b`. -/
structure Wrote (m : Mem) (b : Block) (lo : Int) (vl : List Memval) (m' : Mem) : Prop where
  blocks : m'.nextblock = m.nextblock
  access : m'.mem_access = m.mem_access
  contents : m'.mem_contents = PMap.set b (setN vl lo (PMap.get b m.mem_contents)) m.mem_contents

theorem store_wrote {m m' : Mem} {c : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (h : store c m b o v = some m') : Wrote m b o (encode_val c v) m' :=
  ⟨nextblock_store _ _ _ _ _ _ h, store_access _ _ _ _ _ _ h, store_mem_contents _ _ _ _ _ _ h⟩

theorem storebytes_wrote {m m' : Mem} {b : Block} {o : Int} {vl : List Memval}
    (h : storebytes m b o vl = some m') : Wrote m b o vl m' :=
  ⟨nextblock_storebytes _ _ _ _ _ h, storebytes_access _ _ _ _ _ h, storebytes_mem_contents _ _ _ _ _ h⟩

/-- `m'` is `m` except for what the block `b` holds. -/
structure Beside (b : Block) (m m' : Mem) : Prop where
  blocks : m'.nextblock = m.nextblock
  access : ∀ c, PMap.get c m'.mem_access = PMap.get c m.mem_access
  contents : ∀ c, c ≠ b → PMap.get c m'.mem_contents = PMap.get c m.mem_contents

/-- The blocks of `m` are still there, and only `b` may hold something else. -/
structure Kept (b : Block) (m m' : Mem) : Prop where
  blocks : ∀ c, valid_block m c → valid_block m' c
  access : ∀ c, valid_block m c → PMap.get c m'.mem_access = PMap.get c m.mem_access
  contents : ∀ c, valid_block m c → c ≠ b → PMap.get c m'.mem_contents = PMap.get c m.mem_contents

variable {a b c : Block} {lo : Int} {vl : List Memval} {m m₁ m₂ m' : Mem}

theorem Beside.refl (b : Block) (m : Mem) : Beside b m m := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Beside.trans (h : Beside b m m₁) (k : Beside b m₁ m₂) : Beside b m m₂ :=
  ⟨k.blocks.trans h.blocks, fun c => (k.access c).trans (h.access c), fun c hc => (k.contents c hc).trans (h.contents c hc)⟩

theorem Wrote.beside (h : Wrote m b lo vl m') : Beside b m m' :=
  ⟨h.blocks, fun c => by rw [h.access], fun c hc => by rw [h.contents, PMap.gso _ _ _ _ hc]⟩

theorem Beside.held (h : Beside b m m') : Held (fun c _ => c ≠ b) m m' :=
  ⟨h.access, fun c o _ hc => by rw [h.contents c hc]⟩

theorem Beside.perm (h : Beside b m m') {c : Block} {o : Int} {k : PermKind} {p : Permission} :
    perm m' c o k p ↔ perm m c o k p := by unfold Mem.perm; rw [h.access]

theorem Kept.refl (b : Block) (m : Mem) : Kept b m m := ⟨fun _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Kept.trans (h : Kept b m m₁) (k : Kept b m₁ m₂) : Kept b m m₂ where
  blocks c hc := k.blocks c (h.blocks c hc)
  access c hc := (k.access c (h.blocks c hc)).trans (h.access c hc)
  contents c hc hb := (k.contents c (h.blocks c hc) hb).trans (h.contents c hc hb)

theorem Beside.kept (h : Beside b m m') : Kept b m m' where
  blocks c hc := by unfold valid_block; rw [h.blocks]; exact hc
  access c _ := h.access c
  contents c _ hb := h.contents c hb

/-- What is done to a new block does not change an old one. -/
theorem Kept.fresh {hi : Int} (ha : alloc m lo hi = (m₁, c)) (h : Kept c m₁ m₂) (b : Block) : Kept b m m₂ := by
  have hc : ∀ d, valid_block m d → d ≠ c := fun d hd e => fresh_block_alloc _ _ _ _ _ ha (e ▸ hd)
  have hr := alloc_result _ _ _ _ _ ha
  refine ⟨fun d hd => h.blocks d (valid_block_alloc _ _ _ _ _ ha d hd), fun d hd => ?_, fun d hd _ => ?_⟩
  · rw [h.access d (valid_block_alloc _ _ _ _ _ ha d hd), alloc_access _ _ _ _ _ ha, PMap.gso _ _ _ _ (hr ▸ hc d hd)]
  · rw [h.contents d (valid_block_alloc _ _ _ _ _ ha d hd) (hc d hd), alloc_contents _ _ _ _ _ ha,
      PMap.gso _ _ _ _ (hr ▸ hc d hd)]

theorem Kept.perm (h : Kept b m m') {c : Block} (hc : valid_block m c) {o : Int} {k : PermKind} {p : Permission} :
    perm m' c o k p ↔ perm m c o k p := by unfold Mem.perm; rw [h.access c hc]

/-- A block without a partner may change. -/
theorem Kept.inject {j : Val.Meminj} (hr : Renaming j) (h : Kept b m m₁) (hi : inject j m m') (hb : j b = none) :
    inject j m₁ m' := by
  have hv : ∀ {c c' d}, j c = some (c', d) → valid_block m c := fun hc => valid_block_inject_1 hc hi
  refine hr.inject ?_ ?_ ?_ hi.mi_mappedblocks ?_
  · intro c c' o k p hc hp
    simpa using perm_inject hc hi ((h.perm (hv hc)).mp hp)
  · intro c c' o hc hp
    have he : c ≠ b := fun e => by rw [e, hb] at hc; contradiction
    rw [h.contents c (hv hc) he]
    simpa using hi.mi_inj.mi_memval c o c' 0 hc ((h.perm (hv hc)).mp hp)
  · intro c hc
    exact hi.mi_freeblocks c fun hv => hc (h.blocks c hv)
  · intro c c' o k p hc hp
    rw [h.perm (hv hc), h.perm (hv hc)]
    exact hi.mi_perm_inv c o c' 0 k p hc (by simpa using hp)

/-- The bytes after a copy. -/
theorem get_setN_getN (c₁ : ZMap.t Memval) : ∀ (n : Nat) (p q : Int) (c₂ : ZMap.t Memval) (o : Int),
    ZMap.get o (setN (getN n p c₁) q c₂) = if q ≤ o ∧ o < q + n then ZMap.get (o - q + p) c₁ else ZMap.get o c₂
  | 0, p, q, c₂, o => by rw [if_neg (by omega)]; rfl
  | n+1, p, q, c₂, o => by
      simp only [getN, setN]
      rw [get_setN_getN c₁ n]
      by_cases h : q + 1 ≤ o ∧ o < q + 1 + n
      · rw [if_pos h, if_pos (by omega)]; congr 1; omega
      · rw [if_neg h]
        by_cases he : o = q
        · subst he; rw [ZMap.gss, if_pos (by omega)]; congr 1; omega
        · rw [ZMap.gso _ _ _ _ he, if_neg (by omega)]

end LCC.Mem

namespace LCC.Cparser.CSemantics.Objects.Temp
open Mem (perm valid_block Beside Kept Wrote)

/-- `b` is a block of `n` bytes that the right side does not have. -/
structure New (w : World) (b : Block) (n : Int) (m : Mem) : Prop where
  inj : Mem.inject w.map m w.right
  old : ∀ c, valid_block w.left c → valid_block m c
  fresh : w.map b = none
  valid : valid_block m b
  room : ∀ o k p, perm m b o k p → 0 ≤ o ∧ o < n

/-- The new block `b` of `n` bytes holds what `a` holds from `d` on. -/
structure Twin (w : World) (a b : Block) (d n : Int) (m m' : Mem) : Prop extends New w b n m where
  right : Beside a w.right m'
  same : ∀ o, 0 ≤ o → o < n → memval_inject w.map (ZMap.get o (PMap.get b m.mem_contents))
    (ZMap.get (o + d) (PMap.get a m'.mem_contents))

variable {w : World} {a b c : Block} {d n q : Int} {m m₁ m₂ m' m₁' : Mem} {vl vl' : List Memval}

theorem New.kept (h : New w b n m) (hk : Kept b m m₁) : New w b n m₁ where
  inj := hk.inject w.ren h.inj h.fresh
  old c hc := hk.blocks c (h.old c hc)
  fresh := h.fresh
  valid := hk.blocks b h.valid
  room o k p hp := h.room o k p ((hk.perm h.valid).mp hp)

/-- A block that was just made. -/
theorem New.alloc (h : New w b n m) {k : Int} (ha : Mem.alloc m 0 k = (m₁, c)) : New w c k m₁ where
  inj := (Kept.fresh ha (.refl c m₁) b).inject w.ren h.inj h.fresh
  old e he := Mem.valid_block_alloc _ _ _ _ _ ha e (h.old e he)
  fresh := h.inj.mi_freeblocks c (Mem.fresh_block_alloc _ _ _ _ _ ha)
  valid := Mem.valid_new_block _ _ _ _ _ ha
  room o p' p hp := by
    have := Mem.perm_alloc_inv _ _ _ _ _ ha _ _ _ _ hp
    rwa [if_pos rfl] at this

/-- Nothing is written to it yet. -/
theorem New.twin (h : New w c n m₁) {k : Int} (ha : Mem.alloc m 0 k = (m₁, c)) (hr : Beside a w.right m') (d : Int) :
    Twin w a c d n m₁ m' where
  toNew := h
  right := hr
  same o _ _ := by
    rw [Mem.alloc_contents _ _ _ _ _ ha, Mem.alloc_result _ _ _ _ _ ha, PMap.gss, ZMap.gi]
    exact .undef _

/-- The same bytes are written to both. -/
theorem Twin.write (h : Twin w a b d n m m') (hl : Wrote m b q vl m₁) (hr : Wrote m' a (q + d) vl' m₁')
    (hv : ListForall2 (memval_inject w.map) vl vl') : Twin w a b d n m₁ m₁' where
  toNew := h.toNew.kept hl.beside.kept
  right := h.right.trans hr.beside
  same o h₁ h₂ := by
    rw [hl.contents, hr.contents, PMap.gss, PMap.gss]
    exact Mem.setN_inject (fun o => 0 ≤ o ∧ o < n) d w.map hv q _ _ (fun o ho => h.same o ho.1 ho.2) o ⟨h₁, h₂⟩

/-- A part of the new block is copied from a newer block, which had its place
    in `a` before. -/
theorem Twin.copy {k : Int} (h : Twin w a b d n m m') (hk : Kept c m m₂) (hbc : b ≠ c)
    (hc : Twin w a c (q + d) k m₂ m₁')
    (ho : ∀ o, ¬ (q + d ≤ o ∧ o < q + d + k) →
      ZMap.get o (PMap.get a m₁'.mem_contents) = ZMap.get o (PMap.get a m'.mem_contents))
    (hl : Wrote m₂ b q (Mem.getN k.toNat 0 (PMap.get c m₂.mem_contents)) m₁) : Twin w a b d n m₁ m₁' where
  inj := hl.beside.kept.inject w.ren hc.inj h.fresh
  old c hc := hl.beside.kept.blocks c (hk.blocks c (h.old c hc))
  fresh := h.fresh
  valid := hl.beside.kept.blocks b (hk.blocks b h.valid)
  room o k p hp := h.room o k p ((hk.perm h.valid).mp (hl.beside.perm.mp hp))
  right := hc.right
  same o h₁ h₂ := by
    rw [hl.contents, PMap.gss, Mem.get_setN_getN]
    split
    · rename_i ho
      have := hc.same (o - q + 0) (by omega) (by omega)
      rwa [show o - q + 0 + (q + d) = o + d by omega] at this
    · rw [hk.contents b h.valid hbc, ho (o + d) (by omega)]
      exact h.same o h₁ h₂

end LCC.Cparser.CSemantics.Objects.Temp
