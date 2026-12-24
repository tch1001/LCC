/-
  Lifetimes of local objects within the CompCert memory model.

  All local objects of a function get their block when the function is
  entered. `renew` starts the lifetime of one of them: it has full
  permissions and no contents. `retire` ends it: the permissions go away
  and stored pointers to the object become indeterminate. Both keep the
  other blocks. The two operations only serve source trees with blocks.
-/
import LCC.Common.Memory

namespace LCC.Mem

/-- Block `b` holds a new object of `sz` bytes without contents. -/
def renew (m : Mem) (b : Block) (sz : Int) : Mem :=
  if hv : valid_block m b then
    { mem_contents := PMap.set b (ZMap.init .Undef) m.mem_contents
      mem_access := PMap.set b
        (fun ofs _ => if 0 ≤ ofs ∧ ofs < sz then some .Freeable else none) m.mem_access
      nextblock := m.nextblock
      access_max := by
        intro c ofs
        rw [PMap.gsspec]
        split
        · dsimp only; split
          · exact .perm_refl _
          · trivial
        · exact m.access_max c ofs
      nextblock_noaccess := by
        intro c ofs k h
        rw [PMap.gsspec]
        split
        · rename_i he; exact absurd (he ▸ hv) h
        · exact m.nextblock_noaccess c ofs k h
      contents_default := by
        intro c
        rw [PMap.gsspec]
        split
        · rfl
        · exact m.contents_default c }
  else m

/-- A stored pointer into block `b` becomes indeterminate. -/
def forget (b : Block) : Memval → Memval
  | .Fragment (.Vptr c o) q n => if c = b then .Undef else .Fragment (.Vptr c o) q n
  | v => v

/-- The object in block `b` is gone. -/
def retire (m : Mem) (b : Block) : Mem where
  mem_contents := PMap.map (ZMap.map (forget b)) m.mem_contents
  mem_access := PMap.set b (fun _ _ => none) m.mem_access
  nextblock := m.nextblock
  access_max := by
    intro c ofs
    rw [PMap.gsspec]
    split
    · trivial
    · exact m.access_max c ofs
  nextblock_noaccess := by
    intro c ofs k h
    rw [PMap.gsspec]
    split
    · rfl
    · exact m.nextblock_noaccess c ofs k h
  contents_default := by
    intro c
    rw [PMap.gmap]
    change forget b (PMap.get c m.mem_contents).1 = .Undef
    rw [m.contents_default c]
    rfl

@[simp] theorem nextblock_renew (m : Mem) (b : Block) (sz : Int) :
    (renew m b sz).nextblock = m.nextblock := by unfold renew; split <;> rfl

@[simp] theorem nextblock_retire (m : Mem) (b : Block) : (retire m b).nextblock = m.nextblock := rfl

theorem perm_renew {m : Mem} {b c : Block} {sz ofs : Int} {k : PermKind} {p : Permission}
    (h : perm (renew m b sz) c ofs k p) : (c = b ∧ 0 ≤ ofs ∧ ofs < sz) ∨ perm m c ofs k p := by
  unfold renew at h
  split at h
  · unfold perm at h
    dsimp only at h
    rw [PMap.gsspec] at h
    split at h
    · dsimp only at h; split at h
      · rename_i hc hr; exact .inl ⟨hc, hr⟩
      · contradiction
    · exact .inr h
  · exact .inr h

/-- The new object can be read, written and freed. -/
theorem renew_perm {m : Mem} {b : Block} (hv : valid_block m b) {sz ofs : Int} (h : 0 ≤ ofs ∧ ofs < sz)
    (k : PermKind) (p : Permission) : perm (renew m b sz) b ofs k p := by
  simp only [renew, hv, dif_pos, perm, PMap.gss, h, and_self, if_true]
  exact .perm_F_any p

theorem perm_retire {m : Mem} {b c : Block} {ofs : Int} {k : PermKind} {p : Permission} :
    perm (retire m b) c ofs k p ↔ c ≠ b ∧ perm m c ofs k p := by
  simp only [retire, perm, PMap.gsspec]
  split
  · rename_i h; simp [h, perm_order']
  · rename_i h; simp [h]

theorem forget_inject {j : Val.Meminj} {b : Block} {v w : Memval} (h : memval_inject j v w) :
    memval_inject j (forget b v) w := by
  unfold forget
  split
  · split
    · exact .undef _
    · exact h
  · exact h

/-- Block `b` is an object of a function: it has no bytes before its start, and its first `n` bytes can be
    freed. A block from `malloc` has a header before its start. -/
structure Owns (m : Mem) (b : Block) (n : Int) : Prop where
  start : ∀ o, o < 0 → ¬ perm m b o .Max .Nonempty
  own : ∀ o, 0 ≤ o → o < n → perm m b o .Cur .Freeable

theorem Owns.of_iff {m m' : Mem} {b : Block} {n : Int} (h : Owns m b n)
    (hp : ∀ o k p, perm m' b o k p ↔ perm m b o k p) : Owns m' b n :=
  ⟨fun o ho h' => h.start o ho ((hp _ _ _).mp h'), fun o h₁ h₂ => (hp _ _ _).mpr (h.own o h₁ h₂)⟩

theorem owns_alloc {m m' : Mem} {b : Block} {n : Int} (h : alloc m 0 n = (m', b)) : Owns m' b n :=
  ⟨fun _ ho hp => by have := perm_alloc_3 _ _ _ _ _ h _ _ _ hp; omega,
    fun _ h₁ h₂ => perm_alloc_2 _ _ _ _ _ h _ _ ⟨h₁, h₂⟩⟩

theorem Owns.alloc {m m' : Mem} {b c : Block} {n lo hi : Int} (h : Owns m b n) (hv : valid_block m b)
    (ha : Mem.alloc m lo hi = (m', c)) : Owns m' b n :=
  h.of_iff fun _ _ _ => ⟨fun hp => perm_alloc_4 _ _ _ _ _ ha _ _ _ _ hp fun he =>
    fresh_block_alloc _ _ _ _ _ ha (he ▸ hv), perm_alloc_1 _ _ _ _ _ ha _ _ _ _⟩

/-- Every block keeps its offsets, and no two blocks become one. -/
structure Renaming (j : Val.Meminj) : Prop where
  delta : ∀ {b b' d}, j b = some (b', d) → d = 0
  inj : ∀ {b c b' d e}, j b = some (b', d) → j c = some (b', e) → b = c

theorem Renaming.empty : Renaming fun _ => none :=
  ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- An injection by a renaming, from the three conditions that remain. -/
theorem Renaming.inject {j : Val.Meminj} (hr : Renaming j) {m m' : Mem}
    (hp : ∀ b b' ofs k p, j b = some (b', 0) → perm m b ofs k p → perm m' b' ofs k p)
    (hc : ∀ b b' ofs, j b = some (b', 0) → perm m b ofs .Cur .Readable →
      memval_inject j (ZMap.get ofs (PMap.get b m.mem_contents))
        (ZMap.get ofs (PMap.get b' m'.mem_contents)))
    (hf : ∀ b, ¬ valid_block m b → j b = none)
    (hm : ∀ b b' d, j b = some (b', d) → valid_block m' b')
    (hi : ∀ b b' ofs k p, j b = some (b', 0) → perm m' b' ofs k p →
      perm m b ofs k p ∨ ¬ perm m b ofs .Max .Nonempty) : Mem.inject j m m' where
  mi_inj := {
    mi_perm := fun b b' d ofs k p h hp' => by
      cases hr.delta h
      simpa using hp b b' ofs k p h hp'
    mi_align := fun b b' d ofs sz p h _ _ => by cases hr.delta h; exact Int.dvd_zero _
    mi_memval := fun b ofs b' d h hp' => by
      cases hr.delta h
      simpa using hc b b' ofs h hp' }
  mi_freeblocks := hf
  mi_mappedblocks := hm
  mi_no_overlap := fun b₁ b₁' d₁ b₂ b₂' d₂ o₁ o₂ hne h₁ h₂ _ _ =>
    .inl fun he => hne (hr.inj h₁ (he ▸ h₂))
  mi_representable := fun b b' d ofs h _ => by
    cases hr.delta h
    have := I64.unsigned_range_2 ofs
    exact ⟨Int.le_refl 0, by simpa [POfs.unsigned] using this.1, by simpa [POfs.unsigned, POfs.max_unsigned] using this.2⟩
  mi_perm_inv := fun b ofs b' d k p h hp' => by
    cases hr.delta h
    exact hi b b' ofs k p h (by simpa using hp')

variable {j : Val.Meminj} {m m' : Mem} {b b' : Block} {sz : Int}

/-- The source starts a lifetime. The target already owns the object. -/
theorem renew_inject (hr : Renaming j) (h : inject j m m') (hj : j b = some (b', 0))
    (hp : ∀ ofs, 0 ≤ ofs → ofs < sz → perm m' b' ofs .Cur .Freeable) :
    inject j (renew m b sz) m' := by
  have hv := valid_block_inject_1 hj h
  have hk : ∀ ofs, 0 ≤ ofs → ofs < sz → ∀ k p, perm m' b' ofs k p := by
    intro ofs h₁ h₂ k p
    refine perm_implies _ _ _ _ _ _ ?_ (.perm_F_any p)
    cases k with
    | Cur => exact hp ofs h₁ h₂
    | Max => exact perm_cur_max _ _ _ _ (hp ofs h₁ h₂)
  refine hr.inject ?_ ?_ ?_ ?_ ?_
  · intro c c' ofs k p hc hp'
    rcases perm_renew hp' with ⟨rfl, h₁, h₂⟩ | hp'
    · rw [hj] at hc; cases hc; exact hk ofs h₁ h₂ k p
    · simpa using perm_inject hc h hp'
  · intro c c' ofs hc hp'
    by_cases he : c = b
    · subst he
      simp only [renew, hv, dif_pos, PMap.gss, ZMap.gi]
      exact .undef _
    · rcases perm_renew hp' with ⟨he', _⟩ | hp'
      · exact absurd he' he
      · simp only [renew, hv, dif_pos, PMap.gso _ _ _ _ he]
        simpa using h.mi_inj.mi_memval c ofs c' 0 hc hp'
  · intro c hc
    exact h.mi_freeblocks c (by simpa [valid_block] using hc)
  · exact h.mi_mappedblocks
  · intro c c' ofs k p hc hp'
    by_cases he : c = b
    · subst he
      by_cases ho : 0 ≤ ofs ∧ ofs < sz
      · exact .inl (renew_perm hv ho k p)
      · refine .inr fun hn => ?_
        simp only [renew, hv, dif_pos, perm, PMap.gss, ho, if_false] at hn
        exact hn
    · have := h.mi_perm_inv c ofs c' 0 k p hc (by simpa using hp')
      simp only [renew, hv, dif_pos, perm, PMap.gso _ _ _ _ he] at this ⊢
      exact this

/-- The source ends a lifetime. The target may keep the object. -/
theorem retire_inject (hr : Renaming j) (h : inject j m m') (b : Block) :
    inject j (retire m b) m' := by
  refine hr.inject ?_ ?_ ?_ ?_ ?_
  · intro c c' ofs k p hc hp
    simpa using perm_inject hc h (perm_retire.mp hp).2
  · intro c c' ofs hc hp
    simp only [retire, PMap.gmap, ZMap.gmap]
    exact forget_inject (by simpa using h.mi_inj.mi_memval c ofs c' 0 hc (perm_retire.mp hp).2)
  · intro c hc
    exact h.mi_freeblocks c hc
  · exact h.mi_mappedblocks
  · intro c c' ofs k p hc hp
    simp only [perm_retire]
    rcases h.mi_perm_inv c ofs c' 0 k p hc (by simpa using hp) with hp | hp
    · by_cases he : c = b
      · exact .inr fun h => h.1 he
      · exact .inl ⟨he, hp⟩
    · exact .inr fun h => hp h.2

end LCC.Mem
