/- Allocation on one side of a memory injection. A new source block may be
   mapped into an existing target block. -/
import LCC.ARM.Injection

namespace LCC.ARM

variable {j : Meminj} {m m' tm tm' : Mem} {b b₂ : Block} {d lo hi : Int}

private theorem alloc_blank (a : Mem.alloc m lo hi = (m', b)) :
    ∃ x, Mem.alloc (blank m) lo hi = (x, b) ∧ x.mem_access = m'.mem_access ∧
      x.nextblock = m'.nextblock := by
  unfold Mem.alloc at a ⊢
  cases a
  exact ⟨_, rfl, rfl, rfl⟩

theorem cell_alloc (a : Mem.alloc m lo hi = (m', b)) {x : Block} (ne : x ≠ b) (o : Int) :
    cell m' x o = cell m x o := by
  rw [Mem.alloc_result _ _ _ _ _ a] at ne
  simp only [cell, Mem.alloc_contents _ _ _ _ _ a, PMap.gso _ _ _ _ ne]

theorem cell_alloc_new (a : Mem.alloc m lo hi = (m', b)) (o : Int) : cell m' b o = .Undef := by
  rw [cell, Mem.alloc_contents _ _ _ _ _ a, Mem.alloc_result _ _ _ _ _ a, PMap.gss]
  rfl

namespace Inject

theorem alloc_right (h : Inject j m tm) (a : Mem.alloc tm lo hi = (tm', b₂)) : Inject j m tm' := by
  refine ⟨Mem.alloc_right_inject h.shape a, ?_, h.representable⟩
  intro b ofs b' d map p
  rw [cell_alloc a]
  · exact h.contents b ofs b' d map p
  · rintro rfl
    exact Mem.fresh_block_alloc _ _ _ _ _ a (h.valid map).2

/-- The new source block becomes a part of an existing target block. -/
theorem alloc_left_mapped (h : Inject j m tm) (a : Mem.alloc m lo hi = (m', b))
    (valid : Mem.valid_block tm b₂) (hd : 0 ≤ d) (small : d ≤ I32.max_unsigned)
    (hlo : 0 ≤ lo) (hhi : hi + d ≤ I32.max_unsigned)
    (target : ∀ ofs k p, Mem.perm tm b₂ ofs k p → 0 ≤ ofs ∧ ofs < I32.max_unsigned)
    (perm : ∀ ofs k p, lo ≤ ofs → ofs < hi → Mem.perm tm b₂ (ofs + d) k p)
    (al : (8 : Int) ∣ d)
    (free : ∀ b d' ofs k p, j b = some (b₂, d') → Mem.perm m b ofs k p →
      lo + d ≤ ofs + d' → ofs + d' < hi + d → False) :
    ∃ j', Inject j' m' tm ∧ inject_incr j j' ∧ j' b = some (b₂, d) ∧ ∀ x, x ≠ b → j' x = j x := by
  obtain ⟨x, ax, acc, nxt⟩ := alloc_blank a
  have wide : I32.max_unsigned ≤ LCC.POfs.max_unsigned := by decide
  have bp : ∀ {y : Block} {o : Int} {k : PermKind} {p : Permission},
      Mem.perm (blank m) y o k p ↔ Mem.perm m y o k p := Iff.rfl
  obtain ⟨j', i, up, new, same⟩ := Mem.alloc_left_mapped_inject h.shape ax valid
      ⟨hd, Int.le_trans small wide⟩
      (fun o k p hp => .inr ⟨(target o k p hp).1, Int.lt_of_lt_of_le (target o k p hp).2 wide⟩)
      perm (Int.dvd_trans (min_safe_alignment_8 _) al)
      (fun b d' o k p map hp => free b d' o k p map (bp.mp hp))
  refine ⟨j', ⟨shape_congr i acc.symm nxt.symm rfl rfl, ?_, ?_⟩, up, new, same⟩
  · intro y o b' d' map p
    by_cases e : y = b
    · subst e
      rw [cell_alloc_new a]; exact .undef _
    · rw [same y e] at map
      rw [cell_alloc a e]
      exact (h.contents y o b' d' map (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ p e)).incr up
  · intro y b' d' o map p
    by_cases e : y = b
    · subst e
      rw [new] at map; cases map
      have q := p.imp (Mem.perm_alloc_3 _ _ _ _ _ a _ _ _) (Mem.perm_alloc_3 _ _ _ _ _ a _ _ _)
      have u := I32.unsigned_range o
      omega
    · rw [same y e] at map
      exact h.representable y b' d' o map
        (p.imp (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ · e) (Mem.perm_alloc_4 _ _ _ _ _ a _ _ _ _ · e))

end Inject
end LCC.ARM
