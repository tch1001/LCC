/-
  A local computation in a memory with other block numbers. `Mem.mask F m`
  forgets the contents outside of `F`. If `F` has the bytes that a
  computation reads, then the computation does the same there, and the masked
  memory injects into every memory with the same bytes in `F`. The
  simulation (`Sim`) then carries the result over.
-/
import LCC.Cparser.ObjectLocalRun

namespace LCC
open Classical

/-- The contents at the offsets in `P`, and nothing elsewhere. -/
noncomputable def ZMap.mask (P : Int → Prop) (c : ZMap.t Memval) : ZMap.t Memval :=
  (.Undef, PTree.map (fun p v => if ∃ i, ZIndexed.index i = p ∧ P i then v else .Undef) c.2)

theorem ZMap.get_mask {P : Int → Prop} {c : ZMap.t Memval} (hc : c.1 = .Undef) (o : Int) :
    ZMap.get o (ZMap.mask P c) = if P o then ZMap.get o c else .Undef := by
  have hi : (∃ i, ZIndexed.index i = ZIndexed.index o ∧ P i) ↔ P o :=
    ⟨fun ⟨i, hi, hp⟩ => ZIndexed.index_injective hi ▸ hp, fun h => ⟨o, rfl, h⟩⟩
  simp only [ZMap.get, IMap.get, PMap.get, ZMap.mask, ZIndexed.type, PTree.gmap]
  cases PTree.get (ZIndexed.index o) c.2 with
  | none => simp only [Option.map_none, hc]; split <;> rfl
  | some v => simp only [Option.map_some, hi]

namespace Mem

/-- Mask the blocks up to a number. -/
noncomputable def maskBlocks (F : Block → Int → Prop) : Nat → PMap.t (ZMap.t Memval) →
    PMap.t (ZMap.t Memval)
  | 0, c => c
  | n+1, c =>
      let b := Pos.ofNat2 (n + 1)
      PMap.set b (ZMap.mask (F b) (PMap.get b c)) (maskBlocks F n c)

theorem get_maskBlocks (F : Block → Int → Prop) (c : PMap.t (ZMap.t Memval)) (b : Block) :
    ∀ n, PMap.get b (maskBlocks F n c) =
      if b.toNat ≤ n then ZMap.mask (F b) (PMap.get b c) else PMap.get b c
  | 0 => by simp [maskBlocks, Nat.ne_of_gt b.toNat_pos]
  | n+1 => by
      simp only [maskBlocks, PMap.gsspec, get_maskBlocks F c b n]
      by_cases h : b = Pos.ofNat2 (n + 1)
      · have : b.toNat = n + 1 := by rw [h]; exact Pos.toNat_ofNat2 _ (by omega)
        rw [if_pos h, if_pos (by omega), h]
      · have : b.toNat ≠ n + 1 := fun he => h (by rw [← he, Pos.ofNat2_toNat])
        rw [if_neg h]
        congr 1
        exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- `m` with contents only in the bytes in `F`. -/
noncomputable def mask (F : Block → Int → Prop) (m : Mem) : Mem where
  mem_contents := maskBlocks F m.nextblock.toNat m.mem_contents
  mem_access := m.mem_access
  nextblock := m.nextblock
  access_max := m.access_max
  nextblock_noaccess := m.nextblock_noaccess
  contents_default b := by
    rw [get_maskBlocks]
    split
    · rfl
    · exact m.contents_default b

variable {F : Block → Int → Prop} {m : Mem}

theorem mask_get {b : Block} (hb : valid_block m b) (o : Int) :
    ZMap.get o (PMap.get b (mask F m).mem_contents) =
      if F b o then ZMap.get o (PMap.get b m.mem_contents) else .Undef := by
  simp only [mask, get_maskBlocks, if_pos (Nat.le_of_lt hb)]
  exact ZMap.get_mask (m.contents_default b) o

theorem mask_agree (F : Block → Int → Prop) (m : Mem) : Agree F m (mask F m) :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun b o hb hF => by rw [mask_get (perm_valid_block _ _ _ _ _ hb), if_pos hF]⟩

/-- The masked memory injects into every memory with the renamed bytes of `F`. The conditions are
    those of `Renaming.inject`, but contents only matter in `F`. -/
theorem mask_inject {j : Val.Meminj} (hr : Renaming j) {m' : Mem}
    (hp : ∀ b b' ofs k p, j b = some (b', 0) → perm m b ofs k p → perm m' b' ofs k p)
    (hc : ∀ b b' ofs, j b = some (b', 0) → perm m b ofs .Cur .Readable → F b ofs →
      memval_inject j (ZMap.get ofs (PMap.get b m.mem_contents))
        (ZMap.get ofs (PMap.get b' m'.mem_contents)))
    (hf : ∀ b, ¬ valid_block m b → j b = none)
    (hm : ∀ b b' d, j b = some (b', d) → valid_block m' b')
    (hi : ∀ b b' ofs k p, j b = some (b', 0) → perm m' b' ofs k p →
      perm m b ofs k p ∨ ¬ perm m b ofs .Max .Nonempty) : inject j (mask F m) m' := by
  refine hr.inject hp (fun b b' o h hr => ?_) hf hm hi
  have hb := perm_valid_block m b o _ _ hr
  rw [mask_get hb]
  split
  · exact hc b b' o h hr ‹_›
  · exact .undef _

end Mem
end LCC

namespace LCC.Cparser.CSemantics.Objects
open Mem (Agree)

/-- The bytes in a log. -/
def Uses (X : Log) (b : Block) (o : Int) : Prop := Reads X b o ∨ Writes X b o

/-- A local computation with a counterpart in another memory. `w.left` only has to agree with `m`
    on what the computation reads and writes, for example `w.left = Mem.mask (Uses X) m`. -/
theorem After.moved {α β : Type} {c : Mem → Option (Out α)} {c' : Mem → Option (Out β)}
    (hc : Local c) {r : World → α → β → Prop} {w : World} {m m₁ : Mem} {a : α} {X : Log}
    (h : c m = some (a, m₁, X)) (hw : Agree (Uses X) m w.left)
    (hs : Sim w r (c w.left) (c' w.right)) :
    ∃ a' X' u, w ≤ u ∧ c' w.right = some (a', u.right, X') ∧ Agree (Uses X) m₁ u.left ∧
      LogRel u X X' ∧ r u a a' := by
  obtain ⟨m₂, h₂, ha⟩ := (hc m a m₁ X h).2.2.2.2.2.1 _ _ hw fun _ _ h => h
  obtain ⟨⟨a', m', X'⟩, h', u, hu, h₃, h₄, hX, hr⟩ := hs _ h₂
  dsimp only at h₃ h₄
  subst h₃ h₄
  exact ⟨a', X', u, hu, h', ha, hX, hr⟩

end LCC.Cparser.CSemantics.Objects
