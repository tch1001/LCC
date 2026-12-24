/-
  A part of a memory: the bytes in a set `F` with their contents and
  permissions. If `F` has the header of a block, then all permissions of the
  block stay, because an operator may ask for them.
-/
import LCC.Cparser.ObjectMove
import LCC.Cparser.ObjectLocal

namespace LCC.Mem
open Cparser.CSemantics.Objects (margin)

open Classical in
/-- The permissions of the block `b` for the bytes in `F`. -/
noncomputable def keepBlock (F : Block → Int → Prop) (b : Block) (f : Int → PermKind → Option Permission) :
    Int → PermKind → Option Permission := fun o => if F b o ∨ F b (-margin) then f o else fun _ => none

noncomputable def pruneBlocks (F : Block → Int → Prop) : Nat → PMap.t (Int → PermKind → Option Permission) →
    PMap.t (Int → PermKind → Option Permission)
  | 0, a => a
  | n+1, a => PMap.set (Pos.ofNat2 (n + 1)) (keepBlock F (Pos.ofNat2 (n + 1)) (PMap.get (Pos.ofNat2 (n + 1)) a))
      (pruneBlocks F n a)

theorem get_pruneBlocks (F : Block → Int → Prop) (a : PMap.t (Int → PermKind → Option Permission)) (b : Block) :
    ∀ n, PMap.get b (pruneBlocks F n a) = if b.toNat ≤ n then keepBlock F b (PMap.get b a) else PMap.get b a
  | 0 => by simp [pruneBlocks, Nat.ne_of_gt b.toNat_pos]
  | n+1 => by
      simp only [pruneBlocks, PMap.gsspec, get_pruneBlocks F a b n]
      by_cases h : b = Pos.ofNat2 (n + 1)
      · have : b.toNat = n + 1 := by rw [h]; exact Pos.toNat_ofNat2 _ (by omega)
        rw [if_pos h, if_pos (by omega), h]
      · have : b.toNat ≠ n + 1 := fun he => h (by rw [← he, Pos.ofNat2_toNat])
        rw [if_neg h]
        congr 1
        exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem get_prune (F : Block → Int → Prop) (m : Mem) (b : Block) :
    PMap.get b (pruneBlocks F m.nextblock.toNat m.mem_access) = keepBlock F b (PMap.get b m.mem_access) := by
  rw [get_pruneBlocks]
  split
  · rfl
  · rw [noaccess (m := m) (b := b) fun h => ‹¬ _› (Nat.le_of_lt h)]
    funext o; unfold keepBlock; split <;> rfl

noncomputable def prune (F : Block → Int → Prop) (m : Mem) : Mem where
  mem_contents := (mask F m).mem_contents
  mem_access := pruneBlocks F m.nextblock.toNat m.mem_access
  nextblock := m.nextblock
  access_max b o := by
    rw [get_prune]; unfold keepBlock
    split
    · exact m.access_max b o
    · trivial
  nextblock_noaccess b o k h := by
    rw [get_prune]; unfold keepBlock
    split
    · exact m.nextblock_noaccess b o k h
    · rfl
  contents_default := (mask F m).contents_default

variable {F : Block → Int → Prop} {m : Mem} {b : Block} {o : Int} {k : PermKind} {p : Permission}

theorem prune_perm : perm (prune F m) b o k p ↔ (F b o ∨ F b (-margin)) ∧ perm m b o k p := by
  unfold perm
  change perm_order' (PMap.get b (pruneBlocks F m.nextblock.toNat m.mem_access) o k) p ↔ _
  rw [get_prune]; unfold keepBlock
  split
  · exact ⟨fun h => ⟨‹_›, h⟩, fun h => h.2⟩
  · exact ⟨fun h => h.elim, fun h => (‹¬ _› h.1).elim⟩

theorem prune_agree (F : Block → Int → Prop) (m : Mem) : Agree F m (prune F m) where
  next := rfl
  byte b o h := by
    change PMap.get b (pruneBlocks F m.nextblock.toNat m.mem_access) o = _
    rw [get_prune]; exact if_pos (.inl h)
  block b h := by
    change PMap.get b (pruneBlocks F m.nextblock.toNat m.mem_access) = _
    rw [get_prune]; funext o; exact if_pos (.inr h)
  contents := (mask_agree F m).contents

/-- A part of a memory injects into a memory that has these bytes, renamed. -/
theorem prune_inject {j : Val.Meminj} (hr : Renaming j) {m' : Mem}
    (hp : ∀ b b' o k p, j b = some (b', 0) → F b o ∨ F b (-margin) → perm m b o k p → perm m' b' o k p)
    (hc : ∀ b b' o, j b = some (b', 0) → perm m b o .Cur .Readable → F b o →
      memval_inject j (ZMap.get o (PMap.get b m.mem_contents)) (ZMap.get o (PMap.get b' m'.mem_contents)))
    (hf : ∀ b, ¬ valid_block m b → j b = none)
    (hm : ∀ b b' d, j b = some (b', d) → valid_block m' b')
    (hi : ∀ b b' o k p, j b = some (b', 0) → F b o ∨ F b (-margin) → perm m' b' o k p →
      perm m b o k p ∨ ¬ perm m b o .Max .Nonempty) : inject j (prune F m) m' := by
  refine hr.inject (fun b b' o k p hb h => hp b b' o k p hb (prune_perm.mp h).1 (prune_perm.mp h).2)
    (fun b b' o hb h => ?_) hf hm fun b b' o k p hb h => ?_
  · have h := (prune_perm.mp h).2
    change memval_inject j (ZMap.get o (PMap.get b (mask F m).mem_contents)) _
    rw [mask_get (perm_valid_block _ _ _ _ _ h)]
    split
    · exact hc b b' o hb h ‹_›
    · exact .undef _
  · by_cases hF : F b o ∨ F b (-margin)
    · exact (hi b b' o k p hb hF h).imp (fun h => prune_perm.mpr ⟨hF, h⟩) (mt fun h => (prune_perm.mp h).2)
    · exact .inr fun h => hF (prune_perm.mp h).1

end LCC.Mem
