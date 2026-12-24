/-
  Axioms of the locality theorems for objects in memory, and one use:
  two operands without calls and without a conflict can change places.
-/
import LCC.Cparser.ObjectMove

open LCC LCC.Cparser LCC.Cparser.CSemantics.Objects

#print axioms eval_local
#print axioms evalArgs_local
#print axioms run_local
#print axioms resume_local
#print axioms runFun_local
#print axioms call_local
#print axioms Mem.mask_agree
#print axioms Mem.mask_inject
#print axioms After.moved

/-- The second operand has the same result in front of the first one, if that one makes no new block. -/
example {α β : Type} {c : Mem → Option (Out α)} {d : Mem → Option (Out β)} (hc : Local c) (hd : Local d)
    {m m₁ m₂ : Mem} {a : α} {b : β} {X Y : Log} (h : c m = some (a, m₁, X)) (k : d m₁ = some (b, m₂, Y))
    (hn : m₁.nextblock = m.nextblock) (hp : apart X Y) : ∃ m', d m = some (b, m', Y) := by
  have f := After.frame hc h (Pos.le_refl _)
  have he : ∀ b, PMap.get b m.mem_access = PMap.get b m₁.mem_access := fun b => by
    by_cases hb : Mem.valid_block m b
    · exact (f.access b hb).symm
    · funext o k
      rw [m.nextblock_noaccess b o k hb, m₁.nextblock_noaccess b o k (by rw [hn]; exact hb)]
  have ha : Mem.Agree (Reads Y) m₁ m := ⟨hn.symm, he, fun b o hb hr =>
    (f.contents b o (by have := Mem.perm_valid_block _ _ _ _ _ hb; unfold Mem.valid_block at this; rwa [hn] at this) fun hw =>
      ((apart_bytes hp).1 hw).1 hr).symm⟩
  obtain ⟨m', h, _⟩ := (hd _ _ _ _ k).2.2.2.2.2 _ _ ha (fun _ _ h => h)
    (fun _ _ h => absurd h Writes.nil)
  exact ⟨m', h⟩
