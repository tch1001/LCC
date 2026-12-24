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

#print axioms After.fresh

/-- The second operand has the same result in front of the first one, if that one makes no new block.
    It may give blocks back (`free`): the second operand does not touch these, and does not look at
    their permissions.
    One of the logs has no update (`plain`). Without this the statement is false since round 3: two
    calls that both do `g++;` have logs without a conflict, and the second one leaves another number
    in `g` when it runs first. -/
example {α β : Type} {c : Mem → Option (Out α)} {d : Mem → Option (Out β)} {calm : Calm}
    (hc : Local c calm) (hd : Local d calm)
    {m m₁ m₂ : Mem} {a : α} {b : β} {X Y : Log} (h : c m = some (a, m₁, X)) (k : d m₁ = some (b, m₂, Y))
    (hn : m₁.nextblock = m.nextblock) (hp : apart X Y) (hl : plain X = true ∨ plain Y = true) :
    ∃ m', d m = some (b, m', Y) ∧ Mem.Agree (Uses Y) m₂ m' := by
  have ha : Mem.Agree (Uses Y) m m₁ := ((hc m a m₁ X h).2.2.1 _ (Pos.le_refl _)).agree hn fun b o hu hw =>
    hu.elim ((apart_bytes hp).1 hw).1 (((apart_bytes hp).1 hw).2 hl)
  exact (hd _ _ _ _ k).2.2.2.2.2.1 _ _ ha.symm fun _ _ h => h
