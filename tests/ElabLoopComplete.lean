import LCC.Cparser.ElabLoopComplete

namespace LCC.Cparser.ElabProof.Loops

#print axioms Action.checked
#print axioms Test.checked
#print axioms TypedStmt.checked
#print axioms TypedBlock.checked
#print axioms validate_iff
#print axioms checkedElab_iff
#print axioms checkedElab_mono

/-- A rejection rules out any derivation in the checker grammar. -/
example {src p} (bad : validate src p = false) : ¬ TypedProgram src p := by
  intro typed
  rw [validate_complete typed] at bad
  contradiction

/-- All accepted budgets share one result and one typed output. -/
example {n m src initial ds p q x y} (a : checkedElab n src initial ds = some (p, x))
    (b : checkedElab m src initial ds = some (q, y)) : p = q ∧ x = y := by
  have h := (checkedElab_mono a (Nat.le_max_left n m)).symm.trans
    (checkedElab_mono b (Nat.le_max_right n m))
  exact Prod.mk.inj (Option.some.inj h)

end LCC.Cparser.ElabProof.Loops
