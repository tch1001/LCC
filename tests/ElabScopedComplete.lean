import LCC.Cparser.ElabScopedComplete

namespace LCC.Cparser.ElabProof.Loops.Scoped

#print axioms Declaration.checked
#print axioms TypedStmt.checked
#print axioms TypedBlock.checked
#print axioms validate_iff
#print axioms checkedElab_iff
#print axioms checkedElab_terminates_iff
#print axioms shared_observation

/-- A derivation is stable across any budget above its witness. -/
example {n m src initial ds p v} (a : checkedElab n src initial ds = some (p, v))
    (le : n ≤ m) : checkedElab m src initial ds = some (p, v) := by
  obtain ⟨r, t, e⟩ := checkedElab_iff.mp a
  exact checkedElab_iff.mpr ⟨r, t, evalProgram_mono e le⟩

end LCC.Cparser.ElabProof.Loops.Scoped
