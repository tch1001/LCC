import LCC.Cparser.ElabLoopStmtProof

namespace LCC.Cparser.ElabProof.Loops

#print axioms Action.preserve
#print axioms TypedBlock.stable
#print axioms Aligned.seq
#print axioms Aligned.repeat
#print axioms Aligned.closeScope
#print axioms TypedStmt.preserve
#print axioms TypedBlock.preserve

/-- A top-level typed run cannot produce an uncaught jump. -/
example {Γ s t Δ n ρ σ τ} (typed : TypedStmt false Γ s t Δ) (env : MatchStore Γ ρ σ)
    (observed : run n ρ s = some (.continued τ)) : False := by
  have ok := typed.preserve n env
  rw [observed] at ok
  generalize CSemantics.TypedLoops.run n σ t = out at ok
  cases ok with
  | continued eq _ => contradiction

end LCC.Cparser.ElabProof.Loops
