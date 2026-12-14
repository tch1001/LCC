import LCC.Cparser.ElabLoopAdequacy

namespace LCC.Cparser.ElabProof.Loops

#print axioms Exec.realized
#print axioms ExecList.realized
#print axioms Terminates.realized
#print axioms exec_iff
#print axioms execList_iff
#print axioms terminates_iff
#print axioms Exec.unique
#print axioms ExecList.unique
#print axioms Terminates.unique

/-- An unconditional continue in an infinite loop has no finite derivation.
    This checks all budgets, in contrast to a single failed execution. -/
example (ρ : SourceStore) (l : loc) (x : Flow) :
    ¬ Exec ρ (.FOR none none none (.CONTINUE l) l) x := by
  intro h
  obtain ⟨n, r⟩ := h.realized
  induction n with
  | zero => contradiction
  | succ n ih =>
      apply ih
      cases n with
      | zero => contradiction
      | succ n => exact r

/-- Falling out of an empty main always terminates. -/
example {src} (h : sourceBody src = some []) (x : Int32) :
    Terminates src x ↔ x = I32.zero := by
  have implicit : Terminates src I32.zero := .implicit h .nil
  exact ⟨fun other => other.unique implicit, fun eq => eq.symm ▸ implicit⟩

end LCC.Cparser.ElabProof.Loops
