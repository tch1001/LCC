import LCC.Driver.Integration.LoopDerivation

namespace LCC.Integration.LoopDerivationTests

open Cparser CSemantics CSemantics.Loops Cfrontend.C2CProof.Direct.Loops

variable (ρ σ τ : Store) (a : C.exp) (i j : C.stmt) (loc : C.location)

/-- A do-loop break bypasses even an undefined test. -/
example : Executes ρ (.mk (.Sdowhile (.mk .Sbreak loc) a) loc) (.normal ρ) :=
  .doExit _ _ (.stop _ _) (.stop _)

/-- On a one-iteration for loop with continue, the increment is observed
    in the final store, and the initializer does not run a second time. -/
example (hi : action ρ i = some σ) (hb : test σ a = some true)
    (hj : action σ j = some τ) (hc : test τ a = some false) :
    Executes ρ (.mk (.Sfor i a j (.mk .Scontinue loc)) loc) (.normal τ) := by
  have empty : action τ (.mk .Sskip loc) = some τ := by
    rw [action, evalStmt]
    rfl
  exact .forNext hi hb (.cont _ _) (.cont _) hj (.forFalse _ _ _ empty hc)

/-- Every derivable return is eventually found, independent of the
    frontend and of machine execution. -/
example {o : Flow} (h : Executes ρ i o) : ∃ k, ∀ n ≥ k, run n ρ i = some o := by
  obtain ⟨k, hk⟩ := h.complete
  exact ⟨k, fun _ => run_increase hk⟩

#print axioms CSemantics.Loops.run_sound
#print axioms Executes.complete
#print axioms executes_iff
#print axioms Executes.unique
#print axioms derives_iff
#print axioms Derives.unique
#print axioms InstalledProgram.derived
#print axioms LoopResult.derivation
#print axioms LoopResult.behaviors
#print axioms observeLoops_derives_iff
#print axioms checkLoopPrefix_complete

end LCC.Integration.LoopDerivationTests
