/-
  Completeness for the declaratively typed fragment. A successful Elab
  run alone provides no typing derivation or termination guarantee.
-/
import LCC.Cparser.ElabComplete
import LCC.Cparser.ElabLoopProof

namespace LCC.Cparser.ElabProof.Loops

theorem Action.checked {Γ a b} (h : Action Γ a b) : checkAction Γ a b = some ⟨h⟩ := by
  cases h with
  | skip => rfl
  | pure he =>
      rw [checkAction]
      split <;> simp [checkExpr_complete he]
  | update hu => simp [checkAction, hu.checked]

theorem Test.checked {Γ a b} (h : Test Γ a b) : checkTest Γ a b = some ⟨h⟩ := by
  cases h with
  | always => rfl
  | expr he => simp [checkTest, checkExpr_complete he]

mutual
  theorem TypedStmt.checked {j Γ s t Δ} (h : TypedStmt j Γ s t Δ) :
      checkStmt j Γ s t = some ⟨Δ, h⟩ := by
    cases h with
    | skip | breakLoop | cont => rw [checkStmt]
    | ret he => simp [checkStmt, checkExpr_complete he]
    | computation ha => simp [checkStmt, ha.checked]
    | decl same fresh hi => simp [checkStmt, verify, same, fresh, hi.checked]
    | ite he ha ea hb eb =>
        simp [checkStmt, checkExpr_complete he, ha.checked, verify, ea, hb.checked, eb]
    | block hb bs => simp [checkStmt, hb.checked, verify, bs]
    | whileLoop he hb | doLoop he hb =>
        simp [checkStmt, checkExpr_complete he, hb.checked, verify]
    | @forLoop _ _ i _ _ _ _ _ _ _ _ _ hi hc hj hb =>
        cases i <;> simp [checkStmt, hi.checked, hc.checked, hj.checked, hb.checked, verify]
    | forDecl hb bs => simp [checkStmt, hb.checked, verify, bs]

  theorem TypedBlock.checked {j Γ ss ts Δ} (h : TypedBlock j Γ ss ts Δ) :
      checkBlock j Γ ss ts = some ⟨Δ, h⟩ := by
    cases h with
    | nil => rw [checkBlock]
    | cons hs ht => simp [checkBlock, hs.checked, ht.checked]
end

theorem validate_complete {src p} (h : TypedProgram src p) : validate src p = true := by
  cases h with
  | main hs ht hb bs =>
      unfold validate checkProgram
      split <;> simp_all [verify]
      subst_vars
      simp [hb.checked, bs]

theorem validate_iff {src p} : validate src p = true ↔ TypedProgram src p :=
  ⟨validate_typed, validate_complete⟩

/-- The result is characterized using the real Elab run, the diagnostic
    checkpoint, declarative typing and an independent source execution. -/
theorem checkedElab_iff {n src initial ds p v} :
    checkedElab n src initial ds = some (p, v) ↔
      (∃ final ds' ds'',
        Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
        Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
      TypedProgram src p ∧ evalProgram n src = some v := by
  constructor
  · intro h
    obtain ⟨run, typed, val, _⟩ := checkedElab_sound h
    exact ⟨run, typed, val⟩
  · rintro ⟨⟨_, _, _, runEq, diag⟩, typed, val⟩
    rw [typed.eval_eq] at val
    simp [checkedElab, runEq, diag, validate_complete typed, val, guard]

theorem checkedElab_mono {n m src initial ds p v}
    (ok : checkedElab n src initial ds = some (p, v)) (le : n ≤ m) :
    checkedElab m src initial ds = some (p, v) := by
  obtain ⟨a, b, v⟩ := checkedElab_iff.mp ok
  exact checkedElab_iff.mpr ⟨a, b, evalProgram_mono v le⟩

end LCC.Cparser.ElabProof.Loops
