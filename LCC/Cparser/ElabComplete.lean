/-
  Completeness of the Elab checker relative to the declarative fragment.
  These implications start from typing derivations. They make no assumption
  that all of Elab's outputs have such derivations.
-/
import LCC.Cparser.ElabProof

namespace LCC.Cparser.ElabProof

theorem Update.checked {Γ s t} (h : Update Γ s t) : checkUpdate Γ s t = some ⟨h⟩ := by
  cases h with
  | assignment op bound he => simp [checkUpdate, verify, op, bound, checkExpr_complete he]
  | step op bound => simp [checkUpdate, verify, op, bound]

theorem TypedInit.checked {Γ s t} (h : TypedInit Γ s t) : checkInit Γ s t = some ⟨h⟩ := by
  cases h with
  | uninitialized => rfl
  | single he => simp [checkInit, checkExpr_complete he]

mutual
  theorem TypedArm.checked {Γ s t} (h : TypedArm Γ s t) : checkArm Γ s t = some ⟨h⟩ := by
    cases h with
    | skip | stop => rw [checkArm]
    | ret he => simp [checkArm, checkExpr_complete he]
    | pure he =>
        rw [checkArm]
        split <;> simp [checkExpr_complete he]
    | update hu => simp [checkArm, hu.checked]
    | label he val range hs =>
        simp [checkArm, checkExpr_complete he, verify, val, range, hs.checked]
    | fallback hs => simp [checkArm, hs.checked]
    | block hb => simp [checkArm, hb.checked]

  theorem TypedArms.checked {Γ ss ts} (h : TypedArms Γ ss ts) :
      checkArms Γ ss ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkArms]
    | cons hs ht => simp [checkArms, hs.checked, ht.checked]
end

mutual
  theorem TypedStmt.checked {Γ s t Δ} (h : TypedStmt Γ s t Δ) :
      checkStmt Γ s t = some ⟨Δ, h⟩ := by
    cases h with
    | skip => rw [checkStmt]
    | ret he => simp [checkStmt, checkExpr_complete he]
    | pure he =>
        rw [checkStmt]
        split <;> simp [checkExpr_complete he]
    | update hu => simp [checkStmt, hu.checked]
    | decl same fresh hi => simp [checkStmt, verify, same, fresh, hi.checked]
    | ite he ha ea hb eb =>
        simp [checkStmt, checkExpr_complete he, ha.checked, verify, ea, hb.checked, eb]
    | ifOnly he ha ea =>
        simp [checkStmt, checkExpr_complete he, ha.checked, verify, ea]
    | switch he unique hb =>
        simp [checkStmt, checkExpr_complete he, verify, unique, hb.checked]
    | block hb bs => simp [checkStmt, hb.checked, verify, bs]

  theorem TypedBlock.checked {Γ ss ts Δ} (h : TypedBlock Γ ss ts Δ) :
      checkBlock Γ ss ts = some ⟨Δ, h⟩ := by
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
  ⟨fun ok => (validate_sound ok).1, validate_complete⟩

/-- Successful checked execution is exactly a successful real run and
    diagnostic checkpoint producing a declaratively typed translation of
    a source program with a defined signed-int return observation. -/
theorem checkedElab_iff {src initial ds p v} :
    checkedElab src initial ds = some (p, v) ↔
      (∃ final ds' ds'',
        Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
        Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
      TypedProgram src p ∧ evalProgram src = some v := by
  constructor
  · intro h
    obtain ⟨run, typed, val, _⟩ := checkedElab_sound h
    exact ⟨run, typed, val⟩
  · rintro ⟨⟨_, _, _, runEq, diag⟩, typed, val⟩
    rw [typed.eval_eq] at val
    simp [checkedElab, runEq, diag, validate_complete typed, val, guard]

end LCC.Cparser.ElabProof
