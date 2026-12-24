/-
  The checker for units accepts every pair of trees that has a typing
  derivation. A rejection therefore means that no derivation exists, not
  that the checker gave up. Nothing is claimed about untyped C programs.
-/
import LCC.Cparser.ElabFunProof
import LCC.Cparser.ElabLoopComplete

namespace LCC.Cparser.ElabProof.Functions

open CSemantics.Calls (Sigs functions)

variable {Δ : Sigs}

private theorem verified {P : Prop} [Decidable P] (h : P) : verify (P := P) = some ⟨h⟩ :=
  dif_pos h

mutual
  theorem TypedExpr.checked {Γ e t} (h : TypedExpr Δ Γ e t) : checkExpr Δ Γ e t = some ⟨h⟩ := by
    cases h with
    | const h => simp [checkExpr, verify, h]
    | var h => simp [checkExpr, verify, h]
    | unary op ha => simp [checkExpr, verify, op, ha.checked]
    | binary op ha hb => simp [checkExpr, verify, op, ha.checked, hb.checked]
    | cond hc ha hb => simp [checkExpr, hc.checked, ha.checked, hb.checked]
    | cast ha => simp [checkExpr, ha.checked]
    | call free known arity ints hs =>
        rw [checkExpr, verified free, verified known, verified arity, verified ints]
        simp [hs.checked]

  theorem TypedArgs.checked {Γ es ts} (h : TypedArgs Δ Γ es ts) :
      checkArgs Δ Γ es ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkArgs]
    | cons h hs => simp [checkArgs, h.checked, hs.checked]
end

theorem TypedUpdate.checked {Γ e t} (h : TypedUpdate Δ Γ e t) :
    checkUpdate Δ Γ e t = some ⟨h⟩ := by
  cases h with
  | assignment op bound he => simp [checkUpdate, verify, op, bound, he.checked]
  | step op bound => simp [checkUpdate, verify, op, bound]

theorem TypedAction.checked {Γ a t} (h : TypedAction Δ Γ a t) :
    checkAction Δ Γ a t = some ⟨h⟩ := by
  cases h with
  | skip => rfl
  | update hu => simp [checkAction, hu.checked]
  | pure he =>
      rw [checkAction]
      split
      · rfl
      · simp [he.checked]

theorem TypedTest.checked {Γ a t} (h : TypedTest Δ Γ a t) : checkTest Δ Γ a t = some ⟨h⟩ := by
  cases h with
  | always => rfl
  | expr he => simp [checkTest, he.checked]

theorem TypedInit.checked {Γ a t} (h : TypedInit Δ Γ a t) : checkInit Δ Γ a t = some ⟨h⟩ := by
  cases h with
  | uninitialized => rfl
  | single he => simp [checkInit, he.checked]

theorem Declaration.checked {Γ names s t i} (h : Declaration Δ Γ names s t i) :
    checkDecl Δ Γ names s t = some ⟨i, h⟩ := by
  cases h with
  | localInt free same fresh init =>
      rw [same] at free
      simp [checkDecl, verify, free, same, fresh, init.checked]

mutual
  theorem TypedArm.checked {Γ s t} (h : TypedArm Δ Γ s t) : checkArm Δ Γ s t = some ⟨h⟩ := by
    cases h with
    | skip | stop => rw [checkArm]
    | ret he => simp [checkArm, he.checked]
    | computation ha => simp [checkArm, ha.checked]
    | block hs => simp [checkArm, hs.checked]
    | label he value range hs => simp [checkArm, he.checked, verify, value, range, hs.checked]
    | fallback hs => simp [checkArm, hs.checked]

  theorem TypedArms.checked {Γ ss ts} (h : TypedArms Δ Γ ss ts) :
      checkArms Δ Γ ss ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkArms]
    | cons h hs => simp [checkArms, h.checked, hs.checked]
end

/-- Whether an item is a declaration depends only on its syntax. -/
theorem TypedStmt.not_decl {j Γ s t} (h : TypedStmt Δ j Γ s t) (names : List String) :
    checkDecl Δ Γ names s t = none := by
  cases h <;> rfl

mutual
  theorem TypedStmt.checked {j Γ s t} (h : TypedStmt Δ j Γ s t) :
      checkStmt Δ j Γ s t = some ⟨h⟩ := by
    cases h with
    | skip | breakLoop | cont => rw [checkStmt]
    | ret he => simp [checkStmt, he.checked]
    | computation ha => simp [checkStmt, ha.checked]
    | ite he ha hb => simp [checkStmt, he.checked, ha.checked, hb.checked]
    | switch he labels hb => simp [checkStmt, he.checked, verify, labels, hb.checked]
    | block hb | forDecl hb => simp [checkStmt, hb.checked]
    | whileLoop he hb | doLoop he hb => simp [checkStmt, he.checked, hb.checked]
    | @forLoop _ _ i _ _ _ _ _ _ _ _ _ hi hc hj hb =>
        cases i <;> simp [checkStmt, hi.checked, hc.checked, hj.checked, hb.checked]

  theorem TypedBlock.checked {j Γ names ss ts} (h : TypedBlock Δ j Γ names ss ts) :
      checkBlock Δ j Γ names ss ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkBlock]
    | cons hs ht => simp [checkBlock, hs.not_decl, hs.checked, ht.checked]
    | decl hd ht => simp [checkBlock, hd.checked, ht.checked]
end

theorem TypedParams.checked {Γ xs ps Ξ} (h : TypedParams Γ xs ps Ξ) :
    checkParams Γ xs ps = some ⟨Ξ, h⟩ := by
  induction h with
  | nil => rfl
  | cons fresh _ ih => simp [checkParams, verify, fresh, ih]

theorem TypedFunction.checked {d f} (h : TypedFunction Δ d f) :
    checkFunction Δ d f = some ⟨h⟩ := by
  obtain ⟨hh, name, locals, params, body, target, typed⟩ := id h
  obtain ⟨n, xs, b⟩ := d
  obtain ⟨sto, inl, nm, attr, ret, ps, va, loc, tb⟩ := f
  cases body
  cases target
  cases locals
  dsimp only at name
  subst name
  simp [checkFunction, verify, hh, params.checked, typed.checked]

theorem TypedUnit.checked {ss Δ ds p} (h : TypedUnit ss Δ ds p) :
    checkUnit ss Δ ds p = some ⟨h⟩ := by
  induction h with
  | main ht hb =>
      unfold checkUnit
      split
      · rename_i eq
        cases ht.symm.trans eq
        simp [hb.checked]
      · rename_i eq
        cases ht.symm.trans eq
  | define hf _ ih => simp [checkUnit, hf.checked, ih]

theorem validate_complete {src p} (h : TypedProgram src p) : validate src p = true := by
  obtain ⟨unit, typed, distinct⟩ := h
  unfold validate checkProgram
  split
  · rename_i eq
    cases unit.symm.trans eq
    simp [typed.checked, verify, distinct]
  · rename_i eq
    cases unit.symm.trans eq

theorem validate_iff {src p} : validate src p = true ↔ TypedProgram src p :=
  ⟨validate_typed, validate_complete⟩

/-- The wrapper around the real elaborator accepts exactly when both real
    calls succeed, a derivation exists and the source returns in time. -/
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

/-- No budget occurs on the right. -/
theorem checkedElab_terminates_iff {src initial ds p v} :
    (∃ n, checkedElab n src initial ds = some (p, v)) ↔
      (∃ final ds' ds'',
        Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
        Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
      TypedProgram src p ∧ Terminates src v := by
  constructor
  · rintro ⟨_, ok⟩
    obtain ⟨run, typed, value⟩ := checkedElab_iff.mp ok
    exact ⟨run, typed, terminates_iff.mpr ⟨_, value⟩⟩
  · rintro ⟨run, typed, term⟩
    obtain ⟨n, r⟩ := terminates_iff.mp term
    exact ⟨n, checkedElab_iff.mpr ⟨run, typed, r⟩⟩

end LCC.Cparser.ElabProof.Functions
