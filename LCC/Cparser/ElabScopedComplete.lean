/-
  Relative completeness of the scoped validator. In particular a local
  declaration is distinguished from a non-declaring statement by syntax,
  independent of whether the statement is reached.
-/
import LCC.Cparser.ElabLoopComplete
import LCC.Cparser.ElabScopedProof

namespace LCC.Cparser.ElabProof.Loops.Scoped

theorem Declaration.checked {Γ names s t i} (h : Declaration Γ names s t i) :
    checkDecl Γ names s t = some ⟨i, h⟩ := by
  cases h with
  | localInt free same fresh init =>
      rw [same] at free
      simp [checkDecl, verify, free, same, fresh, init.checked]

theorem TypedStmt.not_decl {j Γ s t} (h : TypedStmt j Γ s t) (names : List String) :
    checkDecl Γ names s t = none := by
  cases h <;> rfl

mutual
  theorem TypedStmt.checked {j Γ s t} (h : TypedStmt j Γ s t) :
      checkStmt j Γ s t = some ⟨h⟩ := by
    cases h with
    | skip | breakLoop | cont => rw [checkStmt]
    | ret he => simp [checkStmt, checkExpr_complete he]
    | computation ha => simp [checkStmt, ha.checked]
    | ite he ha hb => simp [checkStmt, checkExpr_complete he, ha.checked, hb.checked]
    | block hb | forDecl hb => simp [checkStmt, hb.checked]
    | whileLoop he hb | doLoop he hb =>
        simp [checkStmt, checkExpr_complete he, hb.checked]
    | @forLoop _ _ i _ _ _ _ _ _ _ _ _ hi hc hj hb =>
        cases i <;> simp [checkStmt, hi.checked, hc.checked, hj.checked, hb.checked]

  theorem TypedBlock.checked {j Γ names ss ts} (h : TypedBlock j Γ names ss ts) :
      checkBlock j Γ names ss ts = some ⟨h⟩ := by
    cases h with
    | nil => rw [checkBlock]
    | cons hs ht => simp [checkBlock, hs.not_decl, hs.checked, ht.checked]
    | decl hd ht => simp [checkBlock, hd.checked, ht.checked]
end

theorem validate_complete {src p} (h : TypedProgram src p) : validate src p = true := by
  cases h with
  | main hs ht hb =>
      unfold validate checkProgram
      split <;> simp_all
      subst_vars
      simp [hb.checked]

theorem validate_iff {src p} : validate src p = true ↔ TypedProgram src p :=
  ⟨validate_typed, validate_complete⟩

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

theorem checkedElab_terminates_iff {src initial ds p v} :
    (∃ n, checkedElab n src initial ds = some (p, v)) ↔
      (∃ final ds' ds'',
        Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
        Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
      TypedProgram src p ∧ Terminates src v := by
  constructor
  · rintro ⟨_, ok⟩
    obtain ⟨run, typed, value⟩ := checkedElab_iff.mp ok
    exact ⟨run, typed, evalProgram_terminates value⟩
  · rintro ⟨run, typed, term⟩
    obtain ⟨n, r⟩ := term.realized
    exact ⟨n, checkedElab_iff.mpr ⟨run, typed, r⟩⟩

/-- The two typed evaluators agree on all translations accepted by both
    checkers, including unsuccessful observations at small budgets. -/
theorem shared_observation {src p} (a : Loops.validate src p = true)
    (b : validate src p = true) (n : Nat) :
    CSemantics.TypedLoops.runProgram n p = CSemantics.ScopedLoops.runProgram n p :=
  ((Loops.validate_sound a).2 n).symm.trans ((validate_sound b).2 n)

end LCC.Cparser.ElabProof.Loops.Scoped
