/-
  Closed expression trees reference no declarations. Lift this through
  nested statements to compute the exact Cleanup output, including the
  debug-removal callback for the implicit function-name array.
-/
import LCC.Cparser.ElabFileProof

namespace LCC.Cparser.ElabProof.Main
open Cleanup

private theorem expression_refs {s t} (h : IntExpr [] s t) (refs : IdSet) :
    addExp t refs = refs := by
  induction h with
  | const _ => rfl
  | var h => contradiction
  | unary _ _ ih => simpa [addExp, intTy, addTyp] using ih
  | binary _ _ _ ha hb => simp [addExp, addTyp, ha, hb]
  | cond _ _ _ hc ha hb => simp [addExp, addTyp, hc, ha, hb]
  | cast _ ih => simpa [addExp, intTy, addTyp] using ih

private theorem no_updates {s t} (h : Update [] s t) : False := by
  cases h <;> contradiction

mutual
  private theorem stmt_refs {s t n Δ} (source : DirectStmt [] s n)
      (typed : TypedStmt .empty s t Δ) (refs : IdSet) :
      Δ = .empty ∧ addStmt t refs = refs := by
    cases source with
    | skip => cases typed; exact ⟨rfl, rfl⟩
    | ret _ =>
        cases typed with
        | ret e => exact ⟨rfl, by simp [addStmt, expression_refs e]⟩
    | computation _ =>
        cases typed with
        | pure e => exact ⟨rfl, by simp [addStmt, expression_refs e]⟩
        | update e => exact False.elim (no_updates e)
    | ite _ yes no =>
        cases typed with
        | ite e ha _ hb _ =>
            obtain ⟨rfl, ra⟩ := stmt_refs yes ha refs
            obtain ⟨rfl, rb⟩ := stmt_refs no hb refs
            exact ⟨rfl, by simp [addStmt, expression_refs e, ra, rb]⟩
    | ifOnly _ yes =>
        cases typed with
        | ifOnly e ha _ =>
            obtain ⟨rfl, ra⟩ := stmt_refs yes ha refs
            exact ⟨rfl, by simp [addStmt, expression_refs e, ra]⟩
    | block body =>
        cases typed with
        | block hb _ =>
            rw [body.expand] at hb
            obtain ⟨rfl, rb⟩ := body_refs body hb refs
            exact ⟨rfl, by simp [addStmt, rb]⟩

  private theorem body_refs {ss ts n Δ} (source : DirectBody [] ss n)
      (typed : TypedBlock .empty ss ts Δ) (refs : IdSet) :
      Δ = .empty ∧ addStmts ts refs = refs := by
    cases source with
    | nil => cases typed; exact ⟨rfl, rfl⟩
    | cons first rest =>
        cases typed with
        | cons tx txs =>
            obtain ⟨rfl, rx⟩ := stmt_refs first tx refs
            obtain ⟨rfl, rxs⟩ := body_refs rest txs refs
            exact ⟨rfl, by simp [addStmts, rx, rxs]⟩
end

theorem cleanup_exact {nm param block l ss ts n k} (arrayStamp : Nat)
    (body : DirectBody [] ss n)
    (typed : TypedProgram [source nm param block l ss] [target k block l ts]) :
    programWithEvents [target k block l ts, array arrayStamp l] =
      ⟨[target k block l ts], [.globalDeclaration ⟨"__func__", arrayStamp⟩]⟩ := by
  cases typed with
  | @main a b Γ hs ht hb _ =>
      change some ss = some a at hs
      change some ts = some b at ht
      cases hs
      cases ht
      rw [body.expand] at hb
      have refs := (body_refs body hb []).2
      have initial : addInitial [target k block l ts, array arrayStamp l] [] = [] := by
        simp [target, array, addInitial, visibleFundef, visibleDecl, addFundef,
          addVars, addTyp, addStmt, addExp, intTy, Cutil.intconst, refs]
      rw [programWithEvents, initial]
      rfl

/-- Direct preservation from a source-only derivation and an actual
    successful file run. No checker-success or output-shape premise. -/
theorem file_sound (nm param block l : loc) {ss n} (st : Elab.ElabState)
    (fresh : Fresh (Env.initial st.initial)) (notBuiltin : Env.is_builtin st.initial "main" = false)
    (body : DirectBody [] ss n)
    (bound : n+3 ≤ 64 * ((reprStr (source nm param block l ss)).length + 2))
    {ds ds' p final}
    (ok : Diagnostics.Diag.run
      (StateT.run (Elab.elab_file [source nm param block l ss]) st) ds = .ok ((p, final), ds')) :
    TypedProgram [source nm param block l ss] p ∧
      validate [source nm param block l ss] p = true ∧
      evalProgram [source nm param block l ss] = CSemantics.evalProgram p := by
  obtain ⟨ts, out, typed⟩ := file_cleanup nm param block l st fresh notBuiltin body bound ok
  rw [out, program, cleanup_exact _ body typed]
  exact ⟨typed, validate_complete typed, typed.eval_eq⟩

end LCC.Cparser.ElabProof.Main
