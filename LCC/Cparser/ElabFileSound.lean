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
      Δ = .empty ∧ addStmt t refs = refs ∧ Checks.Silent t := by
    cases source with
    | skip => cases typed; exact ⟨rfl, rfl, .skip⟩
    | ret _ =>
        cases typed with
        | ret e => exact ⟨rfl, by simp [addStmt, expression_refs e], .ret e.type⟩
    | computation _ =>
        cases typed with
        | pure e => exact ⟨rfl, by simp [addStmt, expression_refs e], .computation e.type⟩
        | update e => exact False.elim (no_updates e)
    | ite _ yes no =>
        cases typed with
        | ite e ha _ hb _ =>
            obtain ⟨rfl, ra, qa⟩ := stmt_refs yes ha refs
            obtain ⟨rfl, rb, qb⟩ := stmt_refs no hb refs
            exact ⟨rfl, by simp [addStmt, expression_refs e, ra, rb], .ite e.type qa qb⟩
    | ifOnly _ yes =>
        cases typed with
        | ifOnly e ha _ =>
            obtain ⟨rfl, ra, qa⟩ := stmt_refs yes ha refs
            exact ⟨rfl, by simp [addStmt, expression_refs e, ra], .ite e.type qa .skip⟩
    | block body =>
        cases typed with
        | block hb _ =>
            rw [body.expand] at hb
            obtain ⟨rfl, rb, qb⟩ := body_refs body hb refs
            exact ⟨rfl, by simp [addStmt, rb], .block qb⟩

  private theorem body_refs {ss ts n Δ} (source : DirectBody [] ss n)
      (typed : TypedBlock .empty ss ts Δ) (refs : IdSet) :
      Δ = .empty ∧ addStmts ts refs = refs ∧ ∀ t ∈ ts, Checks.Silent t := by
    cases source with
    | nil => cases typed; exact ⟨rfl, rfl, by simp⟩
    | cons first rest =>
        cases typed with
        | cons tx txs =>
            obtain ⟨rfl, rx, qx⟩ := stmt_refs first tx refs
            obtain ⟨rfl, rxs, qxs⟩ := body_refs rest txs refs
            exact ⟨rfl, by simp [addStmts, rx, rxs], by simpa using And.intro qx qxs⟩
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
      have refs := (body_refs body hb []).2.1
      have initial : addInitial [target k block l ts, array arrayStamp l] [] = [] := by
        simp [target, array, addInitial, visibleFundef, visibleDecl, addFundef,
          addVars, addTyp, addStmt, addExp, intTy, Cutil.intconst, refs]
      rw [programWithEvents, initial]
      rfl

private theorem checks_pure {nm param block l ss ts n k} (state : Elab.ElabState)
    (body : DirectBody [] ss n)
    (typed : TypedProgram [source nm param block l ss] [target k block l ts]) :
    checks [target k block l ts] state = pure () := by
  cases typed with
  | @main a b Γ hs ht hb _ =>
      change some ss = some a at hs
      change some ts = some b at ht
      cases hs
      cases ht
      rw [body.expand] at hb
      have silent := (body_refs body hb []).2.2
      have whole : Checks.Silent
          (.mk (.Sseq (.mk (.Sblock ts) (Elab.elab_loc block))
            (.mk (.Sreturn (some (Cutil.intconst 0 .IInt))) Cutil.no_loc)) Cutil.no_loc) :=
        .seq (.block silent) (.ret rfl)
      let cfg : Checks.CheckConfig :=
        { initialEnv := Env.initial state.initial, attributeRegistry := state.attributeRegistry }
      obtain ⟨unused, attrs, cond⟩ :=
        whole.singleton cfg rfl ⟨"main", k⟩ (Elab.elab_loc l)
      unfold cfg at unused attrs cond
      simp only [checks, target, unused, attrs, cond]
      rfl

/-- No run-success hypothesis. The actual file elaborator including all
    diagnostic traversals is pure in the diagnostic monad. Its Elab
    state records exactly one cleanup event. -/
theorem file_run (nm param block l : loc) {ss n} (st : Elab.ElabState)
    (fresh : Fresh (Env.initial st.initial)) (notBuiltin : Env.is_builtin st.initial "main" = false)
    (body : DirectBody [] ss n)
    (bound : n+3 ≤ 64 * ((reprStr (source nm param block l ss)).length + 2)) :
    ∃ p final, StateT.run (Elab.elab_file [source nm param block l ss]) st = pure (p, final) ∧
      final.cleanupRemovalEvents = [.globalDeclaration ⟨"__func__", st.gensym.next + 3⟩] ∧
      final.gensym.next = st.gensym.next + 3 ∧
      TypedProgram [source nm param block l ss] p ∧
      evalProgram [source nm param block l ss] = CSemantics.evalProgram p := by
  obtain ⟨e, post, ts, run, emitted, stamps, typed, value⟩ :=
    elaborate fresh nm param block l (resetState st) rfl rfl notBuiltin body bound
  have clean : programWithEvents post.top_declarations =
      ⟨[target (st.gensym.next+1) block l ts],
        [.globalDeclaration ⟨"__func__", st.gensym.next+3⟩]⟩ := by
    rw [emitted]
    exact cleanup_exact _ body typed
  refine ⟨_, cleanedState post, ?_, ?_, stamps, typed, value⟩
  · rw [singleton (st := st) run]
    have checksEq := checks_pure (cleanedState post) body typed
    change checks [target (st.gensym.next+1) block l ts] (cleanedState post) = pure () at checksEq
    simp only [program, clean, checksEq, pure_bind]
    rfl
  · simp [cleanedState, clean]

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
