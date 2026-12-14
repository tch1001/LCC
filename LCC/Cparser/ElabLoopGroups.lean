/-
  Splitting declaration groups preserves the original source semantics.
  The proof also removes the synthetic block around for declarations.
-/
import LCC.Cparser.ElabLoopSemantics

namespace LCC.Cparser.ElabProof.Loops

theorem run_declaration (n : Nat) (ρ : SourceStore) (d : definition) :
    run (n+1) ρ (.DEFINITION d) = (evalDecl ρ d).map Flow.normal := by
  simp only [run, ElabProof.evalStmt]
  cases evalDecl ρ d <;> rfl

private theorem runBlock_names (n : Nat) (l : loc) (ns : List init_name) (ss : List statement)
    (ρ : SourceStore) : runBlock (n+1) ρ (ns.map (singletonDecl l) ++ ss) =
      (ns.foldlM evalName ρ >>= fun σ => runBlock (n+1) σ ss) := by
  induction ns generalizing ρ with
  | nil => rfl
  | cons d ns ih =>
      simp only [List.map_cons, List.cons_append, runBlock_cons, singletonDecl, run_declaration,
        evalDecl, List.foldlM_cons, List.foldlM_nil]
      cases evalName ρ d with
      | none => rfl
      | some σ => exact ih σ

theorem runBlock_expand (n : Nat) (ss : List statement) (ρ : SourceStore) :
    runBlock n ρ (expandDecls ss) = runBlock n ρ ss := by
  induction ss generalizing ρ with
  | nil => rfl
  | cons s ss ih =>
      rw [expandDecls.eq_def]
      split <;> rename_i he <;> cases he
      · cases n with
        | zero => rfl
        | succ n =>
            rw [runBlock_names, runBlock_cons, run_declaration, evalDecl]
            simp only [ih]
            cases List.foldlM evalName ρ _ <;> rfl
      · rw [runBlock_cons, runBlock_cons]
        simp only [ih]

theorem run_block (n : Nat) (ρ : SourceStore) (ss : List statement) (l : loc) :
    run (n+1) ρ (.BLOCK ss l) = close ρ (runBlock n ρ ss) := by
  rw [← runBlock_expand]; rfl

theorem run_forDecl (n : Nat) (ρ : SourceStore) (d : definition) (c j : Option expression)
    (b : statement) (l : loc) :
    run (n+1) ρ (.FOR (some (.FC_DECL d)) c j b l) =
      close ρ (evalDecl ρ d >>= fun σ => run n σ (.FOR none c j b l)) := by
  change close ρ (runBlock n ρ (expandDecls (forBlock d c j b l))) = _
  rw [runBlock_expand, forBlock, runBlock_cons]
  cases n with
  | zero => cases evalDecl ρ d <;> rfl
  | succ n =>
      rw [run_declaration]
      cases evalDecl ρ d with
      | none => rfl
      | some σ =>
          have last (s : statement) : runBlock (n+1) σ [s] = run (n+1) σ s := by
            rw [runBlock_cons]
            cases run (n+1) σ s with
            | none => rfl
            | some x => cases x <;> rfl
          exact congrArg (close ρ) (last _)

theorem evalProgram_body {src ss} (h : sourceBody src = some ss) (n : Nat) :
    evalProgram (n+2) src =
      (do match ← runBlock n [] ss with
          | .returned v => some v
          | .normal _ => some I32.zero
          | .broken _ | .continued _ => none) := by
  simp only [evalProgram, h, runBlock_expand]
  rfl

end LCC.Cparser.ElabProof.Loops
