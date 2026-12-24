/-
  Splitting declaration groups preserves the source evaluator with calls.
  The proof also removes the synthetic block around a for declaration.
-/
import LCC.Cparser.ElabFunSemantics

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow close forBlock)

variable {call : Call}

theorem run_declaration (n : Nat) (ρ : SourceStore) (d : definition) :
    run call (n+1) ρ (.DEFINITION d) = (evalDecl call ρ d).map Flow.normal := by
  rw [run, evalSimple]
  cases evalDecl call ρ d <;> rfl

private theorem runBlock_names (n : Nat) (l : loc) (ns : List init_name) (ss : List statement)
    (ρ : SourceStore) : runBlock call (n+1) ρ (ns.map (singletonDecl l) ++ ss) =
      (ns.foldlM (evalName call) ρ >>= fun σ => runBlock call (n+1) σ ss) := by
  induction ns generalizing ρ with
  | nil => rfl
  | cons d ns ih =>
      simp only [List.map_cons, List.cons_append, runBlock_cons, singletonDecl, run_declaration,
        evalDecl, List.foldlM_cons, List.foldlM_nil]
      cases evalName call ρ d with
      | none => rfl
      | some σ => exact ih σ

theorem runBlock_expand (n : Nat) (ss : List statement) (ρ : SourceStore) :
    runBlock call n ρ (expandDecls ss) = runBlock call n ρ ss := by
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
            cases List.foldlM (evalName call) ρ _ <;> rfl
      · rw [runBlock_cons, runBlock_cons]
        simp only [ih]

theorem run_block (n : Nat) (ρ : SourceStore) (ss : List statement) (l : loc) :
    run call (n+1) ρ (.BLOCK ss l) = close ρ (runBlock call n ρ ss) := by
  rw [← runBlock_expand]; rfl

theorem run_forDecl (n : Nat) (ρ : SourceStore) (d : definition) (c j : Option expression)
    (b : statement) (l : loc) :
    run call (n+1) ρ (.FOR (some (.FC_DECL d)) c j b l) =
      close ρ (evalDecl call ρ d >>= fun σ => run call n σ (.FOR none c j b l)) := by
  change close ρ (runBlock call n ρ (expandDecls (forBlock d c j b l))) = _
  rw [runBlock_expand, forBlock, runBlock_cons]
  cases n with
  | zero => cases evalDecl call ρ d <;> rfl
  | succ n =>
      rw [run_declaration]
      cases evalDecl call ρ d with
      | none => rfl
      | some σ =>
          have last (s : statement) : runBlock call (n+1) σ [s] = run call (n+1) σ s := by
            rw [runBlock_cons]
            cases run call (n+1) σ s with
            | none => rfl
            | some x => cases x <;> rfl
          exact congrArg (close ρ) (last _)

theorem evalProgram_eq (n : Nat) (src : List definition) :
    evalProgram (n+2) src = (do
      let (fs, ss) ← sourceUnit src
      result (← runBlock (invoke (n+2) fs.reverse) n [] ss)) := by
  simp only [evalProgram, runBlock_expand]

end LCC.Cparser.ElabProof.Functions
