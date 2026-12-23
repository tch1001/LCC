/-
  For a unit that consists of main alone, a value from the semantics with
  calls is also the value of the earlier semantics without them. The new
  rules are stricter only for assignments to undeclared names, which the
  earlier evaluator ignored and both type checkers reject.
-/
import LCC.Cparser.ElabFunAdequacy
import LCC.Cparser.ElabLoopAdequacy

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow liftOutcome sequence repeatFrom close forBlock blockWith)

/-- No function can be called. -/
def noCall : Call := fun _ _ => none

theorem invoke_nil (n : Nat) : invoke n [] = noCall := by
  cases n <;> rfl

private theorem main_ext (ρ : SourceStore) :
    (∀ e, Ext (evalExpr noCall ρ e) (ElabProof.evalExpr (sourceEnv ρ) e)) ∧
    ∀ es, Ext (evalArgs noCall ρ es) (evalArgs noCall ρ es) := by
  refine evalExpr.mutual_induct ρ
    (fun e => Ext (evalExpr noCall ρ e) (ElabProof.evalExpr (sourceEnv ρ) e))
    (fun es => Ext (evalArgs noCall ρ es) (evalArgs noCall ρ es)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s; rw [evalExpr, ElabProof.evalExpr]; exact .refl _
  · intro x; rw [evalExpr, ElabProof.evalExpr]; exact .refl _
  · intro op a ha; rw [evalExpr, ElabProof.evalExpr]; exact ha.bind fun _ => .refl _
  · intro op a b ha hb
    rw [evalExpr, ElabProof.evalExpr]
    exact ha.bind fun _ => sourceBinary_ext _ _ hb
  · intro c a b hc hb ha
    rw [evalExpr, ElabProof.evalExpr]
    exact hc.bind fun _ => .ite hb ha
  · intro a ha; rw [evalExpr, ElabProof.evalExpr]; exact ha
  · intro f es hidden; rw [evalExpr, if_pos hidden]; exact .fail _
  · intro f es hidden _
    rw [evalExpr, if_neg hidden]
    intro v h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    contradiction
  · intro e
    intros
    unfold evalExpr
    split <;> first | exact .fail _ | (exfalso; solve_by_elim)
  · exact .refl _
  · intros; exact .refl _

private theorem compute_ext (ρ : SourceStore) (e : expression) :
    Ext (evalComputation noCall ρ e) (ElabProof.evalComputation ρ e) := by
  unfold evalComputation ElabProof.evalComputation
  generalize lowerComputation e = a
  unfold evalCore
  split
  · rw [ElabProof.evalCore]
    refine ((main_ext ρ).1 _).bind fun v => ?_
    intro σ h
    split at h
    · exact h
    · contradiction
  · unfold ElabProof.evalCore
    split
    · exfalso; solve_by_elim
    · exact ((main_ext ρ).1 _).bind fun _ => .refl _

private theorem name_ext (ρ : SourceStore) (d : init_name) :
    Ext (evalName noCall ρ d) (ElabProof.evalName ρ d) := by
  unfold evalName
  split
  · exact .refl _
  · intro σ h
    obtain ⟨v, he, h⟩ := Option.bind_eq_some_iff.mp h
    rw [ElabProof.evalName]
    simp only [(main_ext _).1 _ v he]
    exact h
  · exact .fail _

private theorem decl_ext (ρ : SourceStore) (d : definition) :
    Ext (evalDecl noCall ρ d) (ElabProof.evalDecl ρ d) := by
  unfold evalDecl
  split
  · rename_i ns _
    rw [ElabProof.evalDecl]
    induction ns generalizing ρ with
    | nil => exact .refl _
    | cons n ns ih =>
        rw [List.foldlM_cons, List.foldlM_cons]
        exact (name_ext ρ n).bind fun _ => ih _
  · exact .fail _

private theorem arm_ext (ρ : SourceStore) (ops : List ArmOp) :
    Ext (runArm noCall ρ ops) (ElabProof.runArm ρ ops) := by
  induction ops generalizing ρ with
  | nil => exact .refl _
  | cons op ops ih =>
      cases op <;> simp only [runArm, ElabProof.runArm]
      case label | fallback => exact ih ρ
      case effect e => exact (compute_ext ρ e).bind fun _ => ih _
      case ret e => exact ((main_ext ρ).1 e).map _
      case stop => exact .refl _

private theorem test_ext' (ρ : SourceStore) (e : expression) :
    Ext (test noCall ρ e) (Loops.test ρ e) := ((main_ext ρ).1 e).map _

private theorem forTest_ext' (ρ : SourceStore) (e : Option expression) :
    Ext (forTest noCall ρ e) (Loops.forTest ρ e) := by
  cases e with
  | none => exact .refl _
  | some e => exact test_ext' ρ e

private theorem action_ext' (ρ : SourceStore) (e : Option expression) :
    Ext (action noCall ρ e) (Loops.action ρ e) := by
  cases e with
  | none => exact .refl _
  | some e => exact compute_ext ρ e

private theorem for_ext' {n} (step : ∀ ρ s, Ext (run noCall n ρ s) (Loops.run n ρ s))
    (ρ : SourceStore) (i c j : Option expression) (b : statement) (l : loc) :
    Ext (run noCall (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l))
      (Loops.run (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l)) := by
  rw [run_for, Loops.run_for]
  refine (action_ext' ρ i).bind fun σ => (forTest_ext' σ c).bind ?_
  rintro (_ | _)
  · exact .refl _
  · exact (step σ b).repeat fun τ => (action_ext' τ j).bind fun _ => step _ _

private theorem lift_ext {α β : Type} {a b : Option α} (h : Ext a b) (f : α → β) (g : β → Flow)
    (k : α → Flow) (eq : ∀ x, g (f x) = k x) : Ext (k <$> a) ((f <$> b).map g) := by
  intro v run
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp run
  simp [h _ hx, eq]

theorem run_main_ext (n : Nat) (ρ : SourceStore) (s : statement) :
    Ext (run noCall n ρ s) (Loops.run n ρ s) := by
  induction n generalizing ρ s with
  | zero => exact .fail _
  | succ n ih =>
      cases s
      case BLOCK ss l => exact .close ρ (block_ext ih ρ (expandDecls ss))
      case If c a b l =>
        rw [run, Loops.run]
        apply (test_ext' ρ c).bind
        rintro (_ | _)
        · exact ih _ _
        · exact ih _ _
      case WHILE c b l =>
        rw [run, Loops.run]
        apply (test_ext' ρ c).bind
        rintro (_ | _)
        · exact .refl _
        · exact (ih ρ b).repeat fun _ => ih _ _
      case DOWHILE c b l =>
        rw [run, Loops.run]
        refine (ih ρ b).repeat fun σ => (test_ext' σ c).bind ?_
        rintro (_ | _)
        · exact .refl _
        · exact ih _ _
      case FOR i c j b l =>
        rcases i with _ | (a | d)
        · exact for_ext' ih ρ none c j b l
        · exact for_ext' ih ρ (some a) c j b l
        · exact .close ρ (block_ext ih ρ (expandDecls (forBlock d c j b l)))
      case CASE | DEFAULT | LABEL | GOTO | ASM => exact .fail _
      case BREAK | CONTINUE => exact .refl _
      case NOP l =>
        change Ext (evalSimple noCall ρ (.NOP l)) ((ElabProof.evalStmt ρ (.NOP l)).map liftOutcome)
        rw [evalSimple, ElabProof.evalStmt]
        exact .refl _
      case COMPUTATION e l =>
        change Ext (evalSimple noCall ρ (.COMPUTATION e l)) ((ElabProof.evalStmt ρ (.COMPUTATION e l)).map liftOutcome)
        rw [evalSimple, ElabProof.evalStmt]
        exact lift_ext (compute_ext ρ e) _ _ _ fun _ => rfl
      case DEFINITION d =>
        change Ext (evalSimple noCall ρ (.DEFINITION d)) ((ElabProof.evalStmt ρ (.DEFINITION d)).map liftOutcome)
        rw [evalSimple, ElabProof.evalStmt]
        exact lift_ext (decl_ext ρ d) _ _ _ fun _ => rfl
      case SWITCH e b l =>
        change Ext (evalSimple noCall ρ (.SWITCH e b l)) ((ElabProof.evalStmt ρ (.SWITCH e b l)).map liftOutcome)
        rw [evalSimple, ElabProof.evalStmt]
        exact (((main_ext ρ).1 e).bind fun _ => (Ext.refl _).bind fun _ => arm_ext ρ _).map _
      case RETURN e l =>
        cases e with
        | none => exact .fail _
        | some e =>
            change Ext (evalSimple noCall ρ (.RETURN (some e) l)) ((ElabProof.evalStmt ρ (.RETURN (some e) l)).map liftOutcome)
            rw [evalSimple, ElabProof.evalStmt]
            exact lift_ext ((main_ext ρ).1 e) _ _ _ fun _ => rfl

theorem sourceUnit_main {src ss} (h : sourceBody src = some ss) :
    sourceUnit src = some ([], ss) := by
  match src with
  | [d] => simp [sourceUnit, split, h, Distinct]
  | [] => contradiction
  | _ :: _ :: _ => simp [sourceBody] at h

/-- Agreement at the same budget, for units that both semantics cover. -/
theorem evalProgram_main {src ss n v} (h : sourceBody src = some ss)
    (run : evalProgram n src = some v) : Loops.evalProgram n src = some v := by
  obtain _ | _ | n := n
  · contradiction
  · contradiction
  rw [evalProgram, sourceUnit_main h] at run
  rw [Loops.evalProgram, h]
  simp only [bind, Option.bind_some, List.reverse_nil, invoke_nil] at run ⊢
  obtain ⟨x, body, run⟩ := Option.bind_eq_some_iff.mp run
  have old : Loops.runBlock n [] (expandDecls ss) = some x :=
    block_ext (run_main_ext n) [] (expandDecls ss) x body
  rw [old]
  cases x <;> exact run

theorem Terminates.withoutCalls {src ss v} (h : sourceBody src = some ss) (run : Terminates src v) :
    Loops.Terminates src v := by
  obtain ⟨n, r⟩ := terminates_iff.mp run
  exact Loops.evalProgram_terminates (evalProgram_main h r)

end LCC.Cparser.ElabProof.Functions
