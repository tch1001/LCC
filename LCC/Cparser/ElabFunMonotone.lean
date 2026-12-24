/-
  A result of the source evaluator for functions persists at each larger
  budget. This includes the budgets of all nested and recursive calls.
-/
import LCC.Cparser.ElabFunSemantics

namespace LCC.Cparser.ElabProof.Functions

open Loops (Flow liftOutcome sequence repeatFrom close forBlock blockWith)

/-- The second computation has every result of the first. -/
def Ext {α : Type} (a b : Option α) : Prop := ∀ v, a = some v → b = some v

theorem Ext.refl {α : Type} (a : Option α) : Ext a a := fun _ h => h

theorem Ext.fail {α : Type} (b : Option α) : Ext none b := fun _ h => nomatch h

theorem Ext.bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : Ext a b) (next : ∀ x, Ext (f x) (g x)) : Ext (a >>= f) (b >>= g) := by
  intro v run
  obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp run
  exact Option.bind_eq_some_iff.mpr ⟨x, h _ hx, next x _ hv⟩

theorem Ext.map {α β : Type} {a b : Option α} (h : Ext a b) (f : α → β) :
    Ext (f <$> a) (f <$> b) := by
  intro v run
  obtain ⟨x, hx, hv⟩ := Option.map_eq_some_iff.mp run
  exact Option.map_eq_some_iff.mpr ⟨x, h _ hx, hv⟩

theorem Ext.repeat {a b : Option Flow} {f g : SourceStore → Option Flow}
    (h : Ext a b) (next : ∀ ρ, Ext (f ρ) (g ρ)) :
    Ext (a >>= fun x => repeatFrom x f) (b >>= fun x => repeatFrom x g) :=
  h.bind (by intro x; cases x <;> first | exact next _ | exact .refl _)

theorem Ext.close {a b : Option Flow} (ρ : SourceStore) (h : Ext a b) :
    Ext (Loops.close ρ a) (Loops.close ρ b) := by
  intro v run
  cases a with
  | none => contradiction
  | some x => rw [h _ rfl]; exact run

theorem Ext.ite {α : Type} {c : Prop} [Decidable c] {a b x y : Option α}
    (h : Ext a x) (k : Ext b y) : Ext (if c then a else b) (if c then x else y) := by
  split <;> assumption

def CallExt (call call' : Call) : Prop := ∀ f vs, Ext (call f vs) (call' f vs)

theorem sourceBinary_ext (op : binary_operator) (x : Int32) {a b : Unit → Option Int32}
    (h : Ext (a ()) (b ())) : Ext (sourceBinary op x a) (sourceBinary op x b) := by
  cases op <;> simp only [sourceBinary] <;>
    first
    | exact h.map _
    | exact .refl _
    | exact h
    | exact .ite (.refl _) (h.map _)
    | exact h.bind fun _ => .refl _

section
variable {call call' : Call} (le : CallExt call call')
include le

theorem eval_ext (ρ : SourceStore) :
    (∀ e, Ext (evalExpr call ρ e) (evalExpr call' ρ e)) ∧
    ∀ es, Ext (evalArgs call ρ es) (evalArgs call' ρ es) := by
  refine evalExpr.mutual_induct ρ (fun e => Ext (evalExpr call ρ e) (evalExpr call' ρ e))
    (fun es => Ext (evalArgs call ρ es) (evalArgs call' ρ es)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s; rw [evalExpr, evalExpr]; exact .refl _
  · intro x; rw [evalExpr, evalExpr]; exact .refl _
  · intro op a ha; rw [evalExpr, evalExpr]; exact ha.bind fun _ => .refl _
  · intro op a b ha hb
    rw [evalExpr, evalExpr]
    exact ha.bind fun _ => sourceBinary_ext _ _ hb
  · intro c a b hc hb ha
    rw [evalExpr, evalExpr]
    exact hc.bind fun _ => .ite hb ha
  · intro a ha; rw [evalExpr, evalExpr]; exact ha
  · intro f es hidden; rw [evalExpr, evalExpr, if_pos hidden, if_pos hidden]; exact .refl _
  · intro f es hidden hs
    rw [evalExpr, evalExpr, if_neg hidden, if_neg hidden]
    exact hs.bind fun _ => le _ _
  · intro e
    intros
    unfold evalExpr
    split <;> first | exact .refl _ | (exfalso; solve_by_elim)
  · rw [evalArgs, evalArgs]; exact .refl _
  · intro e es he hs
    rw [evalArgs, evalArgs]
    exact he.bind fun _ => hs.bind fun _ => .refl _

theorem evalExpr_ext (ρ : SourceStore) (e : expression) :
    Ext (evalExpr call ρ e) (evalExpr call' ρ e) := (eval_ext le ρ).1 e

theorem evalComputation_ext (ρ : SourceStore) (e : expression) :
    Ext (evalComputation call ρ e) (evalComputation call' ρ e) := by
  unfold evalComputation evalCore
  split
  · exact (evalExpr_ext le ρ _).bind fun _ => .refl _
  · exact (evalExpr_ext le ρ _).bind fun _ => .refl _

theorem evalName_ext (ρ : SourceStore) (d : init_name) :
    Ext (evalName call ρ d) (evalName call' ρ d) := by
  unfold evalName
  split
  · exact .refl _
  · exact (evalExpr_ext le _ _).bind fun _ => .refl _
  · exact .refl _

theorem evalDecl_ext (ρ : SourceStore) (d : definition) :
    Ext (evalDecl call ρ d) (evalDecl call' ρ d) := by
  unfold evalDecl
  split
  · rename_i ns _
    induction ns generalizing ρ with
    | nil => exact .refl _
    | cons n ns ih =>
        rw [List.foldlM_cons, List.foldlM_cons]
        exact (evalName_ext le ρ n).bind fun _ => ih _
  · exact .refl _

theorem runArm_ext (ρ : SourceStore) (ops : List ArmOp) :
    Ext (runArm call ρ ops) (runArm call' ρ ops) := by
  induction ops generalizing ρ with
  | nil => exact .refl _
  | cons op ops ih =>
      cases op <;> simp only [runArm]
      case label | fallback => exact ih ρ
      case effect e => exact (evalComputation_ext le ρ e).bind fun _ => ih _
      case ret e => exact (evalExpr_ext le ρ e).map _
      case stop => exact .refl _

theorem test_ext (ρ : SourceStore) (e : expression) : Ext (test call ρ e) (test call' ρ e) :=
  (evalExpr_ext le ρ e).map _

theorem forTest_ext (ρ : SourceStore) (e : Option expression) :
    Ext (forTest call ρ e) (forTest call' ρ e) := by
  cases e with
  | none => exact .refl _
  | some e => exact test_ext le ρ e

theorem action_ext (ρ : SourceStore) (e : Option expression) :
    Ext (action call ρ e) (action call' ρ e) := by
  cases e with
  | none => exact .refl _
  | some e => exact evalComputation_ext le ρ e

theorem evalSimple_ext (ρ : SourceStore) (s : statement) :
    Ext (evalSimple call ρ s) (evalSimple call' ρ s) := by
  unfold evalSimple
  split
  · exact .refl _
  · exact (evalComputation_ext le ρ _).map _
  · exact (evalDecl_ext le ρ _).map _
  · exact (evalExpr_ext le ρ _).map _
  · exact ((evalExpr_ext le ρ _).bind fun _ => (Ext.refl _).bind fun _ => runArm_ext le ρ _).map _
  · exact .refl _
  · exact .refl _
  · exact .refl _
end

theorem block_ext {f g : SourceStore → statement → Option Flow}
    (step : ∀ ρ s, Ext (f ρ s) (g ρ s)) (ρ : SourceStore) (ss : List statement) :
    Ext (blockWith f ρ ss) (blockWith g ρ ss) := by
  induction ss generalizing ρ with
  | nil => exact .refl _
  | cons s ss ih =>
      apply (step ρ s).bind
      intro x
      cases x <;> first | exact ih _ | exact .refl _

section
variable {call call' : Call} (calls : CallExt call call')
include calls

private theorem for_ext {n m} (step : ∀ ρ s, Ext (run call n ρ s) (run call' m ρ s))
    (ρ : SourceStore) (i c j : Option expression) (b : statement) (l : loc) :
    Ext (run call (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l))
      (run call' (m+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l)) := by
  rw [run_for, run_for]
  refine (action_ext calls ρ i).bind fun σ => (forTest_ext calls σ c).bind ?_
  rintro (_ | _)
  · exact .refl _
  · exact (step σ b).repeat fun τ => (action_ext calls τ j).bind fun _ => step _ _

/-- Both the statement budget and the results of calls can grow. -/
theorem run_ext {n m : Nat} (le : n ≤ m) (ρ : SourceStore) (s : statement) :
    Ext (run call n ρ s) (run call' m ρ s) := by
  induction n generalizing m ρ s with
  | zero => exact .fail _
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          have step := ih (m := m) (by omega)
          cases s
          case BLOCK ss l => exact .close ρ (block_ext step ρ (expandDecls ss))
          case If c a b l =>
            rw [run, run]
            apply (test_ext calls ρ c).bind
            rintro (_ | _)
            · exact step _ _
            · exact step _ _
          case WHILE c b l =>
            rw [run, run]
            apply (test_ext calls ρ c).bind
            rintro (_ | _)
            · exact .refl _
            · exact (step ρ b).repeat fun _ => step _ _
          case DOWHILE c b l =>
            rw [run, run]
            refine (step ρ b).repeat fun σ => (test_ext calls σ c).bind ?_
            rintro (_ | _)
            · exact .refl _
            · exact step _ _
          case FOR i c j b l =>
            rcases i with _ | (a | d)
            · exact for_ext calls step ρ none c j b l
            · exact for_ext calls step ρ (some a) c j b l
            · exact .close ρ (block_ext step ρ (expandDecls (forBlock d c j b l)))
          case CASE | DEFAULT | LABEL | GOTO | ASM => exact .fail _
          all_goals rw [run, run]; exact evalSimple_ext calls ρ _
end

theorem run_mono {call n m ρ s x} (h : run call n ρ s = some x) (le : n ≤ m) :
    run call m ρ s = some x := run_ext (fun _ _ => .refl _) le ρ s _ h

theorem invoke_ext {n m : Nat} (le : n ≤ m) (G : Funs) : CallExt (invoke n G) (invoke m G) := by
  induction n generalizing m G with
  | zero => exact fun _ _ => .fail _
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          have le : n ≤ m := by omega
          exact fun f vs => (Ext.refl _).bind fun d => (Ext.refl _).bind fun ρ =>
            (run_ext (ih le d.2) le ρ _).bind fun _ => .refl _

theorem evalProgram_mono {n m src v} (h : evalProgram n src = some v) (le : n ≤ m) :
    evalProgram m src = some v := by
  obtain _ | _ | n := n
  · contradiction
  · contradiction
  obtain _ | _ | m := m
  · omega
  · omega
  exact (Ext.refl (sourceUnit src)).bind (fun x =>
    (block_ext (run_ext (invoke_ext le _) (by omega)) [] _).bind fun _ => .refl _) _ h

theorem evalProgram_unique {n m src v w} (h : evalProgram n src = some v)
    (k : evalProgram m src = some w) : v = w := by
  rcases Nat.le_total n m with le | le
  · exact Option.some.inj ((evalProgram_mono h le).symm.trans k)
  · exact Option.some.inj (h.symm.trans (evalProgram_mono k le))

end LCC.Cparser.ElabProof.Functions
