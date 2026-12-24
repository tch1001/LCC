/-
  The value of a unit with objects in memory does not depend on the
  budget: a value found within some budget is found within every larger
  one.
-/
import LCC.Cparser.ElabObjectUnit
import LCC.Cparser.ElabScalarMonotone

namespace LCC.Cparser.ElabProof.Objects

open Scalars (Le)
open CSemantics.Objects (Model Out Item Flow Oracle Composites load rvalue operand converted evalUnary evalSecond
  evalBinary evalConditional evalCall evalMore after andThen again switched loop)
open CSemantics.Scalars (Target)

/-! ## Operators -/

section
variable {K : Composites}

theorem load_le {t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (load K t r) (load K t r') := h.bind fun _ => .refl _

theorem rvalue_le {t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (rvalue K t r) (rvalue K t r') := (load_le h).bind fun _ => .refl _

theorem operand_le {s t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (operand K s t r) (operand K s t r') := by
  unfold operand
  split
  · exact rvalue_le h
  · exact load_le h

end

/-- Compare two evaluations that differ in the calls or the budget. -/
macro "compare" : tactic =>
  `(tactic| repeat' first
    | exact Le.refl _
    | assumption
    | refine operand_le ?_
    | refine Le.bind ?_ fun _ => ?_
    | refine Le.map _ ?_
    | split)

section
variable {K : Composites}

theorem assigned_le {s t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (assigned K s t r) (assigned K s t r') := (rvalue_le h).bind fun _ => .refl _

theorem converted_le {s t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (converted K s t r) (converted K s t r') := (operand_le h).bind fun _ => .refl _

theorem evalUnary_le {op} {t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    Le (evalUnary K op t r) (evalUnary K op t r') := by
  unfold evalUnary
  split <;> try split
  all_goals first | exact .refl _ | exact h.bind fun _ => .refl _ | exact (rvalue_le h).bind fun _ => .refl _ | exact (load_le h).bind fun _ => .refl _

theorem evalAccesses_le {t : Ty} {r r' : Option (Out Item)} (h : Le r r') :
    ∀ ops, Le (evalAccesses K t r ops) (evalAccesses K t r' ops)
  | [] => h
  | _ :: ops => Le.bind (.refl _) fun _ => evalUnary_le (evalAccesses_le h ops)

theorem evalSecond_le {t : Ty} {X} {r r' : Option (Out Item)} (h : Le r r') :
    Le (evalSecond K t X r) (evalSecond K t X r') := (rvalue_le h).bind fun _ => .refl _

theorem evalBinary_le {op} {s t : Ty} {u} {l l' : Option (Out Item)}
    {r r' : Mem → Option (Out Item)} (hl : Le l l') (hr : ∀ m, Le (r m) (r' m)) :
    Le (evalBinary K op s t u l r) (evalBinary K op s t u l' r') := by
  unfold evalBinary
  split <;> try split
  all_goals compare
  all_goals exact hr _

theorem evalConditional_le {q s t u : Ty} {c c' : Option (Out Item)}
    {a a' b b' : Mem → Option (Out Item)} (hc : Le c c') (ha : ∀ m, Le (a m) (a' m))
    (hb : ∀ m, Le (b m) (b' m)) :
    Le (evalConditional K q s t u c a b) (evalConditional K q s t u c' a' b') := by
  unfold evalConditional
  compare
  all_goals first | exact ha _ | exact hb _

theorem evalMore_le {r r' : Option (Out Val)} {s s' : Mem → Option (Out (List Val))}
    (hr : Le r r') (hs : ∀ m, Le (s m) (s' m)) : Le (evalMore r s) (evalMore r' s') := by
  unfold evalMore
  compare
  exact hs _

def OracleLe (φ ψ : Oracle) : Prop := ∀ b t vs m, Le (φ b t vs m) (ψ b t vs m)

theorem evalCall_le {φ ψ : Oracle} (h : OracleLe φ ψ) {t : Ty} {f f' : Option (Out Item)}
    {s s' : Mem → List Ty → Option (Out (List Val))} (hf : Le f f')
    (hs : ∀ m ts, Le (s m ts) (s' m ts)) : Le (evalCall K φ t f s) (evalCall K ψ t f' s') := by
  unfold evalCall
  compare
  all_goals first
    | exact hs _ _
    | exact h _ _ _ _

theorem fill_le {φ ψ : Oracle} (h : OracleLe φ ψ) {t s : Ty} {f f' : Option (Out Item)}
    {a a' : Mem → List Ty → Option (Out (List Val))} (hf : Le f f')
    (ha : ∀ m ts, Le (a m ts) (a' m ts)) :
    Le (CSemantics.Objects.Temp.fill K φ t s f a) (CSemantics.Objects.Temp.fill K ψ t s f' a') := by
  unfold CSemantics.Objects.Temp.fill
  compare
  all_goals first
    | exact ha _ _
    | exact h _ _ _ _

theorem content_le {t : Ty} {r r' : Option (Out Block)} (h : Le r r') :
    Le (CSemantics.Objects.Temp.content K t r) (CSemantics.Objects.Temp.content K t r') :=
  h.bind fun _ => .refl _

theorem orNull_le {n m} {r r' : Option (Out Item)} (h : Le r r') :
    Le (orNull K n m r) (orNull K n m r') := by
  unfold orNull; split <;> compare
end

/-! ## Expressions -/

/-- The same activation with other calls. -/
def Ctx.with (Γ : Ctx) (φ : Oracle) : Ctx := { Γ with call := φ }

theorem Ctx.with_result (Γ : Ctx) (φ : Oracle) (t : Ty) : (Γ.with φ).result t = Γ.result t := rfl

theorem confine_le {α} (Γ : Ctx) (φ ψ : Oracle) {r r' : Option (Out α)} (h : Le r r') :
    Le ((Γ.with φ).confine r) ((Γ.with ψ).confine r') := by
  change Le (Γ.confine r) (Γ.confine r')
  unfold Ctx.confine
  split
  · cases r with
    | none => exact .none _
    | some o => cases h _ rfl; exact .refl _
  · exact h

theorem enclose_le (Γ : Ctx) (φ ψ : Oracle) {r r' : Option (Out Flow)} (h : Le r r') :
    Le ((Γ.with φ).enclose r) ((Γ.with ψ).enclose r') := by
  change Le (Γ.enclose r) (Γ.enclose r')
  unfold Ctx.enclose
  split
  · exact h.bind fun _ => .refl _
  · exact h

variable {φ ψ : Oracle} {Γ : Ctx}

theorem after_le {α} {X} {r r' : Option (Out α)} (h : Le r r') : Le (after X r) (after X r') :=
  h.bind fun _ => .refl _

mutual
theorem eval_le (h : OracleLe φ ψ) (ρ : Scope) (e : expression) (m : Mem) :
    Le (eval (Γ.with φ) ρ m e) (eval (Γ.with ψ) ρ m e) := by
  rw [eval.eq_def, eval.eq_def (Γ.with ψ)]
  simp only [Ctx.with_result]
  dsimp only [Ctx.with, Ctx.object]
  split
  all_goals compare
  all_goals first
    | exact eval_le h _ _ _
    | exact evalArgs_le h _ _ _ _
    | exact h _ _ _ _
    | exact orNull_le (eval_le h _ _ _)
    | exact evalUnary_le (eval_le h _ _ _)
    | exact evalAccesses_le (eval_le h _ _ _) _
    | exact evalBinary_le (orNull_le (eval_le h _ _ _)) fun _ => orNull_le (eval_le h _ _ _)
    | exact evalBinary_le (eval_le h _ _ _) fun _ => eval_le h _ _ _
    | exact evalConditional_le (eval_le h _ _ _) (fun _ => orNull_le (eval_le h _ _ _))
        fun _ => orNull_le (eval_le h _ _ _)
    | exact converted_le (eval_le h _ _ _)
    | exact evalCall_le h (eval_le h _ _ _) fun _ _ => evalArgs_le h _ _ _ _
    | exact evalParts_le h _ _ _ _ _ _
    | exact content_le (fill_le h (eval_le h _ _ _) fun _ _ => evalArgs_le h _ _ _ _)
termination_by (sizeOf e, 0)
decreasing_by all_goals (subst_vars; try have := selection_size ‹_›); (simp_wf <;> omega)

theorem evalArgs_le (h : OracleLe φ ψ) (ρ : Scope) (es : List expression) (ts : List Ty) (m : Mem) :
    Le (evalArgs (Γ.with φ) ρ m es ts) (evalArgs (Γ.with ψ) ρ m es ts) := by
  rw [evalArgs.eq_def, evalArgs.eq_def (Γ.with ψ)]
  split
  · exact .refl _
  · exact Le.bind (.refl _) fun _ => evalMore_le (converted_le (eval_le h _ _ _))
      fun _ => evalArgs_le h _ _ _ _
  · exact .refl _
termination_by (sizeOf es, 0)
decreasing_by all_goals (subst_vars; simp_wf <;> omega)

theorem evalParts_le (h : OracleLe φ ψ) (ρ : Scope) (b : Block) (i : init_expression) (ss : List Step)
    (within : ∀ s ∈ ss, s.Within (sizeOf i)) (m : Mem) :
    Le (evalParts (Γ.with φ) ρ b i ss within m) (evalParts (Γ.with ψ) ρ b i ss within m) := by
  match ss with
  | [] => rw [evalParts, evalParts]; exact .refl _
  | ⟨o, t, .expr e⟩ :: ss =>
      have := within _ List.mem_cons_self _ rfl
      rw [evalParts, evalParts]
      exact Le.bind (.refl _) fun _ => Le.bind (assigned_le (eval_le h _ _ _)) fun _ =>
        Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => after_le (evalParts_le h _ _ _ _ _ _)
  | ⟨o, t, .number _⟩ :: ss | ⟨o, t, .real⟩ :: ss | ⟨o, t, .null⟩ :: ss =>
      rw [evalParts, evalParts]
      exact Le.bind (.refl _) fun _ =>
        Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => after_le (evalParts_le h _ _ _ _ _ _)
termination_by (sizeOf i, ss.length)
decreasing_by all_goals (simp_wf <;> omega)
end

theorem value_le (h : OracleLe φ ψ) (ρ : Scope) (e : expression) (m : Mem) :
    Le (value (Γ.with φ) ρ m e) (value (Γ.with ψ) ρ m e) := by
  unfold value
  compare
  exact eval_le h _ _ _

theorem valueAt_le (h : OracleLe φ ψ) (ρ : Scope) (t : Ty) (e : expression) (m : Mem) :
    Le (valueAt (Γ.with φ) ρ t m e) (valueAt (Γ.with ψ) ρ t m e) := by
  unfold valueAt
  compare
  exact eval_le h _ _ _

theorem test_le (h : OracleLe φ ψ) (ρ : Scope) (e : Option expression) (m : Mem) :
    Le (test (Γ.with φ) ρ m e) (test (Γ.with ψ) ρ m e) := by
  unfold test
  split
  · exact .refl _
  · exact Le.bind (.refl _) fun _ => (rvalue_le (eval_le h _ _ _)).bind fun _ => .refl _

theorem deliver_le (h : OracleLe φ ψ) (ρ : Scope) (t : Ty) (e : expression) (m : Mem) :
    Le (deliver (Γ.with φ) ρ t m e) (deliver (Γ.with ψ) ρ t m e) :=
  Le.bind (.refl (typeOf Γ.env ρ e)) fun _ =>
    load_le (evalBinary_le (.refl _) fun _ => eval_le h _ _ _)

theorem action_le (h : OracleLe φ ψ) (ρ : Scope) (e : Option expression) (m : Mem) :
    Le (action (Γ.with φ) ρ m e) (action (Γ.with ψ) ρ m e) := by
  unfold action
  split
  · exact .refl _
  · exact (value_le h _ _ _).bind fun _ => .refl _

/-! ## Declarations -/

theorem source_le (h : OracleLe φ ψ) (ρ : Scope) (t : Ty) (m : Mem) (s : Source) :
    Le (s.valueAt (Γ.with φ) ρ t m) (s.valueAt (Γ.with ψ) ρ t m) := by
  cases s with
  | expr e => exact Le.bind (.refl _) fun _ => assigned_le (eval_le h _ _ _)
  | number | real | null => exact .refl _

theorem assignAll_le (h : OracleLe φ ψ) (ρ : Scope) (b : Block) (ss : List Step) (m : Mem) :
    Le (assignAll (Γ.with φ) ρ b ss m) (assignAll (Γ.with ψ) ρ b ss m) := by
  induction ss generalizing m with
  | nil => exact .refl _
  | cons s ss ih =>
      rw [assignAll, assignAll]
      exact (source_le h _ _ _ _).bind fun _ => Le.bind (.refl _) fun _ => Le.bind (.refl _)
        fun _ => after_le (ih _)

theorem start_le (h : OracleLe φ ψ) (ls : List Local) (m : Mem) :
    Le (start (Γ.with φ) ls m) (start (Γ.with ψ) ls m) := by
  induction ls generalizing m with
  | nil => exact .refl _
  | cons l ls ih =>
      rw [start, start]
      split
      · exact ih m
      · refine Le.bind (.refl _) fun _ => ?_
        dsimp only
        split
        · exact ih _
        · exact Le.bind (.refl _) fun _ => (assignAll_le h _ _ _ _).bind fun _ => after_le (ih _)

/-! ## Statements -/

theorem andThen_le {k k' : Mem → Option (Out Flow)} (h : ∀ m, Le (k m) (k' m)) (o : Out Flow) :
    Le (andThen o k) (andThen o k') := by
  obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;> first | exact after_le (h _) | exact .refl _

theorem again_le {k k' : Mem → Option (Out Flow)} (h : ∀ m, Le (k m) (k' m)) (o : Out Flow) :
    Le (again o k) (again o k') := by
  obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;> first | exact after_le (h _) | exact .refl _

theorem loop_le {head head' : Mem → Option (Out Bool)} {body body' : Mem → Option (Out Flow)}
    {next next' : Mem → Option (Out Unit)} (hh : ∀ m, Le (head m) (head' m))
    (hb : ∀ m, Le (body m) (body' m)) (hn : ∀ m, Le (next m) (next' m)) {n k : Nat}
    (le : n ≤ k) (m : Mem) : Le (loop head body next n m) (loop head' body' next' k m) := by
  induction n generalizing k m with
  | zero => exact .none _
  | succ n ih =>
      obtain _ | k := k
      · omega
      rw [loop, loop]
      refine (hh m).bind fun _ => ?_
      dsimp only
      split
      · exact after_le ((hb _).bind (again_le fun m => (hn m).bind fun _ =>
          after_le (ih (by omega) _)))
      · exact .refl _

mutual
theorem run_le (h : OracleLe φ ψ) {n k : Nat} (le : n ≤ k) (R : Ty) (s : statement) (ρ : Scope)
    (m : Mem) : Le (run (Γ.with φ) R n ρ m s) (run (Γ.with ψ) R k ρ m s) := by
  rw [run.eq_def, run.eq_def (Γ.with ψ)]
  split
  all_goals first
    | exact .refl _
    | exact (value_le h _ _ _).bind fun _ => .refl _
    | exact run_le h le R _ _ _
    | (split
       · exact (valueAt_le h _ _ _ _).bind fun _ => .refl _
       · exact (deliver_le h _ _ _ _).bind fun _ => .refl _)
    | exact (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _)) (action_le h _ _) le _)
    | exact (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _))
          (fun _ => confine_le _ _ _ (action_le h _ _ _)) le _)
    | exact (enclose_le _ _ _ (run_le h le R _ _ _)).bind (again_le
        (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _)) (action_le h _ _) le))
    | exact (action_le h _ _ _).bind fun _ => after_le
        (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _))
          (fun _ => confine_le _ _ _ (action_le h _ _ _)) le _)
    | exact Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => (runList_le h le R _ _ _).bind
        fun _ => .refl _
    | exact Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => (start_le h _ _).bind fun _ =>
        (after_le (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _))
          (fun _ => confine_le _ _ _ (action_le h _ _ _)) le _)).bind
          fun _ => .refl _
    | (refine (test_le h _ _ _).bind fun _ => ?_
       dsimp only
       split <;> first
        | exact .refl _
        | exact after_le (run_le h le R _ _ _))
    | (refine (value_le h _ _ _).bind fun _ => Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => ?_
       dsimp only
       split
       · exact .refl _
       · exact after_le ((resume_le h le R _ _ _ _).map _))
termination_by (sizeOf s, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem runList_le (h : OracleLe φ ψ) {n k : Nat} (le : n ≤ k) (R : Ty) (ss : List statement)
    (ρ : Scope) (m : Mem) : Le (runList (Γ.with φ) R n ρ m ss) (runList (Γ.with ψ) R k ρ m ss) := by
  rw [runList.eq_def, runList.eq_def (Γ.with ψ)]
  split
  all_goals first
    | exact .refl _
    | exact Le.bind (.refl _) fun _ => (start_le h _ _).bind fun _ =>
        after_le (runList_le h le R _ _ _)
    | exact (run_le h le R _ _ _).bind (andThen_le (runList_le h le R _ _))
termination_by (sizeOf ss, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem resume_le (h : OracleLe φ ψ) {n k : Nat} (le : n ≤ k) (R : Ty) (t : Target)
    (s : statement) (ρ : Scope) (m : Mem) :
    Le (resume (Γ.with φ) R n t ρ m s) (resume (Γ.with ψ) R k t ρ m s) := by
  rw [resume.eq_def, resume.eq_def (Γ.with ψ)]
  split
  all_goals first
    | exact .refl _
    | exact (enclose_le _ _ _ (resume_le h le R _ _ _ _)).bind (again_le
        (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _)) (action_le h _ _) le))
    | exact (enclose_le _ _ _ (resume_le h le R _ _ _ _)).bind (again_le fun _ =>
        (confine_le _ _ _ (action_le h _ _ _)).bind fun _ => after_le
        (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _))
          (fun _ => confine_le _ _ _ (action_le h _ _ _)) le _))
    | exact Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ =>
        (resumeList_le h le R _ _ _ _).bind fun _ => .refl _
    | exact Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ => Le.bind (.refl _) fun _ =>
        (enclose_le _ _ _ (resume_le h le R _ _ _ _)).bind fun _ => (again_le (fun _ =>
          (confine_le _ _ _ (action_le h _ _ _)).bind fun _ => after_le
          (loop_le (fun _ => confine_le _ _ _ (test_le h _ _ _))
          (fun _ => enclose_le _ _ _ (run_le h le R _ _ _))
          (fun _ => confine_le _ _ _ (action_le h _ _ _)) le _)) _).bind
            fun _ => .refl _
    | (split <;> first
        | exact .refl _
        | exact run_le h le R _ _ _
        | exact resume_le h le R _ _ _ _
        | exact (resume_le h le R _ _ _ _).map _)
termination_by (sizeOf s, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem resumeList_le (h : OracleLe φ ψ) {n k : Nat} (le : n ≤ k) (R : Ty) (t : Target)
    (ss : List statement) (ρ : Scope) (m : Mem) :
    Le (resumeList (Γ.with φ) R n t ρ m ss) (resumeList (Γ.with ψ) R k t ρ m ss) := by
  rw [resumeList.eq_def, resumeList.eq_def (Γ.with ψ)]
  split
  all_goals first
    | exact .refl _
    | exact Le.bind (.refl _) fun _ => resumeList_le h le R _ _ _ _
    | (split
       · exact (resume_le h le R _ _ _ _).bind (andThen_le (runList_le h le R _ _))
       · exact resumeList_le h le R _ _ _ _)
termination_by (sizeOf ss, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)
end

/-! ## Functions and units -/

theorem finish_le {enter enter' : String → Mem → Option (Out Flow)}
    (h : ∀ l m, Le (enter l m) (enter' l m)) (last : Option Val) {n k : Nat} (le : n ≤ k)
    (o : Out Flow) : Le (finish enter last n o) (finish enter' last k o) := by
  induction n generalizing k o with
  | zero =>
      obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;> cases k <;>
        first | exact .refl _ | exact .none _
  | succ n ih =>
      obtain _ | k := k
      · omega
      obtain ⟨_ | _ | _ | _ | _, m, X⟩ := o <;> try exact .refl _
      exact (h _ _).bind fun _ => after_le (ih (by omega) _)

theorem runFunction_le (h : OracleLe φ ψ) {n k : Nat} (le : n ≤ k) {ce sy li} (d : Function)
    (vs : List Val) (m : Mem) :
    Le (runFunction ce sy li φ n d vs m) (runFunction ce sy li ψ k d vs m) := by
  unfold runFunction
  refine Le.bind (.refl _) fun ls => Le.bind (.refl _) fun m₂ => ?_
  let Γ : Ctx :=
    ⟨ce, sy, li, φ, (CSemantics.Objects.allocate (d.objects ce ls) m).1, d.scope.temps⟩
  dsimp only
  exact (enclose_le Γ φ ψ (run_le (Γ := Γ) h le _ _ _ _)).bind fun _ =>
    (finish_le (fun _ _ => enclose_le Γ φ ψ (resume_le (Γ := Γ) h le _ _ _ _ _)) _ le _).bind
      fun _ => .refl _

theorem call_le (X : Model) {ce sy li} (code : Block → Option Callee) {n k : Nat} (le : n ≤ k) :
    OracleLe (call X ce sy li code n) (call X ce sy li code k) := by
  induction n generalizing k with
  | zero => exact fun _ _ _ _ => .none _
  | succ n ih =>
      obtain _ | k := k
      · omega
      refine fun _ _ _ _ => Le.bind (.refl _) fun f => ?_
      cases f with
      | defined f =>
          exact Le.bind (.refl _) fun _ => runFunction_le (ih (by omega)) (by omega) _ _ _
      | external => exact .refl _

theorem tableStart_le (X : Model) {n k : Nat} (le : n ≤ k) (T : Table) (os : List Object) :
    Le (T.start X n os) (T.start X k os) := by
  refine Le.bind (.refl _) fun I => ?_
  split
  · exact runFunction_le (call_le X I.code le) le _ _ _
  · exact .refl _

theorem evalProgram_mono {n k : Nat} {src : List definition} {v : Int32} {τ : Bool}
    (h : evalProgram n src τ = some v) (le : n ≤ k) : evalProgram k src τ = some v :=
  (Le.bind (.refl (table src τ)) fun T => (tableStart_le .none le T _).bind fun _ => .refl _ :
    Le (evalProgram n src τ) (evalProgram k src τ)) v h

theorem behave_mono {X : Model} {n k : Nat} {src : List definition} {o : Int32 × Trace}
    {τ : Bool} (h : behave X n src τ = some o) (le : n ≤ k) : behave X k src τ = some o :=
  (Le.bind (.refl (table src τ)) fun T => (tableStart_le X le T _).bind fun _ => .refl _ :
    Le (behave X n src τ) (behave X k src τ)) o h

/-- The unit terminates with this exit value. -/
def Returns (src : List definition) (v : Int32) : Prop := ∃ n, evalProgram n src = some v

theorem Returns.unique {src : List definition} {v w : Int32} (h : Returns src v)
    (k : Returns src w) : v = w := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  have a := evalProgram_mono hn (Nat.le_max_left n m)
  have b := evalProgram_mono hm (Nat.le_max_right n m)
  exact Option.some.inj (a.symm.trans b)

theorem returns_iff {src : List definition} {v : Int32} :
    Returns src v ↔ ∃ n, ∀ m, n ≤ m → evalProgram m src = some v :=
  ⟨fun ⟨n, h⟩ => ⟨n, fun _ le => evalProgram_mono h le⟩, fun ⟨n, h⟩ => ⟨n, h n (Nat.le_refl _)⟩⟩

/-- With external functions that behave like `X`, the unit makes the events
    `t` and terminates with the exit value `v`. With `temps`, functions can
    return structures. -/
def Behaves (X : Model) (src : List definition) (t : Trace) (v : Int32) (temps : Bool := false) :
    Prop := ∃ n, behave X n src temps = some (v, t)

theorem Behaves.unique {X : Model} {src : List definition} {t u : Trace} {v w : Int32} {τ : Bool}
    (h : Behaves X src t v τ) (k : Behaves X src u w τ) : v = w ∧ t = u := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  have a := behave_mono hn (Nat.le_max_left n m)
  have b := behave_mono hm (Nat.le_max_right n m)
  cases a.symm.trans b
  exact ⟨rfl, rfl⟩

theorem behaves_iff {X : Model} {src : List definition} {t : Trace} {v : Int32} {τ : Bool} :
    Behaves X src t v τ ↔ ∃ n, ∀ m, n ≤ m → behave X m src τ = some (v, t) :=
  ⟨fun ⟨n, h⟩ => ⟨n, fun _ le => behave_mono h le⟩, fun ⟨n, h⟩ => ⟨n, h n (Nat.le_refl _)⟩⟩

end LCC.Cparser.ElabProof.Objects
