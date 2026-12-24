/-
  A value found within some budget is found within every larger one. So
  the value of a unit does not depend on the budget, and "there is a
  budget with this value" describes the terminating executions.
-/
import LCC.Cparser.ElabScalarSemantics

namespace LCC.Cparser.ElabProof.Scalars

/-- `b` has every result of `a`. -/
def Le {α : Type _} (a b : Option α) : Prop := ∀ x, a = some x → b = some x

theorem Le.refl {α : Type _} (a : Option α) : Le a a := fun _ h => h

theorem Le.none {α : Type _} (a : Option α) : Le none a := fun _ h => nomatch h

theorem Le.bind {α β : Type _} {a b : Option α} {f g : α → Option β} (h : Le a b)
    (k : ∀ x, Le (f x) (g x)) : Le (a >>= f) (b >>= g) := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp hy
  exact Option.bind_eq_some_iff.mpr ⟨x, h x hx, k x y hy⟩

theorem Le.map {α β : Type _} {a b : Option α} (f : α → β) (h : Le a b) :
    Le (f <$> a) (f <$> b) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact Option.map_eq_some_iff.mpr ⟨x, h x hx, rfl⟩

def Call.Le (φ ψ : Call) : Prop := ∀ f vs, Scalars.Le (φ f vs) (ψ f vs)

/-- Compare two evaluations that differ in the calls or the budget. -/
macro "compare" : tactic =>
  `(tactic| repeat' first
    | exact Le.refl _
    | assumption
    | refine Le.bind ?_ fun _ => ?_
    | refine Le.map _ ?_
    | split)

variable {Δ : Sigs} {φ ψ : Call} {Γ : Env}

mutual
theorem evalExpr_le (h : φ.Le ψ) (e : expression) (ρ : Store) :
    Le (evalExpr Δ φ Γ ρ e) (evalExpr Δ ψ Γ ρ e) := by
  rw [evalExpr.eq_def, evalExpr.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first | exact evalExpr_le h _ _ | exact evalArgs_le h _ _ _ | exact h _ _
termination_by sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem evalArgs_le (h : φ.Le ψ) (es : List expression) (ks : List Kind) (ρ : Store) :
    Le (evalArgs Δ φ Γ ρ es ks) (evalArgs Δ ψ Γ ρ es ks) := by
  rw [evalArgs.eq_def, evalArgs.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first | exact evalExpr_le h _ _ | exact evalArgs_le h _ _ _
termination_by sizeOf es
decreasing_by all_goals (subst_vars; simp_wf; omega)
end

theorem declareName_le (h : φ.Le ψ) (k : Kind) (ρ : Store) (d : init_name) :
    Le (declareName Δ φ k Γ ρ d) (declareName Δ ψ k Γ ρ d) := by
  unfold declareName
  split <;> compare
  exact evalExpr_le h _ _

theorem declareNames_le (h : φ.Le ψ) (k : Kind) (ns : List init_name) (Γ : Env) (ρ : Store) :
    Le (declareNames Δ φ k Γ ρ ns) (declareNames Δ ψ k Γ ρ ns) := by
  induction ns generalizing Γ ρ with
  | nil => exact .refl _
  | cons n ns ih => exact (declareName_le h k ρ n).bind fun _ => ih _ _

theorem declare_le (h : φ.Le ψ) (ρ : Store) (d : definition) :
    Le (declare Δ φ Γ ρ d) (declare Δ ψ Γ ρ d) := by
  unfold declare
  split <;> compare
  exact declareNames_le h _ _ _ _

theorem test_le (h : φ.Le ψ) (a : Option expression) (ρ : Store) :
    Le (test Δ φ Γ a ρ) (test Δ ψ Γ a ρ) := by
  unfold test
  split <;> compare
  exact evalExpr_le h _ _

theorem action_le (h : φ.Le ψ) (a : Option expression) (ρ : Store) :
    Le (action Δ φ Γ a ρ) (action Δ ψ Γ a ρ) := by
  unfold action
  split <;> compare
  exact evalExpr_le h _ _

theorem andThen_le {k k' : Store → Option Flow} (h : ∀ σ, Le (k σ) (k' σ)) (o : Flow) :
    Le (andThen o k) (andThen o k') := by
  cases o <;> first | exact h _ | exact .refl _

theorem again_le {k k' : Store → Option Flow} (h : ∀ σ, Le (k σ) (k' σ)) (o : Flow) :
    Le (again o k) (again o k') := by
  cases o <;> first | exact h _ | exact .refl _

theorem loop_le {head head' : Store → Option (Bool × Store)} {body body' : Store → Option Flow}
    {next next' : Store → Option Store} (hh : ∀ σ, Le (head σ) (head' σ))
    (hb : ∀ σ, Le (body σ) (body' σ)) (hn : ∀ σ, Le (next σ) (next' σ)) {n m : Nat}
    (le : n ≤ m) (ρ : Store) : Le (loop head body next n ρ) (loop head' body' next' m ρ) := by
  induction n generalizing m ρ with
  | zero => exact .none _
  | succ n ih =>
      obtain _ | m := m
      · omega
      rw [loop, loop]
      refine (hh ρ).bind fun _ => ?_
      dsimp only
      split
      · exact (hb _).bind (again_le fun σ => (hn σ).bind fun _ => ih (by omega) _)
      · exact .refl _

mutual
theorem run_le (h : φ.Le ψ) {n m : Nat} (le : n ≤ m) (R : Kind) (s : statement) (Γ : Env)
    (ρ : Store) : Le (run Δ φ R n Γ ρ s) (run Δ ψ R m Γ ρ s) := by
  rw [run.eq_def, run.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first
    | exact evalExpr_le h _ _
    | exact test_le h _ _
    | exact action_le h _ _
    | exact declare_le h _ _
    | exact run_le h le R _ _ _
    | exact runList_le h le R _ _ _
    | exact resume_le h le R _ _ _ _
    | exact again_le (loop_le (test_le h _) (run_le h le R _ _) (fun _ => .refl _) le) _
    | exact loop_le (test_le h _) (run_le h le R _ _) (action_le h _) le _
    | exact loop_le (test_le h _) (run_le h le R _ _) (fun _ => .refl _) le _
termination_by (sizeOf s, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem runList_le (h : φ.Le ψ) {n m : Nat} (le : n ≤ m) (R : Kind) (ss : List statement)
    (Γ : Env) (ρ : Store) : Le (runList Δ φ R n Γ ρ ss) (runList Δ ψ R m Γ ρ ss) := by
  rw [runList.eq_def, runList.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first
    | exact declare_le h _ _
    | exact run_le h le R _ _ _
    | exact runList_le h le R _ _ _
    | exact andThen_le (runList_le h le R _ _) _
termination_by (sizeOf ss, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem resume_le (h : φ.Le ψ) {n m : Nat} (le : n ≤ m) (R : Kind) (t : Target) (s : statement)
    (Γ : Env) (ρ : Store) : Le (resume Δ φ R n t Γ ρ s) (resume Δ ψ R m t Γ ρ s) := by
  rw [resume.eq_def, resume.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first
    | exact run_le h le R _ _ _
    | exact resume_le h le R _ _ _ _
    | exact resumeList_le h le R _ _ _ _
    | exact again_le (loop_le (test_le h _) (run_le h le R _ _) (fun _ => .refl _) le) _
    | exact again_le (fun σ => (action_le h _ _).bind
        (loop_le (test_le h _) (run_le h le R _ _) (action_le h _) le)) _
termination_by (sizeOf s, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem resumeList_le (h : φ.Le ψ) {n m : Nat} (le : n ≤ m) (R : Kind) (t : Target)
    (ss : List statement) (Γ : Env) (ρ : Store) :
    Le (resumeList Δ φ R n t Γ ρ ss) (resumeList Δ ψ R m t Γ ρ ss) := by
  rw [resumeList.eq_def, resumeList.eq_def Δ ψ]
  split
  all_goals compare
  all_goals first
    | exact resume_le h le R _ _ _ _
    | exact resumeList_le h le R _ _ _ _
    | exact andThen_le (runList_le h le R _ _) _
termination_by (sizeOf ss, 0)
decreasing_by all_goals (subst_vars; simp_wf; omega)
end

theorem finish_le {enter enter' : String → Store → Option Flow}
    (h : ∀ l ρ, Le (enter l ρ) (enter' l ρ)) (last : Option Val) {n m : Nat} (le : n ≤ m)
    (o : Flow) : Le (finish enter last n o) (finish enter' last m o) := by
  induction n generalizing m o with
  | zero => cases o <;> cases m <;> first | exact .refl _ | exact .none _
  | succ n ih =>
      obtain _ | m := m
      · omega
      cases o <;> try exact .refl _
      exact (h _ _).bind (ih (by omega))

theorem runFunction_le (h : φ.Le ψ) {n m : Nat} (le : n ≤ m) (d : Function) (vs : List Val) :
    Le (runFunction Δ φ n d vs) (runFunction Δ ψ m d vs) :=
  Le.bind (.refl _) fun _ => (run_le h le _ _ _ _).bind
    (finish_le (fun _ _ => resume_le h le _ _ _ _ _) _ le)

theorem invoke_le (G : Code) {n m : Nat} (le : n ≤ m) : (invoke G n).Le (invoke G m) := by
  induction n generalizing m with
  | zero => exact fun _ _ => .none _
  | succ n ih =>
      obtain _ | m := m
      · omega
      exact fun _ _ => Le.bind (.refl _) fun _ =>
        runFunction_le (ih (by omega)) (by omega) _ _

theorem evalProgram_mono {n m : Nat} {src : List definition} {v : Int32}
    (h : evalProgram n src = some v) (le : n ≤ m) : evalProgram m src = some v := by
  have : Le (evalProgram n src) (evalProgram m src) := by
    unfold evalProgram
    refine Le.bind (.refl _) fun G => Le.bind (.refl _) fun _ =>
      (runFunction_le (invoke_le G le) le _ _).bind fun _ => .refl _
  exact this v h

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

end LCC.Cparser.ElabProof.Scalars
