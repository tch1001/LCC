/-
  On a body without calls the new evaluator and the scoped loop evaluator
  are the same function, at every budget and also where both fail.
-/
import LCC.Cparser.CallAdequacy

namespace LCC.Cparser.CSemantics.Calls
open Loops (Flow sequence repeatFrom liftOutcome)

variable {φ : Oracle} {ids : List C.ident}

/-- With no function in scope the grammar admits no call. -/
theorem evalExp_pure (ρ : Nat → Option Int32) {a : C.exp} (h : expOk [] ids a) :
    evalExp φ ρ a = CSemantics.evalExp ρ a := by
  revert h
  refine (evalExp.mutual_induct (fun a => expOk [] ids a → evalExp φ ρ a = CSemantics.evalExp ρ a)
    (fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 a
  · intro n t _; rw [evalExp, CSemantics.evalExp]
  · intro id _; rw [evalExp, CSemantics.evalExp]
  · intro op e ih h
    rw [expOk, Bool.and_eq_true] at h
    rw [evalExp, CSemantics.evalExp, ih h.2]
  · intro op a b iha ihb h
    simp only [expOk, Bool.and_eq_true] at h
    rw [evalExp, CSemantics.evalExp, iha h.1.2, ihb h.2]
  · intro c t f ihc ihf iht h
    simp only [expOk, Bool.and_eq_true] at h
    rw [evalExp, CSemantics.evalExp, ihc h.1.1, iht h.1.2, ihf h.2]
  · intro e ih h
    rw [expOk] at h
    rw [evalExp, CSemantics.evalExp, ih h]
  · intro id ps args _ h
    simp [expOk] at h
  · intro e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h
    rw [expOk] at h
    all_goals first | contradiction | assumption
  · trivial
  · intros; trivial

theorem execExp_pure (ρ : Store) {e : C.exp} (h : effectOk [] ids e) :
    execExp φ ρ e = CSemantics.execExp ρ e := by
  revert h
  unfold effectOk execExp CSemantics.execExp
  generalize lowerEffect e = a
  unfold execCore CSemantics.execCore
  intro h
  split at h
  · rw [evalExp_pure _ (Bool.and_eq_true _ _ |>.mp h).2]
  · rename_i hn
    split
    · exact (hn _ _ rfl).elim
    · rw [evalExp_pure _ h]

theorem declare_pure (ρ : Store) {d : C.decl} (h : declOk [] ids d) :
    declare φ ρ d = CSemantics.declare ρ d := by
  unfold declOk at h
  split at h
  · rfl
  · simp only [declare, CSemantics.declare, evalExp_pure _ h]
  · contradiction

theorem runArm_pure {ops : List SwitchOp} (h : ops.all (opOk [] ids)) (ρ : Store) :
    runArm φ ρ ops = CSemantics.runArm ρ ops := by
  induction ops generalizing ρ with
  | nil => rfl
  | cons op ops ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | stop => rfl
    | caseOf | fallback => exact ih h.2 ρ
    | ret e => rw [runArm, CSemantics.runArm, evalExp_pure _ h.1]
    | effect e =>
      rw [runArm, CSemantics.runArm, execExp_pure _ h.1]
      exact congrArg _ (funext fun τ => ih h.2 τ)

/-- The selected suffix consists of operations of the switch itself. -/
theorem defaultTarget_all {q : SwitchOp → Bool} {ops : List SwitchOp} (h : ops.all q) :
    (defaultTarget ops).all q := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases op <;> first | exact ih h.2 | exact h.2

theorem selectTarget_all {q : SwitchOp → Bool} {ops other : List SwitchOp} (v : Int32)
    (ho : other.all q) (h : ops.all q) : (selectTarget v other ops).all q := by
  induction ops with
  | nil => exact ho
  | cons op ops ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | caseOf n =>
      rw [selectTarget]
      split
      · exact h.2
      · exact ih h.2
    | _ => exact ih h.2

theorem evalSwitch_pure (ρ : Store) {e : C.exp} {body : C.stmt} (he : expOk [] ids e)
    (hb : switchOk [] ids body) :
    evalSwitch φ ρ e body = CSemantics.evalSwitch ρ e body := by
  unfold switchOk at hb
  split at hb
  · rename_i ops ho
    rw [evalSwitch, CSemantics.evalSwitch, evalExp_pure _ he, ho]
    exact congrArg _ (funext fun v => runArm_pure
      (selectTarget_all v (defaultTarget_all hb) hb) ρ)
  · contradiction

theorem test_pure (ρ : Store) {a : C.exp} (h : expOk [] ids a) :
    test φ ρ a = Loops.test ρ a := by rw [test, Loops.test, evalExp_pure _ h]

theorem action_pure (ρ : Store) {s : C.stmt} (h : clauseOk [] ids s) :
    action φ ρ s = Loops.action ρ s := by
  unfold clauseOk at h
  split at h
  · simp [action, Loops.action, evalStmt]
  · rw [action, Loops.action, evalStmt, execExp_pure _ h]
    cases CSemantics.execExp ρ _ <;> rfl
  · contradiction

theorem block_pure {n : Nat}
    (ih : ∀ {ids : List C.ident} {ρ : Store} {s : C.stmt}, stmtOk [] ids s →
      run φ n ρ s = ScopedLoops.run n ρ s)
    (hd : ∀ {ids : List C.ident} {ρ : Store} {d : C.decl} {loc : C.location}, declOk [] ids d →
      run φ n ρ ⟨.Sdecl d, loc⟩ = ScopedLoops.run n ρ ⟨.Sdecl d, loc⟩)
    {ss : List C.stmt} {ids : List C.ident} (h : blockOk [] ids ss) (ρ : Store) :
    TypedLoops.blockWith (run φ n) ρ ss = TypedLoops.blockWith (ScopedLoops.run n) ρ ss := by
  induction ss generalizing ids ρ with
  | nil => rfl
  | cons s ss it =>
    have hx : run φ n ρ s = ScopedLoops.run n ρ s ∧ ∃ js, blockOk [] js ss := by
      unfold blockOk at h
      split at h
      · contradiction
      · rename_i he
        cases he
        rw [Bool.and_eq_true] at h
        exact ⟨hd h.1, _, h.2⟩
      · rename_i he
        cases he
        rw [Bool.and_eq_true] at h
        exact ⟨ih h.1, _, h.2⟩
    obtain ⟨hs, js, ht⟩ := hx
    rw [TypedLoops.blockWith, TypedLoops.blockWith, hs]
    exact congrArg _ (funext fun o => by cases o <;> first | rfl | exact it ht _)

theorem run_pure (n : Nat) {ids : List C.ident} (ρ : Store) {s : C.stmt} (h : stmtOk [] ids s) :
    run φ n ρ s = ScopedLoops.run n ρ s := by
  induction n generalizing ids ρ s with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨d, loc⟩
    cases d
    case Sreturn e =>
      cases e with
      | none => simp [stmtOk] at h
      | some e =>
        rw [stmtOk] at h
        rw [run, ScopedLoops.run, evalStmt, evalExp_pure _ h]
        cases CSemantics.evalExp (read ρ) e <;> rfl
        all_goals simp
    all_goals simp only [stmtOk, Bool.and_eq_true] at h <;> try contradiction
    case Sskip => simp [run, ScopedLoops.run, evalStmt, liftOutcome]
    case Sbreak | Scontinue => rfl
    case Sdo e =>
      simp only [run, ScopedLoops.run, evalStmt, execExp_pure ρ h]
      cases CSemantics.execExp ρ e <;> rfl
    case Sswitch e body =>
      simp only [run, ScopedLoops.run, evalStmt, evalSwitch_pure ρ h.1 h.2]
      rfl
    case Sblock ss =>
      simp only [run, ScopedLoops.run]
      rw [block_pure (fun h => ih _ h) ?_ h]
      intro ids ρ d loc hd
      cases n with
      | zero => rfl
      | succ n =>
        simp only [run, ScopedLoops.run, evalStmt, declare_pure ρ hd]
        cases CSemantics.declare ρ d <;> rfl
    case Sseq s t =>
      simp only [run, ScopedLoops.run, ih _ h.1, ih _ h.2]
    case Sif a s t =>
      simp only [run, ScopedLoops.run, test_pure _ h.1.1, ih _ h.1.2, ih _ h.2]
    case Swhile a b =>
      have hw : stmtOk [] ids ⟨.Swhile a b, loc⟩ := by simpa [stmtOk] using h
      simp only [run, ScopedLoops.run, test_pure _ h.1, ih _ h.2, ih _ hw]
    case Sdowhile b a =>
      have hw : stmtOk [] ids ⟨.Sdowhile b a, loc⟩ := by simpa [stmtOk] using h
      simp only [run, ScopedLoops.run, test_pure _ h.1, ih _ h.2, ih _ hw]
    case Sfor i a j b =>
      have hw : stmtOk [] ids ⟨.Sfor ⟨.Sskip, loc⟩ a j b, loc⟩ := by
        simpa [stmtOk, clauseOk, and_assoc] using h.2 |> fun hb => ⟨h.1.1.2, h.1.2, hb⟩
      simp only [run, ScopedLoops.run, action_pure _ h.1.1.1, test_pure _ h.1.1.2,
        action_pure _ h.1.2, ih _ h.2, ih _ hw]

/-- On main, the general rule for entering a function is the old frame. -/
theorem enter_main {f : C.fundef} (hn : f.fd_name.name = "main") :
    enter f [] = LoopProof.frame f := by
  unfold enter LoopProof.frame header
  rcases f with ⟨sto, inl, name, attr, ret, ps, va, ds, body⟩
  cases ps with
  | nil =>
    simp only at hn
    simp only [hn, bindParams, bind, Option.bind_some, beq_self_eq_true, Bool.true_and,
      List.isEmpty_nil, Bool.and_true]
    split <;> simp [guard]
  | cons p ps =>
    rcases p with ⟨id, ty⟩
    have hx : bindParams [] ((id, ty) :: ps) [] = none := by simp [bindParams]
    have hg : (guard (false = true) : Option Unit) = none := rfl
    simp only [hx, List.isEmpty_cons, Bool.and_false, Bool.false_and, hg]
    simp only [bind, Option.bind_none]
    exact Option.bind_fun_none _

theorem findMain_name {p : C.program} {fs : List C.fundef} (h : findMain p = some fs) :
    ∀ f ∈ fs, f.fd_name.name = "main" := by
  fun_induction findMain p generalizing fs with
  | case1 => cases h; simp
  | case2 f loc gs ih =>
    obtain ⟨gs', hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    split
    · rename_i hm
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨beq_iff_eq.mp hm, ih hg⟩
    · exact ih hg
  | case3 => contradiction
  | case4 _ _ _ _ _ ih => exact ih h
  | case5 => contradiction

/-- Where main makes no call, the new program semantics is the one used by
    the loop pipeline, for any other functions in the unit. -/
theorem runProgram_scoped {p : C.program} {f : C.fundef} (hf : findMain p = some [f])
    (hb : stmtOk [] (frameIds f) f.fd_body) (n : Nat) :
    runProgram n p = ScopedLoops.runProgram n p := by
  unfold runProgram ScopedLoops.runProgram LoopProof.observe LoopProof.entry runFun
  rw [hf]
  simp only [bind, Option.bind_some, enter_main (findMain_name hf f (by simp))]
  cases LoopProof.frame f with
  | none => rfl
  | some ρ =>
    simp only [Option.bind_some, run_pure n ρ hb, pure]
    rcases ScopedLoops.run n ρ f.fd_body with _ | (_ | _ | _ | _) <;> rfl

end LCC.Cparser.CSemantics.Calls
