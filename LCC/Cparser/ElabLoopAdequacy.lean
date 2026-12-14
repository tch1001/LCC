/-
  Recover a finite natural-semantics derivation from a successful run.
  This direction never infers a fact about divergence from a timeout.
-/
import LCC.Cparser.ElabLoopRealize

namespace LCC.Cparser.ElabProof.Loops

private theorem repeat_cases {x k y} (h : repeatFrom x k = some y) :
    Exit x y ∨ ∃ σ, Again x σ ∧ k σ = some y := by
  cases x with
  | normal ρ => exact .inr ⟨ρ, .normal, h⟩
  | continued ρ => exact .inr ⟨ρ, .continued, h⟩
  | broken _ => cases h; exact .inl .broken
  | returned _ => cases h; exact .inl .returned

private theorem close_some {ρ x y} (h : close ρ x = some y) :
    ∃ v, x = some v ∧ close ρ (some v) = some y := by
  cases x with
  | none => contradiction
  | some v => exact ⟨v, rfl, h⟩

private theorem list_exec {n}
    (step : ∀ {ρ s x}, run n ρ s = some x → Exec ρ s x)
    {ρ ss x} (h : runBlock n ρ ss = some x) : ExecList ρ ss x := by
  induction ss generalizing ρ with
  | nil => cases h; exact .nil
  | cons s ss ih =>
      rw [runBlock_cons] at h
      obtain ⟨out, first, rest⟩ := Option.bind_eq_some_iff.mp h
      cases out with
      | normal σ => exact .cons (step first) (ih rest)
      | broken _ => cases rest; exact .jump (step first) .broken
      | continued _ => cases rest; exact .jump (step first) .continued
      | returned _ => cases rest; exact .jump (step first) .returned

private theorem for_exec {n}
    (step : ∀ {ρ s x}, run n ρ s = some x → Exec ρ s x)
    {ρ x} (i c j : Option expression) (b : statement) (l : loc)
    (h : run (n+1) ρ (.FOR (i.map for_clause.FC_EXP) c j b l) = some x) :
    Exec ρ (.FOR (i.map for_clause.FC_EXP) c j b l) x := by
  rw [run_for] at h
  obtain ⟨σ, init, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
  · cases h; exact .forFalse init test
  · simp only [↓reduceIte] at h
    obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
    rcases repeat_cases h with stop | ⟨τ, back, h⟩
    · exact .forExit init test (step first) stop
    · obtain ⟨ν, inc, rest⟩ := Option.bind_eq_some_iff.mp h
      exact .forAgain init test (step first) back inc (step rest)

theorem run_exec {n ρ s x} (h : run n ρ s = some x) : Exec ρ s x := by
  induction n generalizing ρ s x with
  | zero => contradiction
  | succ n ih =>
    cases s with
    | NOP => simp [run, ElabProof.evalStmt, liftOutcome] at h; subst x; exact .nop
    | BREAK => cases h; exact .breakLoop
    | CONTINUE => cases h; exact .continueLoop
    | COMPUTATION e =>
        cases a : evalComputation ρ e <;> simp [run, ElabProof.evalStmt, a, liftOutcome] at h
        subst x; exact .computation a
    | DEFINITION d =>
        cases a : evalDecl ρ d <;> simp [run_declaration, a] at h
        subst x; exact .declaration a
    | RETURN e =>
        cases e with
        | none => simp [run, ElabProof.evalStmt] at h
        | some e =>
            cases a : evalExpr (sourceEnv ρ) e <;>
              simp [run, ElabProof.evalStmt, a, liftOutcome] at h
            subst x; exact .returnValue a
    | SWITCH e b =>
        cases a : evalSwitch ρ e b <;> simp [run, ElabProof.evalStmt, a] at h
        subst x; exact .switch a
    | BLOCK =>
        rw [run_block] at h
        obtain ⟨_, r, restore⟩ := close_some h
        exact .block (list_exec ih r) restore
    | If =>
        rw [run] at h
        obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
        · exact .no test (ih h)
        · exact .yes test (ih h)
    | WHILE =>
        rw [run] at h
        obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
        · cases h; exact .whileFalse test
        · simp only [↓reduceIte] at h
          obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
          rcases repeat_cases h with stop | ⟨_, back, rest⟩
          · exact .whileExit test (ih first) stop
          · exact .whileAgain test (ih first) back (ih rest)
    | DOWHILE =>
        rw [run] at h
        obtain ⟨v, first, h⟩ := Option.bind_eq_some_iff.mp h
        rcases repeat_cases h with stop | ⟨_, back, h⟩
        · exact .doExit (ih first) stop
        · obtain ⟨(_ | _), test, h⟩ := Option.bind_eq_some_iff.mp h
          · cases h; exact .doFalse (ih first) back test
          · exact .doAgain (ih first) back test (ih h)
    | FOR i c j b l =>
        rcases i with _ | (a | d)
        · exact for_exec ih none c j b l h
        · exact for_exec ih (some a) c j b l h
        · rw [run_forDecl] at h
          obtain ⟨_, r, restore⟩ := close_some h
          obtain ⟨_, init, body⟩ := Option.bind_eq_some_iff.mp r
          exact .forDecl init (ih body) restore
    | _ => simp [run, ElabProof.evalStmt] at h

theorem runBlock_exec {n ρ ss x} (h : runBlock n ρ ss = some x) : ExecList ρ ss x :=
  list_exec run_exec h

theorem exec_iff {ρ s x} : Exec ρ s x ↔ ∃ n, run n ρ s = some x :=
  ⟨Exec.realized, fun ⟨_, h⟩ => run_exec h⟩

theorem execList_iff {ρ ss x} : ExecList ρ ss x ↔ ∃ n, runBlock n ρ ss = some x :=
  ⟨ExecList.realized, fun ⟨_, h⟩ => runBlock_exec h⟩

theorem Exec.unique {ρ s x y} (a : Exec ρ s x) (b : Exec ρ s y) : x = y := by
  obtain ⟨n, r⟩ := a.realized
  obtain ⟨m, t⟩ := b.realized
  exact Option.some.inj ((run_mono r (Nat.le_max_left n m)).symm.trans
    (run_mono t (Nat.le_max_right n m)))

theorem ExecList.unique {ρ ss x y} (a : ExecList ρ ss x) (b : ExecList ρ ss y) : x = y := by
  obtain ⟨n, r⟩ := a.realized
  obtain ⟨m, t⟩ := b.realized
  exact Option.some.inj ((runBlock_mono r (Nat.le_max_left n m)).symm.trans
    (runBlock_mono t (Nat.le_max_right n m)))

theorem evalProgram_terminates {n src v} (h : evalProgram n src = some v) : Terminates src v := by
  obtain _ | _ | n := n
  · contradiction
  · contradiction
  cases hs : sourceBody src with
  | none => simp [evalProgram, hs] at h
  | some ss =>
      rw [evalProgram_body hs] at h
      obtain ⟨x, exec, result⟩ := Option.bind_eq_some_iff.mp h
      cases x with
      | returned _ => cases result; exact .returned hs (runBlock_exec exec)
      | normal _ => cases result; exact .implicit hs (runBlock_exec exec)
      | _ => contradiction

theorem terminates_iff {src v} :
    Terminates src v ↔ ∃ n, evalProgram n src = some v :=
  ⟨Terminates.realized, fun ⟨_, h⟩ => evalProgram_terminates h⟩

end LCC.Cparser.ElabProof.Loops
