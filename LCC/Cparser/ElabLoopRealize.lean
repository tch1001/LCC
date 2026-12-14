/-
  Construct finite evaluator witnesses from natural semantics. For
  siblings and successive loop iterations, take the maximum of their
  witness budgets and use monotonicity to run both at this depth.
-/
import LCC.Cparser.ElabLoopExec
import LCC.Cparser.ElabLoopGroups
import LCC.Cparser.ElabLoopMonotone

namespace LCC.Cparser.ElabProof.Loops

theorem ExecList.realized {ρ ss x} (h : ExecList ρ ss x) :
    ∃ n, runBlock n ρ ss = some x := by
  induction h using ExecList.rec
    (motive_1 := fun ρ s x _ => ∃ n, run n ρ s = some x) with
  | nop => exact ⟨1, by simp [run, ElabProof.evalStmt, liftOutcome]⟩
  | computation e | returnValue e =>
      exact ⟨1, by simp [run, ElabProof.evalStmt, e, liftOutcome]⟩
  | declaration d => exact ⟨1, by rw [run_declaration, d]; rfl⟩
  | switch e => exact ⟨1, by simp [run, ElabProof.evalStmt, e]⟩
  | breakLoop | continueLoop => exact ⟨1, rfl⟩
  | block _ restore body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by rw [run_block, result, restore]⟩
  | yes test _ branch | no test _ branch =>
      obtain ⟨n, result⟩ := branch
      exact ⟨n+1, by simp [run, test, result]⟩
  | whileFalse test => exact ⟨1, by simp [run, test]⟩
  | whileExit test _ stop body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by cases stop <;> simp [run, test, result, repeatFrom]⟩
  | whileAgain test _ back _ body next =>
      obtain ⟨n, first⟩ := body
      obtain ⟨m, later⟩ := next
      have a := run_mono first (Nat.le_max_left n m)
      have b := run_mono later (Nat.le_max_right n m)
      exact ⟨max n m + 1, by cases back <;> simp [run, test, a, repeatFrom, b]⟩
  | doExit _ stop body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by cases stop <;> simp [run, result, repeatFrom]⟩
  | doFalse _ back test body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by cases back <;> simp [run, result, repeatFrom, test]⟩
  | doAgain _ back test _ body next =>
      obtain ⟨n, first⟩ := body
      obtain ⟨m, later⟩ := next
      have a := run_mono first (Nat.le_max_left n m)
      have b := run_mono later (Nat.le_max_right n m)
      exact ⟨max n m + 1, by cases back <;> simp [run, a, repeatFrom, test, b]⟩
  | forFalse init test =>
      exact ⟨1, by rw [run_for]; simp [init, test]⟩
  | forExit init test _ stop body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by rw [run_for]; cases stop <;> simp [init, test, result, repeatFrom]⟩
  | forAgain init test _ back step _ body next =>
      obtain ⟨n, first⟩ := body
      obtain ⟨m, later⟩ := next
      have a := run_mono first (Nat.le_max_left n m)
      have b := run_mono later (Nat.le_max_right n m)
      refine ⟨max n m + 1, ?_⟩
      rw [run_for]
      cases back <;> simp [init, test, a, repeatFrom, step, b]
  | forDecl init _ restore body =>
      obtain ⟨n, result⟩ := body
      exact ⟨n+1, by rw [run_forDecl]; simp [init, result, restore]⟩
  | nil => exact ⟨0, rfl⟩
  | cons _ _ h t =>
      obtain ⟨n, first⟩ := h
      obtain ⟨m, later⟩ := t
      have a := run_mono first (Nat.le_max_left n m)
      have b := runBlock_mono later (Nat.le_max_right n m)
      exact ⟨max n m, by rw [runBlock_cons, a]; exact b⟩
  | jump _ jumped head =>
      obtain ⟨n, result⟩ := head
      exact ⟨n, by rw [runBlock_cons, result]; cases jumped <;> rfl⟩

theorem Exec.realized {ρ s x} (h : Exec ρ s x) : ∃ n, run n ρ s = some x := by
  have single : ExecList ρ [s] x := by
    cases x with
    | normal _ => exact .cons h .nil
    | broken _ => exact .jump h .broken
    | continued _ => exact .jump h .continued
    | returned _ => exact .jump h .returned
  obtain ⟨n, result⟩ := single.realized
  refine ⟨n, ?_⟩
  rw [runBlock_cons] at result
  cases he : run n ρ s with
  | none => rw [he] at result; contradiction
  | some o => rw [he] at result; cases o <;> exact result

theorem Terminates.realized {src v} (h : Terminates src v) :
    ∃ n, evalProgram n src = some v := by
  cases h with
  | returned body exec | implicit body exec =>
      obtain ⟨n, result⟩ := exec.realized
      exact ⟨n+2, by rw [evalProgram_body body, result]; rfl⟩

theorem Terminates.unique {src v w} (h : Terminates src v) (k : Terminates src w) : v = w := by
  obtain ⟨_, a⟩ := h.realized
  obtain ⟨_, b⟩ := k.realized
  exact evalProgram_unique a b

end LCC.Cparser.ElabProof.Loops
