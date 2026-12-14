/-
  Relate fuel-independent source execution to checked translations.
  The forward direction yields agreement at every sufficiently large
  budget. The reverse direction requires just one successful observation.
-/
import LCC.Cparser.ElabLoopAdequacy
import LCC.Cparser.ElabLoopComplete

namespace LCC.Cparser.ElabProof.Loops

theorem TypedStmt.exec_forward {j Γ s t Δ} (typed : TypedStmt j Γ s t Δ)
    {ρ σ x} (env : MatchStore Γ ρ σ) (ex : Exec ρ s x) :
    ∃ n, ∀ m, n ≤ m → Aligned j Δ (some x) (CSemantics.TypedLoops.run m σ t) := by
  obtain ⟨n, r⟩ := ex.realized
  refine ⟨n, fun m le => ?_⟩
  rw [← run_mono r le]
  exact typed.preserve m env

theorem TypedStmt.exec_backward {j Γ s t Δ} (typed : TypedStmt j Γ s t Δ)
    {ρ σ n y} (env : MatchStore Γ ρ σ) (ex : CSemantics.TypedLoops.run n σ t = some y) :
    ∃ x, Exec ρ s x ∧ Aligned j Δ (some x) (some y) := by
  have paired := typed.preserve n env
  rw [ex] at paired
  cases r : run n ρ s with
  | none => rw [r] at paired; cases paired
  | some x => exact ⟨x, run_exec r, r ▸ paired⟩

theorem validate_terminates_iff {src p v} (ok : validate src p = true) :
    Terminates src v ↔ ∃ n, CSemantics.TypedLoops.runProgram n p = some v := by
  rw [terminates_iff]
  exact exists_congr fun n => by rw [(validate_sound ok).2 n]

theorem validate_eventually_iff {src p v} (ok : validate src p = true) :
    Terminates src v ↔ ∃ n, ∀ m, n ≤ m → CSemantics.TypedLoops.runProgram m p = some v := by
  constructor
  · intro h
    obtain ⟨n, r⟩ := h.realized
    exact ⟨n, fun _ le => validate_run ok (evalProgram_mono r le)⟩
  · rintro ⟨n, r⟩
    exact (validate_terminates_iff ok).mpr ⟨n, r n (Nat.le_refl _)⟩

theorem validate_termination_transport {a b p v} (ha : validate a p = true)
    (hb : validate b p = true) : Terminates a v ↔ Terminates b v :=
  (validate_terminates_iff ha).trans (validate_terminates_iff hb).symm

/-- This characterization quantifies away the evaluator budget entirely
    on the right. It uses only the actual two compiler calls, the typing
    relation and a natural semantics derivation on the original Cabs tree. -/
theorem checkedElab_terminates_iff {src initial ds p v} :
    (∃ n, checkedElab n src initial ds = some (p, v)) ↔
      (∃ final ds' ds'',
        Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
        Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
      TypedProgram src p ∧ Terminates src v := by
  constructor
  · rintro ⟨_, ok⟩
    obtain ⟨run, typed, value⟩ := checkedElab_iff.mp ok
    exact ⟨run, typed, evalProgram_terminates value⟩
  · rintro ⟨run, typed, term⟩
    obtain ⟨n, r⟩ := term.realized
    exact ⟨n, checkedElab_iff.mpr ⟨run, typed, r⟩⟩

end LCC.Cparser.ElabProof.Loops
