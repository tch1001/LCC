/-
  Translation validation with declarations inside repeated loop bodies.
  Equality at every depth includes fuel exhaustion. Only a successful
  observation supplies a value to subsequent passes.
-/
import LCC.Cparser.ElabScopedStmtProof
import LCC.Cparser.ElabLoopAdequacy

namespace LCC.Cparser.ElabProof.Loops.Scoped

private def finishTarget : Option CSemantics.Loops.Flow → Option Int32
  | some (.returned v) => some v
  | some (.normal _) => some I32.zero
  | _ => none

private def targetObservation (ts : List C.stmt) : Nat → Option Int32
  | n+2 => finishTarget
      ((CSemantics.TypedLoops.blockWith (CSemantics.ScopedLoops.run n) [] ts).map
        (CSemantics.ScopedLoops.leave []))
  | _ => none

private theorem runTarget {p ts} (h : targetBody p = some ts) (n : Nat) :
    CSemantics.ScopedLoops.runProgram n p = targetObservation ts n := by
  unfold targetBody at h
  split at h
  · cases h
    rcases n with _ | _ | n
    · rfl
    · rfl
    simp [CSemantics.ScopedLoops.runProgram, LoopProof.observe, LoopProof.entry,
      LoopProof.frame, CSemantics.findMain, guard,
      CSemantics.ScopedLoops.run, CSemantics.evalStmt,
      CSemantics.evalExp, targetObservation]
    cases CSemantics.TypedLoops.blockWith (CSemantics.ScopedLoops.run n) [] ts with
    | none => rfl
    | some out => cases out <;> rfl
  · contradiction

private theorem finish_eq {j Γ s t} (h : Aligned j Γ (close [] s) t) :
    (do match ← s with
        | .returned v => some v
        | .normal _ => some I32.zero
        | .broken _ | .continued _ => none) = finishTarget t := by
  rcases s with _ | (_ | _ | _ | _) <;> cases h <;> rfl

theorem TypedProgram.eval_eq {src p} (h : TypedProgram src p) (n : Nat) :
    evalProgram n src = CSemantics.ScopedLoops.runProgram n p := by
  cases h with
  | main hs ht hb =>
      rw [runTarget ht]
      rcases n with _ | _ | n
      · rfl
      · rfl
      rw [evalProgram, hs]
      exact finish_eq (hb.preserve n MatchStore.empty)

theorem validate_sound {src p} (ok : validate src p = true) :
    TypedProgram src p ∧ ∀ n, evalProgram n src = CSemantics.ScopedLoops.runProgram n p := by
  have h := validate_typed ok
  exact ⟨h, h.eval_eq⟩

theorem validate_run {src p n v} (ok : validate src p = true)
    (run : evalProgram n src = some v) : CSemantics.ScopedLoops.runProgram n p = some v :=
  ((validate_sound ok).2 n).symm.trans run

/-- Two independently parsed trees checked against one translation have
    identical observations even if syntax metadata differs. -/
theorem validate_transport {src₁ src₂ p} (a : validate src₁ p = true)
    (b : validate src₂ p = true) (n : Nat) : evalProgram n src₁ = evalProgram n src₂ :=
  ((validate_sound a).2 n).trans ((validate_sound b).2 n).symm

theorem validate_unique {src₁ src₂ p n m v w} (a : validate src₁ p = true)
    (b : validate src₂ p = true) (x : evalProgram n src₁ = some v)
    (y : evalProgram m src₂ = some w) : v = w :=
  evalProgram_unique x ((validate_transport a b m).trans y)

theorem validate_terminates_iff {src p v} (ok : validate src p = true) :
    Terminates src v ↔ ∃ n, CSemantics.ScopedLoops.runProgram n p = some v := by
  rw [terminates_iff]
  exact exists_congr fun n => by rw [(validate_sound ok).2 n]

/-- Execute the real elaborator and retain its diagnostic checkpoint.
    Acceptance also requires a successful typed evaluation. -/
def checkedElab (n : Nat) (src : List definition) (initial : Elab.ElabState)
    (ds : Diagnostics.DiagState) : Option (C.program × Int32) := do
  let .ok ((p, _), ds') := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds
    | none
  let .ok _ := Diagnostics.Diag.run Diagnostics.check_errors ds' | none
  guard (validate src p)
  let v ← CSemantics.ScopedLoops.runProgram n p
  return (p, v)

theorem checkedElab_sound {n src initial ds p v}
    (ok : checkedElab n src initial ds = some (p, v)) :
    (∃ final ds' ds'',
      Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds') ∧
      Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds'')) ∧
    TypedProgram src p ∧ evalProgram n src = some v ∧
    CSemantics.ScopedLoops.runProgram n p = some v := by
  unfold checkedElab at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp [guard, Option.bind_eq_some_iff] at ok
  rcases ok with ⟨valid, val, rfl⟩
  rcases validate_sound valid with ⟨typed, he⟩
  exact ⟨⟨_, _, _, by assumption, by assumption⟩, typed, (he n).trans val, val⟩

end LCC.Cparser.ElabProof.Loops.Scoped
