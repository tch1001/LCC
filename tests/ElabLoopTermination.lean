import LCC.Cparser.ElabLoopTermination

namespace LCC.Cparser.ElabProof.Loops

#print axioms TypedStmt.exec_forward
#print axioms TypedStmt.exec_backward
#print axioms validate_terminates_iff
#print axioms validate_eventually_iff
#print axioms validate_termination_transport
#print axioms checkedElab_terminates_iff

/-- A single typed observation determines the result of any source
    derivation for either independently checked tree. -/
example {a b p n v w} (ha : validate a p = true) (hb : validate b p = true)
    (run : CSemantics.TypedLoops.runProgram n p = some v) (term : Terminates b w) :
    v = w := by
  have x := (validate_terminates_iff ha).mpr ⟨n, run⟩
  exact ((validate_termination_transport ha hb).mp x).unique term

/-- Completeness of actual checked runs is relative to the typing
    derivation, a successful diagnostic checkpoint and a terminating
    source. A sufficient budget exists even if no bound was supplied. -/
example {src initial ds p final ds' ds'' v}
    (run : Diagnostics.Diag.run (StateT.run (Elab.elab_file src) initial) ds = .ok ((p, final), ds'))
    (diag : Diagnostics.Diag.run Diagnostics.check_errors ds' = .ok ((), ds''))
    (typed : TypedProgram src p) (term : Terminates src v) :
    ∃ n, ∀ m, n ≤ m → checkedElab m src initial ds = some (p, v) := by
  obtain ⟨n, ok⟩ := checkedElab_terminates_iff.mpr
    ⟨⟨_, _, _, run, diag⟩, typed, term⟩
  exact ⟨n, fun _ le => checkedElab_mono ok le⟩

end LCC.Cparser.ElabProof.Loops
