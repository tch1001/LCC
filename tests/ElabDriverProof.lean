import LCC.Cparser.ElabDriverProof

namespace LCC.Cparser.ElabProof.DriverTests

#print axioms Checks.Silent.block
#print axioms Checks.Silent.singleton
#print axioms Main.file_run
#print axioms DirectProgram.elab_file
#print axioms DirectProgram.checked_iff
#print axioms Main.file_cleanup
#print axioms Main.cleanup_exact
#print axioms Main.file_sound
#print axioms Main.builtinFresh
#print axioms Main.builtinMain
#print axioms DirectProgram.elab_file_sound

/-- The return value is a consequence of the source observation and
    actual file success alone. Even the output tree is arbitrary. -/
example (nm param block l : loc) (st : Elab.ElabState)
    (init : st.initial = Driver.FrontendHook.initialEnvironment.1)
    {ds ds' p final}
    (ok : Diagnostics.Diag.run
      (StateT.run (Elab.elab_file [Main.source nm param block l []]) st) ds =
        .ok ((p, final), ds')) :
    validate [Main.source nm param block l []] p = true ∧
    CSemantics.evalProgram p = some I32.zero := by
  have src : DirectProgram [Main.source nm param block l []] := .main .nil (by omega)
  obtain ⟨_, valid, value⟩ := src.elab_file_sound init ok
  refine ⟨valid, ?_⟩
  rw [← value]
  simp [evalProgram, Main.source, Main.proto, sourceBody, evalBlock, finish]

private def explicitReturn (l : loc) : List definition :=
  [Main.source l l l l [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l]]

example (l : loc) (st : Elab.ElabState)
    (init : st.initial = Driver.FrontendHook.initialEnvironment.1)
    {ds ds' p final}
    (ok : Diagnostics.Diag.run
      (StateT.run (Elab.elab_file (explicitReturn l)) st) ds = .ok ((p, final), ds')) :
    CSemantics.evalProgram p = some 42 := by
  have body : DirectBody [] [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l] 1 :=
    .cons (.ret (.small (n := 1) (by decide) (by decide))) .nil
  have src : DirectProgram (explicitReturn l) := .main body (by omega)
  rw [← (src.elab_file_sound init ok).2.2]
  have lit : literal "42" = some 42 := by decide
  simp [evalProgram, explicitReturn, Main.source, Main.proto, sourceBody,
    evalBlock, evalStmt, evalExpr, finish, seq, lit]
  <;> decide

/-- No output premise. The actual driver builtin table and a fresh
    diagnostic buffer suffice, also when debug collection is enabled. -/
example (l : loc) (debug : Bool) :
    let (initial, gensym) := Driver.FrontendHook.initialEnvironment
    ∃ p, checkedElab (explicitReturn l) { initial, gensym, debugEnabled := debug } {} =
      some (p, 42) := by
  have body : DirectBody [] [.RETURN (some (.CONSTANT (.CONST_INT "42"))) l] 1 :=
    .cons (.ret (.small (n := 1) (by decide) (by decide))) .nil
  have src : DirectProgram (explicitReturn l) := .main body (by omega)
  change ∃ p, checkedElab (explicitReturn l)
    { initial := Driver.FrontendHook.initialEnvironment.1,
      gensym := Driver.FrontendHook.initialEnvironment.2, debugEnabled := debug } {} = some (p, 42)
  apply (src.checked_iff _ _ _).mpr
  · have lit : literal "42" = some 42 := by decide
    simp [evalProgram, explicitReturn, Main.source, Main.proto, sourceBody,
      evalBlock, evalStmt, evalExpr, finish, seq, lit]
    <;> decide
  · rfl
  · rfl

end LCC.Cparser.ElabProof.DriverTests
