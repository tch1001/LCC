import LCC.Cparser.ElabArithmeticProof

namespace LCC.Cparser.ElabProof.ArithmeticTests

#print axioms Elab.elab_type_int
#print axioms Elab.StableExpr.unary
#print axioms Elab.StableExpr.binary
#print axioms Elab.StableExpr.cond
#print axioms Elab.StableExpr.cast
#print axioms IntExpr.arithmetic_some
#print axioms IntExpr.unique
#print axioms IntExpr.elaborates
#print axioms arithmetic_stable
#print axioms arithmetic_run

private def lit (s : String) : expression := .CONSTANT (.CONST_INT s)
private def sample : expression :=
  .QUESTION (.BINARY .LE (lit "1") (lit "2"))
    (.CAST ([.SpecType .Tint], .JUSTBASE)
      (.SINGLE_INIT (.BINARY .ADD (lit "0x2A") (.UNARY .MINUS (lit "010")))))
    (.BINARY .DIV (lit "1") (lit "0"))

#guard arithmetic [] sample == some 6
#guard evalExpr (fun _ => none) sample == some 34
#guard arithmetic [] (.BINARY .ADD_ASSIGN (lit "1") (lit "2")) == none
#guard arithmetic [] (.UNARY .POSINCR (.VARIABLE "x")) == none
#guard arithmetic [] (.VARIABLE "missing") == none
#guard arithmetic [] (.BINARY .MUL (lit "2") (lit "0xFFFFFFFF")) == none
#guard arithmetic [⟨"x", 3⟩] (.BINARY .MUL (.VARIABLE "x") (lit "2")) == some 3
#guard arithmetic [] (.CAST ([.SpecType .Tunsigned], .JUSTBASE) (.SINGLE_INIT sample)) == none

/-- The invalid division in the unselected branch does not prevent
    elaboration or execution of the selected arithmetic. -/
example (ctx : Elab.elab_context) (l : loc) (env : Env.t)
    (st : Elab.ElabState) (ds : Diagnostics.DiagState) :
    ∃ t, Diagnostics.Diag.run (StateT.run (Elab.elab_expr ctx l env sample) st) ds =
      .ok (((t, env), st), ds) ∧ CSemantics.evalExp (fun _ => none) t = some 34 := by
  obtain ⟨t, ok, _, preserve⟩ := arithmetic_run (LocalScope.empty env)
    (s := sample) (n := 6) (by decide) (arithmetic_bound (by decide)) ctx l st ds
  refine ⟨t, ok, ?_⟩
  rw [← preserve (fun _ => none) _ (by intro x i h; contradiction)]
  decide

end LCC.Cparser.ElabProof.ArithmeticTests
