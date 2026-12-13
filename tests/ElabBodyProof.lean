import LCC.Cparser.ElabBodyProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.BodyTests

#print axioms Elab.StableStmt.ret
#print axioms Elab.StableStmt.ite
#print axioms Elab.StableStmt.block
#print axioms Elab.StableBody.cons
#print axioms Elab.StableBody.funbody
#print axioms DirectStmt.compile
#print axioms DirectStmt.elaborates
#print axioms DirectBody.labels
#print axioms DirectBody.elaborates
#print axioms DirectBody.run

private def lit (s : String) : expression := .CONSTANT (.CONST_INT s)

private def branch (l : loc) : statement :=
  .If (lit "0") (.BLOCK [.RETURN (some (.BINARY .DIV (lit "1") (lit "0"))) l] l)
    (some (.If (lit "2") (.RETURN (some (lit "0x2A")) l) none l)) l

private theorem body (l : loc) : DirectBody [] [branch l] 6 :=
  .cons (.ite (.small (n := 1) (by decide) (by decide))
    (.block (.cons (.ret (.small (n := 3) (by decide) (by decide))) .nil))
    (.ifOnly (.small (n := 1) (by decide) (by decide))
      (.ret (.small (n := 1) (by decide) (by decide))))) .nil

example (l : loc) (env : Env.t) :
    ∃ t, Elab.elab_funbody intTy false false env (.BLOCK [branch l] l) = pure t ∧
      TypedStmt .empty (.BLOCK [branch l] l) t .empty :=
  (body l).elaborates (LocalScope.empty env) false false l (by omega)

/-- Feed the real parser's block directly to the function-body API. -/
private def observe (body : String) : Option Int32 := do
  let source := "int main(void) { " ++ body ++ " }"
  let .ok parsed := Parse.parse_string "body.c" source | none
  let ss ← sourceBody parsed
  let s := statement.BLOCK ss ⟨"body.c", 1⟩
  let .ok ((t, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_funbody intTy false false Env.empty s) {}) {} | none
  guard (checkStmt .empty s t).isSome
  let .returned v ← CSemantics.evalStmt [] t | none
  guard (evalProgram parsed == some v)
  return v

#guard observe "if (0) { return 1 / 0; } else if (2) return 0x2A;" == some 42
#guard observe "; { 3 * -2; } if (0) return 3; else { return (int)(5 + 6); }" == some 11
#guard observe "if (1) { return 2; return 1 / 0; } else return 8;" == some 2
#guard observe "if (0) return 1; return 9;" == some 9
#guard observe "return (0 ? 1 / 0 : 42);" == some 42
#guard observe "return 1 / 0;" == none
#guard observe "return 42u;" == none
#guard observe "while (0) { return 1; } return 2;" == none

end LCC.Cparser.ElabProof.BodyTests
