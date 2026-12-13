import LCC.Cfrontend.C2CClosed

namespace LCC.Cfrontend.C2CProof.Direct.Tests
open Driver.FrontendHook Cparser

private def direct (body : String) (expected : Option Int32) (inGrammar := true) : Bool :=
  match run {} "closed.c" ("int main(void) { " ++ body ++ " }") with
  | .ok (t, _) =>
    closedProgram t.cAst == inGrammar &&
      CSemantics.evalProgram t.cAst == expected &&
      validate t.cAst t.csyntax == expected &&
      t.cAst.length == 2
  | _ => false

-- The actual transformed program carries the Unblock debug prototype.
#guard direct "" (some 0)
#guard direct "return 10 + -3 * 2;" (some 4)
#guard direct "1 + 2; if (0) return 2; return ~0;" (some I32.mone)
#guard direct "if (3 < 4) return 1 ? 42 : (1 / 0); return 0;" (some 42)
#guard direct "return (0 && (1/0)) + (1 || (1/0));" (some 1)
#guard direct "return (int)(4 + 1) << 1;" (some 10)
#guard direct "return 1/0;" none
-- Supported by validation but outside the direct grammar.
#guard direct "int x=1; x++; return x;" (some 2) false
#guard direct "while (1) {}" none false

#print axioms closedInt_sound
#print axioms closedStmt_sound
#print axioms convertClosed
#print axioms convertClosed_correct
#print axioms validate_closed

end LCC.Cfrontend.C2CProof.Direct.Tests
