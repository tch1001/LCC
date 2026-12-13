import LCC.Cparser.ElabExprProof
import LCC.Cparser.Elab
import LCC.Cparser.Parse

namespace LCC.Cparser.ElabProof.Tests

#print axioms checkExpr_sound
#print axioms checkExpr_complete
#print axioms literal_range
#print axioms IntExpr.eval_eq

def checkReturn (code : String) : Bool := Id.run do
  let .ok [d@(.FUNDEF _ _ _ (.BLOCK [.RETURN (some e) _] _) _)] :=
    Parse.parse_string "expr.c" ("int main(void) { return " ++ code ++ "; }") | return false
  let .ok (([⟨.Gfundef f, _⟩], _), _) :=
    Diagnostics.Diag.run (StateT.run (Elab.elab_file [d]) {}) {} | return false
  let .Sseq (.mk (.Sblock [.mk (.Sreturn (some t)) _]) _) _ := f.fd_body.sdesc | return false
  return (checkExpr [] e t).isSome

#guard checkReturn "0"
#guard checkReturn "010 + 0xA + 0Xf"
#guard checkReturn "(int) (7 + 2 * -1)"
#guard checkReturn "!0 + (+3) + ~2"
#guard checkReturn "(4 << 2) % 7 | (44 >> 2) ^ 3"
#guard checkReturn "(3 == 4 || 0) ? 1 : (6, 2)"
#guard checkReturn "1 && (7 < 5) || 7 >= 2"
#guard checkReturn "2147483647"
#guard !(checkReturn "2147483648")
#guard !(checkReturn "3U")
#guard !(checkReturn "3.0")
#guard literal "08" == none
#guard literal "0x" == none
#guard literal "" == none

private def val3 : expression := .CONSTANT (.CONST_INT "3")
private def int3 : C.exp := .mk (.EConst (.CInt 3 .IInt "3")) intTy
#guard !(checkExpr [] val3 (.mk (.EConst (.CInt 4 .IInt "3")) intTy)).isSome
#guard !(checkExpr [] val3 (.mk (.EConst (.CInt 3 .IInt "3")) (.TInt .IUInt []))).isSome
#guard !(checkExpr [] (.BINARY .ADD val3 val3)
  (.mk (.EBinop .Osub int3 int3 intTy) intTy)).isSome
#guard !(checkExpr [] (.BINARY .ADD val3 val3)
  (.mk (.EBinop .Oadd int3 int3 (.TInt .IUInt [])) intTy)).isSome
#guard !(checkExpr [⟨"x", 2⟩, ⟨"x", 1⟩] (.VARIABLE "x") (.mk (.EVar ⟨"x", 1⟩) intTy)).isSome
#guard (checkExpr [⟨"x", 2⟩, ⟨"x", 1⟩] (.VARIABLE "x") (.mk (.EVar ⟨"x", 2⟩) intTy)).isSome

end LCC.Cparser.ElabProof.Tests
