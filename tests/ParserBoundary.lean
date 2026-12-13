/- Regression cases and independent kernel receipts for the finite parser boundary. -/
import LCC.Cparser.ParseTokensProof

namespace LCC.Cparser
open Parser Parse

#print axioms Parser.translation_unit_file_terminated
#print axioms Parse.parse_tokens_iff
#print axioms Parse.parse_tokens_exact
#print axioms Parse.parse_tokens_with_source_iff
#print axioms Parse.parse_tokens_mono

private def here : loc := { filename := "f.i", lineno := 1 }
private def declarationWord : List token :=
  [.INT here, .VAR_NAME ("x", here), .SEMICOLON here]

#guard inputWord declarationWord = declarationWord ++ [.EOF ()]
#guard inputWord [.EOF (), .RETURN here] = [.EOF ()]
#guard match parse_tokens "f.i" [.EOF (), .RETURN here] 20 with
  | .ok [] => true
  | _ => false
#guard (parse_tokens "f.i" declarationWord 20).isOk
#guard (parse_tokens "f.i" (declarationWord ++ [.EOF ()]) 20).isOk
#guard !(parse_tokens "f.i" declarationWord 0).isOk
#guard !(parse_tokens "f.i" [.RETURN here, .EOF ()] 20).isOk

end LCC.Cparser
