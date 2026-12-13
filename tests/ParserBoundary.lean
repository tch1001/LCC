/- Regression cases and independent kernel receipts for the finite parser boundary. -/
import LCC.Cparser.ParseTokensProof
import LCC.Cparser.PreparserProof
import LCC.Cparser.ParseProof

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

#print axioms Preparser.classifyDetailed_sound
#print axioms Preparser.Classified.identifier
#print axioms Preparser.classifyDetailed_eof
#print axioms Preparser.general_name
#print axioms Preparser.identifierAs_name
#print axioms Preparser.name_tests
#print axioms Preparser.declareTypename_spec
#print axioms Preparser.declareVarname_spec
#print axioms Preparser.restore_scope

#guard Preparser.classify [] = .ok [.EOF ()]
#guard Preparser.classify [.tok (.EOF ())] = .ok [.EOF ()]
#guard !(Preparser.classify [.tok (.EOF ()), .tok (.EOF ())]).isOk
#guard Preparser.classify [.tok (.INT here), .name "x" here, .tok (.SEMICOLON here)] =
    .ok (declarationWord ++ [.EOF ()])
#guard tokens_stream "f.i" "typedef int t; t t;" = .ok [
  .TYPEDEF here, .INT here, .VAR_NAME ("t", here), .SEMICOLON here,
  .TYPEDEF_NAME ("t", here), .VAR_NAME ("t", here), .SEMICOLON here, .EOF ()]
#guard match tokens_stream "f.i" "typedef int t; struct t { int t; };" with
  | .ok ts => decide (ts[5]? = some (.OTHER_NAME ("t", here)))
  | .error _ => false
#guard (parse_string "f.i"
  "typedef int T; int f(T p) { { int T = 1; p = T; } T x = p; return x; }").isOk

#print axioms Parse.check_preprocessed_iff
#print axioms Parse.tokens_stream_iff
#print axioms Parse.parse_string_with_fuel_iff
#print axioms Parse.parse_string_iff
#print axioms Parse.parse_preprocessed_text_sound
#print axioms Parse.ParsedWith.exact

#guard (parse_preprocessed_text "f.i" "").isOk
#guard (parse_preprocessed_text "f.i" "typedef char T; T *x = \"a\" \"b\";").isOk
#guard !(parse_preprocessed_text "f.i" "int x; /* \\\n */").isOk
#guard !(parse_preprocessed_text "f.i" "int x; /* ???/\n */").isOk
#guard !(parse_string_with_fuel 0 "f.i" "int x;").isOk
#guard (parse_string_with_fuel 25 "f.i" "int x;").isOk

end LCC.Cparser
