/- Regression cases and independent kernel receipts for the finite parser boundary. -/
import LCC.Cparser.ParseTokensProof
import LCC.Cparser.PreparserProof
import LCC.Cparser.TypedefProof
import LCC.Cparser.ParseProof
import LCC.Cparser.ParseCompleteness
import LCC.Cparser.ParserSteps
import LCC.Cparser.ParseReplay
import LCC.Cparser.ParseSpans
import LCC.Cparser.ParseFailure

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

#print axioms Preparser.classifyDetailed_resolution
#print axioms Preparser.classifyDetailed_resolved
#print axioms Preparser.Resolution.context_origin
#print axioms Preparser.classifyDetailed_type_use
#print axioms Preparser.classifyDetailed_type_origin
#print axioms Preparser.classifyDetailed_type_declared

#guard (parse_string "f.i"
  "typedef int A, *B, (*F)(A); B x; F p; int f(A x) { return p(x); }").isOk
#guard (parse_string "f.i"
  "int typedef A; A f(A x) { typedef A B; { typedef int A; A y = 0; } B z = x; return z; }").isOk
#guard (parse_string "f.i"
  "typedef int T; int f(int T) { return T; } T g(T t) { return t; }").isOk
#guard (parse_string "f.i"
  "typedef struct { int x; } S; typedef S *P; S f(P p) { return *p; }").isOk
#guard !(parse_string "f.i" "int f(void) { typedef int T; } T x;").isOk
#guard !(parse_string "f.i" "int f(void) { int x; x y; }").isOk

#print axioms Parser.translation_unit_file_size
#print axioms Parse.parser_log_fuel_sufficient
#print axioms Parse.parse_tokens_complete
#print axioms Parse.grammar_semantics_unique
#print axioms Parse.parse_string_exact_iff
#print axioms Parse.parse_string_rejects
#print axioms Parse.parse_string_of_explicit_fuel

#print axioms Parser.Budget.progress_bound
#print axioms Parser.Budget.no_timeout
#print axioms Parse.parse_string_failure

#guard !(parse_tokens "f.i" [.RETURN here] (parser_log_fuel [.RETURN here])).isOk
#guard !(parse_tokens "f.i" [.INT here, .EOF (), .INT here]
  (parser_log_fuel [.INT here, .EOF (), .INT here])).isOk

#print axioms Parse.parserFailureIndex_spec
#print axioms Parse.parserFailureIndex_bounds
#print axioms Parse.parserFailureIndex_token
#print axioms Parse.parse_string_failure_index

#guard parserFailureIndex [.INT here, .VAR_NAME ("x", here), .RETURN here, .EOF ()] 20 = some 2
#guard parserFailureIndex [.INT here, .EOF (), .VAR_NAME ("x", here)] 20 = some 1
#guard parserFailureIndex [.INT here, .VAR_NAME ("x", here)] 20 = some 2
#guard parserFailureIndex declarationWord 20 = none
#guard parserFailureIndex declarationWord 0 = none

#print axioms Parse.parse_string_report
#print axioms Parse.Span.Alignment.attach
#print axioms Parse.Span.alignment
#print axioms Parse.Span.Scanned.of_projection
#print axioms Parse.Span.tokens_stream_spans
#print axioms Parse.Span.widths_of_bounds
#print axioms Parse.Span.Alignment.bound
#print axioms Parse.Span.diagnosticAt
#print axioms Parse.Span.failure_report

private def offsets (source : String) : Option (List (Nat × Nat)) := do
  let ts ← (tokens_stream "f.i" source).toOption
  let spans ← locatedParserSpans "f.i" source ts
  pure (spans.map fun s => (s.start.byteOffset, s.stop.byteOffset))

#guard offsets "" = some [(0, 0)]
#guard offsets "typedef int T; T x;" =
  some [(0,7), (8,11), (12,13), (13,14), (15,16), (17,18), (18,19), (19,19)]
#guard offsets "char *x = \"a\" \"b\";" =
  some [(0,4), (5,6), (6,7), (8,9), (10,17), (17,18), (18,18)]
#guard offsets "char *x = \"é\" \"b\";" =
  some [(0,4), (5,6), (6,7), (8,9), (10,18), (18,19), (19,19)]
#guard (locatedParserSpans "f.i" "int x;" declarationWord).isSome
#guard (locatedParserSpans "f.i" "int y;" declarationWord).isNone
#guard (locatedParserSpans "f.i" "int x;" [.INT here, .EOF ()]).isNone

#print axioms Preparser.classifyDetailed_failure
#print axioms Preparser.AtCursor.bounds
#print axioms Preparser.AtCursor.current
#print axioms Preparser.AtCursor.previous
#print axioms Preparser.AtCursor.implicit_end
#print axioms Preparser.AtCursor.location
#print axioms Parse.parse_string_preparser_report
#print axioms Parse.parse_string_lr_failure
#print axioms Parse.Span.preparser_report
#print axioms Parse.Span.preparser_at_end
#print axioms Parse.parse_string_error_iff
#print axioms Parse.check_preprocessed_error_iff
#print axioms Parse.parse_preprocessed_text_error_iff

private def cursor (source : String) :
    Option (Nat × Option PreToken × Option PreToken × loc) := do
  let raw ← (Lexer.tokenize "f.i" source).toOption
  match Preparser.classifyDetailed raw with
  | .ok _ => none
  | .error e =>
    some (e.tokenIndex, e.previous.map Preparser.eraseClass, e.invalid.map Preparser.original, e.loc)

private def second : loc := { filename := "f.i", lineno := 2 }
#guard cursor "return 0;" = some (0, none, some (.tok (.RETURN here)), here)
#guard cursor "int f(void) {" =
  some (6, some (.tok (.LBRACE here)), some (.tok (.EOF ())), default)
#guard cursor "typedef int T; int x = T;" =
  some (7, some (.tok (.EQ here)), some (.name "T" here), here)
#guard cursor "int x;\nint y = ;" =
  some (6, some (.tok (.EQ second)), some (.tok (.SEMICOLON second)), second)
#guard match Preparser.classifyDetailed [.tok (.INT here)] with
  | .error e => e.tokenIndex == 1 && e.invalid.isNone && e.previous == some (.INT here)
  | .ok _ => false

#guard match parse_preprocessed_text "f.i" "??/\n\\\n" with
  | .error msg => msg == "f.i: illegal backslash-newline sequence in preprocessed source"
  | .ok _ => false
#guard match parse_preprocessed_text "f.i" "??/\n" with
  | .error msg => msg == "f.i: illegal ??/-newline sequence in preprocessed source"
  | .ok _ => false

end LCC.Cparser
