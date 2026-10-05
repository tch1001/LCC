# Parser diagnostics parity

This slice improves diagnostics at both parser boundaries without changing the
successful verified-parser path.

## Implemented

- `Preparser.classify` keeps its existing `Except String` API and exact legacy
  rendering.  The new `classifyDetailed` counterpart retains the actual
  previous token, current pre-token, location, and recursive-descent failure
  explanation.
- `Parse.tokens_stream` uses that structured failure to emit the shared
  `ErrorReports` format: source file and line, actual previous/current token
  context, the exact source line, and the specific pre-parser explanation.
- Verified `Fail_pr_full` no longer becomes `internal error while parsing`.
  Its report contains the actual lookahead token and the original Menhir state
  number.  `parser_state_number` reverses the generated Lean representation
  (`Fin 664` in reverse `Numbered.inj` order, with unreachable state 410
  omitted) back to states 0 and 1–665.
- `parse_tokens` remains API-compatible.  The new
  `parse_tokens_with_source` lets string/file entry points include the source
  line and an exact EOF byte column.
- Focused malformed-input guards cover a normal pre-parser syntax failure, an
  initial-state verified-parser rejection, an EOF rejection, and all four
  boundaries of the compact-state-number inverse.

## Deliberate limits

CompCert's `ErrorReports.report` consumes an incremental Menhir checkpoint,
including byte spans for the last two tokens and source spans for stack
elements.  The Lean verified `ParseResult.Fail_pr_full` contains only the
automaton state and lookahead token.  `Cabs.loc` contains only filename and
line.  Reports therefore do not invent a non-EOF column, token byte span,
previous token, or `$n` stack fragment.  EOF line and byte column are exact
because they can be computed from the retained source text.

The generated `PreParserMessages` table belongs to CompCert's separate Menhir
pre-parser automaton.  Its state numbers are not the verified parser's state
numbers (for example, the two state 402s describe different grammar points),
so verified failures deliberately do not index that table.  The recursive-
descent Lean pre-parser likewise has no Menhir checkpoint/state number.  The
existing checkpoint-based `ErrorReports.report` still uses the generated table
exactly when a genuine pre-parser checkpoint is available; wiring those
messages into normal malformed-input handling would require porting or
instrumenting the incremental pre-parser automaton and preserving lexer byte
spans.

## Verification

Run:

```text
lake env lean -DwarningAsError=true LCC/Cparser/ErrorReports.lean
lake env lean -DwarningAsError=true LCC/Cparser/Preparser.lean
lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean
lake build LCC.Cparser.ErrorReports LCC.Cparser.Preparser LCC.Cparser.Parse
git diff --check -- LCC/Cparser/Parse.lean LCC/Cparser/ErrorReports.lean LCC/Cparser/Preparser.lean docs/progress/Parser-diagnostics.md
```

