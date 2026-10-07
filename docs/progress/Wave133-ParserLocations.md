# Wave 133 — parser locations

## Scope

Updated `LCC/Cparser/Parse.lean`, `Preparser.lean`, and
`ErrorReports.lean` to consume Wave 132's opt-in located lexer stream on
diagnostic paths.  `Lexer.lean`, generated parser modules and validators,
root imports, driver integration, and shared progress files were unchanged.

## Implemented

- Pre-parser failures now report the invalid token's exact UTF-8 byte column
  and render the actual previous/invalid source fragments.  EOF and logical
  filename/line remapping from preprocessor line markers are retained.
- `ErrorReports.reportLocatedContext` provides exact span-backed diagnostics
  for callers that do not have the incremental pre-parser stack checkpoint.
  Source-line rendering uses the position's physical byte offset, so logical
  `#line` remapping does not suppress or select the wrong source line.
- Verified-parser failures on source entry points replay parser steps only
  after a failure to recover the rejected token index.  A located error-path
  re-scan then maps that index to the exact source span and previous token.
- Located token projection carries spans through typedef classification and
  adjacent string-literal concatenation; merged literals span from the first
  literal's start through the final literal's stop.

## Semantics and performance

- Successful `tokens_stream`, `parse_string_with_fuel`, and `parse_string`
  calls still use the legacy lexer/classifier/parser path exactly once.
- `Lexer.runLocated`, parser-step replay, and span reconstruction run only
  after a syntax failure.  Successful compilation therefore keeps the Wave
  132 default scanner cost and output unchanged.
- Public token-list parsing remains honest: `parse_tokens` and
  `parse_tokens_with_source` cannot recover byte spans not supplied by their
  callers and retain their previous line/token diagnostics.

## API change

- `Preparser.ParseError` has one additive, defaulted field:
  `tokenIndex : Nat`.  It is the zero-based invalid pre-token position, or the
  stream length for implicit EOF.  `classify` and `classifyDetailed`
  signatures, rendered errors, successful token streams, and parser proof
  contracts are unchanged.
- `ErrorReports.LocatedContext` and `reportLocatedContext` are additive APIs.

## Guards

Focused guards cover the pre-parser cursor, exact `after ... before ...`
rendering, UTF-8 byte columns, line-marker filename/line remapping, physical
source-line recovery, EOF columns, exact verified-parser token indices, and
span preservation across adjacent string-literal merging.

## Verification

```text
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.ErrorReports
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.Preparser
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.Parse
flock /tmp/lcc-wave133-build.lock bash -lc '~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/ErrorReports.lean && ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Preparser.lean && ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean'
```

All passed.  The Parse focused build replayed pre-existing linter warnings in
generated validator and unrelated imported C-parser modules; the strict direct
checks confirm that the three changed modules introduce no warnings.

## Remaining limits

- Verified `ParseResult.Fail_pr_full` still does not expose semantic stack
  elements, so `$n` stack-fragment substitution remains unavailable there.
- Lexical failures still use `LexError`, whose location remains filename/line
  only except for byte offsets embedded in strict UTF-8 decoding messages.
