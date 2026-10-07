# Wave 134 — Lexer diagnostics and failure spans

## Scope

Owned files:

- `LCC/Cparser/Lexer.lean`
- `tests/lexer-smoke.sh`
- this progress note

The work stayed out of `Preparser` and `Parse`, did not regenerate parser
tables, and did not change the successful default tokenization path to located
tokens.

## Implemented

- Extended `LexError` with optional exact `SourcePosition` and `TokenSpan`
  fields.  Legacy `run` errors leave both absent, preserving its lightweight
  behavior and line-only structured result.
- Added private suffix-based failure hints to the lexer monad.  They are
  recorded only on malformed escape, literal, and multiline-comment paths;
  no byte-offset state is updated while successful input is scanned.
- Made `runLocated` turn those hints into physical UTF-8 byte offsets and
  columns while retaining logical filename/line values established by GCC
  line markers.
- Made `tokenize`/`tokenizeBytes` use the lightweight runners for successful
  inputs and replay only failed input through their located counterparts,
  yielding `file:line:column` diagnostics where an exact point exists.
- Matched ocamllex consumption for incomplete universal character names:
  `\u12` diagnoses and spans only `\u`; the following digits are not included
  in that malformed escape's span.  Invalid complete universal names and
  overflowing hexadecimal escapes span their full consumed escape.
- Unterminated character/string literals span from their prefix/opening quote
  to the newline or EOF.  Unterminated multiline comments span from `/*` to
  EOF, even across line-marker-remapped logical lines.
- Added compiled guards for multibyte columns, exact escape/literal/comment
  spans, line-marker remapping, and the exact public diagnostic strings used
  by the CLI.
- Added `tests/lexer-smoke.sh` with end-to-end `.i` inputs covering a bad
  escape after a multibyte literal, an unterminated multibyte string, and a
  multiline comment crossing a mapped line.

## Upstream comparison

Focused probes against `/home/degen2/lcc/ccomp` confirmed the source messages
and logical error lines retained here:

- `incorrect escape sequence '\q'` on the mapped source line;
- `missing terminating '"' character` on the literal's logical line;
- `unterminated comment` on the logical line containing EOF, including after
  a `# n "file"` marker.

CompCert's top-level diagnostic prints only filename and line for these lexer
errors.  The new column and half-open span are additive and use the same
byte-oriented position convention as `Lexing.position`.

## Validation

Passed:

```text
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Lexer.lean
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build LCC.Cparser.Lexer
```

The explicit module build completed all 16 jobs and built
`LCC.Cparser.Lexer` successfully.  The full `lcc` rebuild was attempted but
was blocked by concurrent unrelated failures in `LCC/Lib/FSetAVLplus.lean`
and an in-progress `LCC/Cparser/Parse.lean` guard.  Consequently,
`tests/lexer-smoke.sh` is present and its exact expected strings are covered
by lexer `#guard`s, but the shell test still needs execution after the parent
wave restores the shared executable build.

## Remaining gaps

- Precise spans are currently attached only to malformed escapes, missing
  literal terminators, and unterminated multiline comments.  Other lexer
  failures retain their existing line-only `LexError` representation.
- Raw malformed UTF-8 errors retain their exact byte offset in the message but
  do not yet populate `LexError.position` or `LexError.span`.
- CompCert continues after its non-fatal `Diagnostics.error` cases and may
  report later parse/elaboration diagnostics; this port still intentionally
  stops at the first lexer error.
