# Wave 134 — parser errors

## Scope

Owned `LCC/Cparser/Preparser.lean`, `Parse.lean`, and `ErrorReports.lean`, plus
the unique `tests/parser-errors-smoke.sh` regression. This change only needs
`Parse.lean`; the other owned modules remain unchanged.

## Changes

- Source-aware token parsing now reuses the located lexer only after a verified
  parser failure, matching the existing string/file failure-path policy.
- Span recovery no longer depends on successfully running the recursive-descent
  pre-parser again. It aligns the supplied parser tokens directly with located
  lexer tokens, validates identifier spelling and location while accepting the
  supplied typedef classification, and validates all non-identifier tokens.
- Adjacent string literal runs are merged during alignment and retain one span
  from the first literal's start through the final literal's stop.
- A missing explicit EOF in the supplied token list is matched against the
  parser buffer's implicit EOF. This recovers the exact logical filename,
  logical line, physical byte column, previous token, and empty EOF lexeme even
  after a preprocessor line marker.
- The CLI smoke test compares the exact first parser-error line from LCC and
  upstream CompCert for plain EOF, line-marker EOF, and adjacent literals.

## Validation

- PASS: `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build LCC.Cparser.Parse`
- PASS: `flock /tmp/lcc-wave134-build.lock bash -lc '~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean'`
- PASS: `tests/parser-errors-smoke.sh` against the existing LCC executable and
  `/home/degen2/lcc/ccomp`; all three exact syntax-error headlines matched.
- PASS: `bash -n tests/parser-errors-smoke.sh`
- PASS: `git diff --check -- LCC/Cparser/Parse.lean`
- PASS: `git diff --no-index --check /dev/null <new-file>` for each new file.
- BLOCKED (unrelated shared edit): `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build lcc`
  reached and compiled `LCC.Cparser.Parse:c.o`, then failed in
  `LCC/Lib/FSetAVLplus.lean:703` because a `BEq A` instance could not be
  synthesized. `FSetAVLplus.lean` is outside this worker's ownership.

## Remaining gaps

- Verified `ParseResult.Fail_pr_full` still omits semantic stack elements, so
  generated `$n` stack-fragment explanations cannot be reconstructed there.
- If a caller supplies tokens that do not correspond to the supplied source,
  diagnostics deliberately retain the line-only fallback instead of attaching
  unverified source spans.
