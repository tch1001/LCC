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

## Large-input follow-up: remove repeated suffix scans

The full upstream regression exposed a separate performance blocker: the
898,412-byte `regression/floats.c` exceeded the unchanged 180-second compile
limit. The parent's `/tmp/lcc-wave134/floats-profile/gdb.log` sampled
`List.lengthTR` inside `Lexer.tokenizeLoop`. This section supersedes the
earlier native-build-blocked validation status, not the documented UTF-8 and
diagnostic-policy limitations.

### Exact changes

- Compute a valid input-length bound once and carry it through private token
  and literal scanners. Production loops no longer evaluate suffix
  `cs.length + 1` per token or `rest.length + 1` per literal. The bound is
  separate from caller-supplied loop fuel: even deliberately insufficient
  public fuel retains its original exhaustion point and diagnostic. No
  arbitrary limit or larger timeout was introduced.
- Replace preprocessing-number suffix-length fuel with structural,
  tail-recursive scanning and a reversed accumulator. A one-character
  exponent-sign state preserves the original longest-match behavior.
- Make bounded escape scanning stop after its requested three, four, or
  eight characters instead of first scanning the complete matching suffix.
- Track consumed character counts through literals, punctuation, comments,
  line markers, and skipped input. The located path advances a physical
  UTF-8 byte cursor over consumed prefixes instead of measuring remaining
  UTF-8 suffixes and rescanning source prefixes at every token. Logical
  filename/line state and pragma lexeme boundaries remain unchanged.
- Keep successful default scanning on plain `PreToken`s, without located
  tokens, byte-position state, or parser-table regeneration. Public scanner
  entry points remain available; their compatibility wrappers may compute
  the initial bound once. Failure-only suffix scans remain linear and occur
  only on the single reported failure.
- Add compiled guards comparing full located results with a suffix-based
  reference position calculation, including multibyte characters, comments,
  all literal prefix widths, escapes, digraphs, ignored keywords, warnings,
  line markers, and pragmas. Additional guards cover pp-number boundaries,
  bounded escapes, repeated tokens, EOF offsets, and explicit low-fuel APIs.
- Extend `tests/lexer-smoke.sh` with a 12,000-line, below-1-MiB mixed-token
  fixture ending in a mapped malformed Unicode-adjacent escape. This exercises
  both the default scan and the located error replay. Every CLI probe now has
  a 10-second timeout and must exit with the controlled compiler status 2;
  timeouts and crashes cannot satisfy the negative tests.

No Preparser, Parse, proof-core, response-file, driver-I/O, or parent-owned
file was edited by this worker. Raw malformed UTF-8 rejection remains the
existing byte-policy deviation; output=input semantics and the parent's
long-literal assembly investigation are unchanged.

### Validation and provenance

Final Lexer source SHA-256:
`2edaca0f377c8655b25c6f610f7e6838d690e854d88a46aa8f4a845d53446f9d`.
Test source SHA-256:
`2b7de987b0f00d8c0c912b817d2de58736269d4a13345c99449102bdb64fcc5c`.

Passed on the final source, with all Lake commands serialized by
`flock /tmp/lcc-wave134-build.lock`:

```text
~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Lexer.lean
~/.elan/bin/lake build LCC.Cparser.Lexer
~/.elan/bin/lake build LCC.Cparser.Lexer lcc
bash -n tests/lexer-smoke.sh
git diff --check -- LCC/Cparser/Lexer.lean tests/lexer-smoke.sh
```

The explicit module build completed 16 jobs; the final ordinary native build
completed 562 jobs. Foundational/generated parser dependencies were replayed,
not deliberately regenerated or replaced with baseline artifacts. Unrelated
existing warnings were replayed. Logs and the exact standalone timing helper
are retained under `/tmp/lcc-wave134/lexer-linear/`.

The initial lexer-only native snapshot is preserved as `lexer-linear/lcc`,
SHA-256 `069c3e0eb290818a5f3de1a049756599da5e13e4cc228ce75d0feffceb7062ff`.
It predates the final low-fuel compatibility refinement and the parent's
subsequent Preparser change. Its complete lexer CLI smoke passed in 1.64s.
The prior immutable full-regression binary, SHA-256
`394868d21f58e144350d16439c823a4b72ab4740b52b79fa1624651887635e5d`, passed
the small diagnostic probes but timed out with status 124 on the new bulk
fixture (11.32s for the whole script, including its 10s bulk timeout).
The older `candidate2` control was unsuitable for this complete smoke: it
predates the already-fixed NUL diagnostic escaping and stopped at that probe.

The full source was copied, unmodified, into separate `upstream/` and `fixed/`
directories; all copies match SHA-256
`df05a7a97365d6ac620730605baece5a4755a8fffd65de89e9f322822ce5aa3a`.
Each compiler was invoked in its private directory with:

```text
timeout --kill-after=2s 180s COMPILER \
  -stdlib /home/degen2/lcc/runtime -dparse -dc -dclight -dasm -fall \
  -DARCH_x86 -DMODEL_64 \
  -I/tmp/lcc-wave134/upstream-small-tests/regression floats.c -lm -o floats
```

The include path preserves resolution of the unchanged `../endian.h`.
Upstream `/home/degen2/lcc/ccomp` compiled in 1.80s, exited 0, and its bounded
executable run printed `0 error(s) detected.` with status 0. The initial
lexer-only native snapshot still timed out at 180.00s (status 124, 80,196 KiB
peak RSS); it produced neither frontend dumps nor an executable. This is
**not** a full-compile pass. The parent's independent
`/tmp/lcc-wave134/floats-profile/gdb-linear.log` then showed the next hotspot
in `Preparser.next` beneath `postfixSuffixes`, not in Lexer. The parent owns
that array-sharing fix and the combined full-source timing/corpus rerun.

For isolated final-source measurement, upstream preprocessing produced
611,193 bytes. Under a 10-second process bound, the retained
`LexerTiming.lean` helper invoked through `lake env lean --run` scanned all
118,914 tokens in 2,175 ms with `run`, and 2,578 ms with `runLocated`; token
projections matched exactly and the EOF byte offset was 611,193. These are
**Lean-run lexer-only timings**, not native end-to-end compile timings.

The final native rebuild additionally includes the parent's current Preparser
change. Its separate snapshot is `lexer-linear/final-integrated-lcc`; this
worker's validation of that snapshot is limited to the bounded lexer smoke,
which passed in 1.63s with status 0. Its SHA-256 is
`b8bee1e245b9754d76e8ee3f942b036c803004b90f232d45525ce54770324a86`.
It must not be confused with the unchanged lexer-only timeout snapshot or
with the parent's `floats-two-fixes` measurement.

### Remaining gaps and handoff

- The Lexer changes remove the demonstrated repeated suffix/prefix scans;
  they do not establish general compiler performance or production readiness.
- Final aggregate proof/root gates and the complete upstream regression rerun
  remain parent-owned. A lexer smoke pass cannot discharge the observed
  Preparser/full-compile blocker.
- Existing invalid-UTF-8 policy, failure-recovery differences from CompCert,
  and non-lexer long-literal/resource questions remain as previously recorded.
- Changed repository paths: `LCC/Cparser/Lexer.lean`,
  `tests/lexer-smoke.sh`, and `docs/progress/Wave134-Lexer.md`. No commit made.
