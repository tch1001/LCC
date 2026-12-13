# Post-parity lexer

## 2026-12-14 — adjacent string literals

`LCC.Cparser.LexerProof.Merge` proves `mergeRun_sound`, `Joined.contents`,
`concatStringLiterals_sound` and `concatStringLiterals_eof` for the real
post-classification code. The specification groups maximal runs in source
order and retains the first location. The right-to-left compatibility rule
drops the encoding constraint of an empty tail. Non-string tokens pass
through verbatim. These statements assume success and do not assert
completeness of error handling. Named scanner internals in Lexer.lean were
made public so separate proof modules can refer to them. The implementation
and the driver calls are unchanged.

Explicit builds of Lexer, LexerProof.Merge, LexerProof and LCC (1,891 jobs)
passed. `lake env lean tests/LexerProof.lean` reported only standard axioms,
at most propext, Classical.choice and Quot.sound. No open build errors.
Next prove source consumption, lexical classification and EOF for the String
tokenizer, then connect the two stages through separate pre-parser proofs.

## 2026-12-14 — lexical rules

The Common, Literal, Number and Trivia modules establish successful-match
soundness and consumed widths from the scanner functions themselves. Numeric
matches decompose into a maximal preprocessing number and an integer,
decimal floating or hexadecimal floating spelling with exact payloads.
Literal bodies decompose into ordinary characters and escaped characters,
with forward encoding for each configurable character width. A block comment
ends at its first terminator. Line comments end at EOF or a newline. Logical
locations follow newlines, pragmas and line markers, including oversized
line numbers. The grammars share the compiler's character classes, digit
values, suffix inventory, optional string convention and negative directive
guards. These results do not establish equivalence to the OCaml lexer.

All four modules, LexerProof and LCC (1,895 jobs) built. The expanded
tests/LexerProof.lean axiom checks report only standard axioms. No open
build errors in these modules. Next connect identifiers, punctuators and
the main token loop to the lexical relation.

## 2026-12-14 — whole-token stream

The Words, Scan and Stream modules prove a successful scan of a String
satisfies the declarative `Stream` specification, for every Config. In the
default configuration `tokenize_sound` exposes this fact as `Lexed` directly
from the driver-facing `tokenize`. The derivation covers the entire input,
including whitespace, ignored keywords, comments, directives and EOF.
Each nonempty step has a spelling, a suffix, a logical location before
and after the step, and a line-beginning mode. `initial_sound` proves the
scanner's returned width equals the spelling length. `Next.end_or_consumes`
gives strict progress for non-EOF tokens. `Stream.wellFormed` bounds the
number of non-EOF tokens by source character count, excludes the three
pre-parser identifier classes and guarantees one trailing EOF. The corollary
`tokenize_eof` is ready for parser composition.

Punctuation matches every returned spelling to an entry in the existing
table and proves maximality among all matching entries. Table ordering is
kernel checked. The character predicates, keyword and punctuation tables,
the negative literal-prefix guard on identifiers, and the previously
listed shared conventions remain part of the specification. There is no
assumption of a successful sub-scan other than overall success. This
establishes soundness in the LCC dialect, leaving completeness, diagnostics
and external C or OCaml equivalence open. The ByteArray decoder and located
path are separate.

Explicit builds of Words, Scan, Stream, LexerProof and LCC (1,898 jobs)
passed. `lake env lean tests/LexerProof.lean` checked standard-only axiom
dependencies and concrete cases with a mapped filename, Unicode surrogate
pair, longest assignment operator, hex float and skipped trivia. There
are no open build errors. Next show the loop bounds are sufficient and
derive agreement between located scanning and the normal path.

## 2026-12-14 — bounds and located projection

`run_bound` proves that replacing both loop budgets by any value strictly
greater than the input character count leaves the entire result unchanged.
The proof descends over the literal, next-token and token-list loops and
uses strictly decreasing character counts for every recursive call.
`runLocated_project` equates the optional success result of the ordinary
path with that of the located path after erasing spans. Thus success,
token payloads, their order and all warnings agree. This does not equate
rendered errors or yet justify the physical byte positions. Explicit builds
of Fuel, Located, LexerProof and LCC (1,900 jobs) and the expanded axiom
checks pass. Next verify physical offsets and EOF on the located path.

## 2026-12-14 — source spans

`runLocated_positions` gives a source decomposition and logical token
witnesses for every successful positioned scan. `Advance` counts physical
bytes by Lean's Char.utf8Size and resets line starts immediately after
newlines. The pragma spelling, as in the implementation, starts after the
leading hash and ends after the newline. `runLocated_bounds` derives ordered
nonoverlapping half-open intervals, positive ordinary widths and a zero-width
EOF exactly at text.utf8ByteSize. This result covers successful scans.
Failure positions and precise error strings remain open. Explicit Position,
LexerProof and LCC builds (1,901 jobs) and axiom/regression tests passed,
including a non-ASCII pragma and literal. Next connect raw UTF-8 decoding
to the String result.

## 2026-12-14 — exact raw-byte decoding

`decodeUtf8Bytes_iff` identifies the complete success language of the
custom decoder with Lean's String.toUTF8, both directions and for all
Unicode scalar values. `runBytes_utf8`, `runBytesLocated_utf8`,
`tokenizeBytes_utf8` and `tokenizeBytes_iff` connect these byte entry points
to the public String path. `tokenizeBytes_sound` extracts an exact original
source witness together with its lexical derivation. Explicit Bytes,
LexerProof and LCC builds (1,902 jobs) passed. The tests/LexerProof.lean
axiom check found only standard axioms, and boundary cases for UTF-8
overlong, surrogate and out-of-range bytes passed. Error diagnostic
contents remain outside the theorem. Next replace the remaining negative
scanner guards by grammatical exclusions.

## 2026-12-14 — independent priority exclusions

`Directive` and `Lexeme.word` now use grammatical exclusions, independent of
the implementation of lineMarker, pragmaLine and literalPrefix. Completeness
of all three corresponding spelling rules and List.span discharges the
negative branch obligations in the actual scanner. This supersedes the
earlier negative-guard caveat. The specification still shares character
predicates, digit/escape values, tables and conventions. Full lexical
completeness remains open. Explicit builds of Common, Literal, Trivia, Scan,
LexerProof and LCC (1,902 jobs) passed, as did all axiom and regression
checks. Next expose direct source spelling witnesses for each emitted token.

## 2026-12-14 — occurrence extraction

`tokenize_at` recovers the source prefix, actual token spelling, suffix,
scanner modes and logical locations from a token stream split at an
arbitrary non-EOF occurrence. It also provides a derivation of the remaining
token stream from the exact unconsumed characters. The prefix length in
characters is at least the number of preceding tokens. `tokenize_name`
and `tokenize_integer` specialize the spelling, location, grammar and
remaining stream. The regression exercises the second of two identical
tokens with the same location. Explicit Words, Scan, Stream, Extract,
LexerProof and LCC builds (1,903 jobs) and the expanded test suite passed.
Next prove both directions for string-run merging.

## 2026-12-14 — string-merge completeness

`mergeRun_iff` and `concatStringLiterals_iff` establish both directions for
the declarative Joined and Merged specifications, superseding the earlier
success-only caveat. Determinism of the relation and idempotence of the
scanner pass follow. These statements characterize success, leaving the
wording and location of errors outside their scope. MergeComplete,
LexerProof and LCC (1,904 jobs) built, and the full axiom/regression file
passed. Next connect character payloads with Lean's canonical UTF-8 encoder.

## 2026-12-14 — Unicode and payload bounds

`Spelling.units_encoded` shows that unescaped characters and UCNs denote
Unicode scalar values. Their UTF-8 code units coincide with Lean's
String.utf8EncodeChar and UTF-16 code units satisfy the arithmetic surrogate
formula. EncWide selects the appropriate representation by configuration.
Numeric and mnemonic escape values bypass re-encoding. `tokenize_payload`
establishes that all emitted character and string codes are below 2^64
and rules out EncUTF8 on character constants. Explicit Encoding, LexerProof
and root LCC (1,905 jobs) builds passed. The 51 axiom checks in
tests/LexerProof.lean found only propext, Classical.choice and Quot.sound
or subsets thereof. Maximum and overflowing numeric escapes were checked.

### Recovery

Use the assigned lean-job wrapper with `lake build LCC.Cparser.LexerProof LCC`
and `lake env lean tests/LexerProof.lean`. There are no open build errors in
this lane. Public successful String lexing is sound for the LCC spelling
grammar, with the shared lexical tables and definitions identified above.
Raw decoding and post-classification literal merging each have their own
two-way success theorem. General completeness of String tokenization,
agreement of error and warning reports with a diagnostic specification,
equivalence to ISO C or the external OCaml lexer, and surrounding stages are
outside these results. A next step toward lexical completeness is proving
the converse for preprocessing numbers followed by each of the three
numeric grammars.
