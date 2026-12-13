# Post-parity parser work

## 2026-12-14 — The finite Menhir input

`LCC/Cparser/ParserWord.lean` proves that every derivation headed by
`translation_unit_file'nt` ends in exactly one EOF. The kernel checks
the EOF discipline of every production against the generated tables. A
mutual induction over Menhir trees and tree lists then gives the property
for every derivation. Two such prefixes of the same infinite buffer
necessarily have identical finite words and residual buffers.

`Parse.lean` relates its array-backed cursor to a word followed by an
infinite EOF buffer and proves that diagnostic spans cannot affect successful
results. `ParseTokensProof.lean` uses both Menhir correctness and completeness.
For either public token wrapper, returning an AST is equivalent to the
existence of a grammar derivation with exactly that semantic value and size
at most `2 ^ logFuel`. The word goes through the first EOF, inserting one
when absent. For terminated lists `parse_tokens_exact` proves this for the
entire input. Successful parses are monotone in fuel.

Checks completed using the shared `lean-job` wrapper. Explicit builds of
`LCC.Cparser.ParserWord`, `LCC.Cparser.Parse`, `LCC.Cparser.ParseTokensProof`
and root `LCC` (1,891 jobs) passed. `lake env lean tests/ParserBoundary.lean`
passed all positive, negative, early EOF, implicit EOF and low-fuel cases.
The EOF theorem uses `propext` and `Quot.sound`. All four tested wrapper
theorems use only these and `Classical.choice`.

This first checkpoint is independent of lexer and preparser correctness.
It gives no totality bound for the driver's fuel policy. Next, check the
preparser's relationship to raw tokens, prove local name-resolution rules
and compose through the actual text wrappers.

## 2026-12-14 — Conservation through the real recursive preparser

`Preparser.St` and its action monad are now indexed by the input stream.
The proof field states that the emitted array followed by the remaining
input recovers the original tokens after erasure of identifier classes.
The lookahead, consumption and deferred retagging primitives each preserve
this invariant. It is erased in generated code. Retagging reads the name
and location from the actual array slot. The public entry points check
that the remaining input is empty and supply EOF on direct calls that
lack it. Lexer input already includes EOF.

`PreparserProof.classifyDetailed_sound` (in the `Preparser` namespace)
and `classify_sound` prove the public postcondition, with
`Classified.identifier` recovering the possible tags and preserving the
exact spelling and location at a given position. `classifyDetailed_eof`
preserves single-final-EOF input. The lookup, memoization, variable versus
typedef discrimination, forced tag for declarators and other namespaces,
builtin scope, declaration, shadowing, and saving and restoring a context
around an arbitrary successful action have separate rule proofs. These
are local semantic results. They do not establish the C scope or declaration
chosen at every position of the whole recursive grammar.

Explicit builds of `Preparser`, `PreparserProof`, `Parse`, `ParseTokensProof`
and root `LCC` (1,892 jobs) passed. The extended `tests/ParserBoundary.lean`
checks duplicate and implicit EOF, redeclarations, struct tags and nested
shadowing. All tested theorems use subsets of the three standard axioms.
Next, connect the lexer/preparser/merge chain to the source-text APIs and
specify the source phase check.

## 2026-12-14 — Text wrappers and the source check

`Parse.check_preprocessed_iff` characterizes successful filtering as identity
on texts containing neither forbidden infix (backslash followed by LF, or
`??/` followed by LF). The proof relates the driver's recursive search
to `List.IsPrefix` and `List.IsInfix`.

`ParseProof.lean` proves iff statements for `tokens_stream`, both
`parse_string` fuel choices, and `parse_preprocessed_text`. They expose
the actual successful lexer, preparser, and adjacent-string-merging runs,
the preparser conservation theorem, and a derivation yielding the exact
returned AST within the selected fuel. `ParsedWith.exact` removes the
first-EOF normalization when supplied the two explicit lexer facts about
termination of tokenization and preservation by concatenation. These facts
are separate stage obligations in this worktree. No textual correctness
assumption about preprocessing or lexing enters the wrapper proofs.

Explicit builds of `Parse`, `ParseProof` and root `LCC` (1,893 jobs) and
`lake env lean tests/ParserBoundary.lean` passed. Regressions include
empty input, adjacent strings, forbidden sequences inside comments,
overlapping trigraph prefixes and low fuel. All six new axiom receipts
report exactly `[propext, Classical.choice, Quot.sound]`.

Open work includes connecting the separate lexer facts at integration,
proving the global scope policy and full grammar coverage of the preparser,
and bounding resource requirements. Reading files from the host remains
outside the theorem. Next, strengthen the executable's context invariant
to constrain all successful identifier classifications.

## 2026-12-14 — Global typedef provenance

The indexed state now carries a derivation of `Preparser.Resolution` in
place of a bare stream equality. Conservation follows by induction on this
derivation. The rules cover context membership and lookup memoization,
consumption, non-typedef overrides, binding, shadowing and restoration
from an earlier prefix of the same source. Runtime checks use the saved
token count, the index of the typedef keyword (retained instead of a
Boolean), and the declarator slot, including spelling and location.
Incorrect internal references fail closed. Proof fields are erased.

`classifyDetailed_resolved` recovers a derivation for the exact output on
explicitly terminated input. `TypedefProof.lean` proves that every active
type name and every emitted typedef use on ordinary raw input is either
`__builtin_va_list` or has an earlier typedef keyword and a following
same-spelled identifier strictly before the use. The last theorem,
`classifyDetailed_type_declared`, assumes only that no input name arrived
preclassified (`∀ t ∈ raw, original t = t`). The more general
`classifyDetailed_type_use` exposes the case of a preclassified token at
the same position. These results do not show that the complete C grammar
schedules every operation at precisely the correct lexical scope. In
particular the abstract restoration rule requires a derivable earlier
context, without encoding a C block tree.

Verification used the shared `lean-job` wrapper for explicit dependency
builds and `lake build LCC lcc` (2,227 jobs). The final proof-only changes
also passed `lake build LCC` (1,894 jobs) and
`lake env lean tests/ParserBoundary.lean`. All six new axiom checks use
only `propext`, `Classical.choice` and `Quot.sound`. New cases cover
nested typedefs, a function pointer, comma-separated declarators, parameter
shadowing, and invalid scope escape. The native executable passed
`tests/parser-errors-smoke.sh` and `tests/lexer-smoke.sh`. Running
`bash tests/run.sh` with `CCOMP=/home/degen2/lcc/ccomp`,
`RUNTIME=/home/degen2/lcc/runtime` and
`COMPCERT_CONFIG=/home/degen2/lcc/compcert.ini` gave **84/84**
byte-identical assemblies and **84/84** identical status/stdout results.

Next, pair independent raw-token and merging specifications with resolution
and derivation, and remove intermediate implementation equalities from the
resulting specification. Full grammar-level scope correctness remains open.

## 2026-12-14 — Completeness without an assumed LR fuel bound

`ParserSize.lean` checks one linear inequality for each of the 337
generated productions. The offsets bound nodes minus 32 times token count
for the symbol in question, including the nullable nonterminals. Mutual
induction proves `pt_size tree + 30 ≤ 32 * word.length` for every derivation
of the whole file. The finite table was found by iterating the production
constraints starting at −31. Only the kernel-checked certificate matters.

`ParseCompleteness.lean` proves automatic fuel sufficiency for every
grammatical word, including implicit and early EOF, and uniqueness of the
Cabs semantic value. `parse_string_exact_iff` drops the fuel condition
entirely on a successful terminated token stream. If a manual-fuel parse
succeeds, automatic fuel yields the same AST. After successful tokenization
and classification, rejecting the input implies no grammar derivation for
the visible word. These results require no assumption about the size of
the parse tree. They do not bound the recursive pre-parser or the number
of steps on malformed LR inputs.

Explicit builds of `ParserSize` and `ParseCompleteness`, root `LCC`
(1,896 jobs), and `lake env lean tests/ParserBoundary.lean` passed. The
size theorem uses only `propext` and `Quot.sound`. Other new receipts use
at most those and `Classical.choice`. The sibling integration lane already
owns instantiation of the source relation with separate lexer proofs.
Next, investigate a step bound for all LR results, including rejection.

## 2026-12-14 — Bounded LR execution even on malformed input

The grammar bound now also controls the actual shift/reduce machine.
`ParserBudget` checks the generated goto rows and verifies that a state
entered by shifting EOF can only close the parse. `ParserSteps` proves
that all suffixes of every reachable stack satisfy the checked offset cap.
Each reduction increases the sum of stack offsets by at least one. Each
shift decreases it by 31 and consumes one input token, charging at most
one implicit EOF beyond the supplied list.

Consequently, a run still making progress after `2 ^ logFuel` steps
satisfies `2 ^ logFuel ≤ 32 * (length + 1) + 2` for **arbitrary** tokens.
`Parser.Budget.no_timeout` proves that the automatic parser cannot exhaust
its fuel, including on malformed input. `Parse.parse_string_failure` shows
that, after successful production of the token stream, rejection by the
real source API has a failing LR state and lookahead. These results give no
termination or resource guarantee for the other stages or for host execution.

Explicit builds of `ParserSize`, `ParseCompleteness`, `ParserBudget`,
`ParserSteps` and root `LCC` (1,898 jobs) passed. The expanded
`tests/ParserBoundary.lean` passes, including raw malformed words with
implicit and early EOF. All three new receipts show only the standard three
axioms. Next, relate the diagnostic replay index to that failing lookahead.

## 2026-12-14 — Diagnostic replay

`ParseReplay` relates the one-step diagnostic replay to Menhir's actual
`parse_fix` execution. Shifts advance the cursor, reductions leave it
unchanged and the two halves of a recursive execution concatenate.
For every fuel and input, `parserFailureIndex_spec` returns an index for
an LR failure whose padded token equals its lookahead. Acceptance and
timeout have no such index. The cursor cannot skip an earlier EOF or
move past an implicit EOF. On a terminated stream, a failing token is at
the reported zero-based index, including failure at the explicit EOF.
`parse_string_failure_index` applies this to the source API after the
token stage succeeds and yields a terminated stream.

Explicit builds of `Parse` and `ParseReplay` passed, as did `LCC lcc`
(2,232 jobs). `tests/ParserBoundary.lean` passed 33 guards and 40 axiom
checks. The three index receipts use only `propext` and `Quot.sound`.
The source result additionally uses `Classical.choice`. Native parser and
lexer smoke tests passed. Against the reference ccomp, all 84 corpus
cases had byte-identical assembly and matching status and stdout. Both
compilers rejected the eight negative cases with status 2.

No build or test failures remain. These proofs address token indices.
Source spans, diagnostic text and full C scope rules are still open.
Next, relate the reported index to the span reattachment code.

## 2026-12-14 — Alignment of the located diagnostic pass

`ParseSpans.lean` proves how the parser reattaches raw lexer spans to
its classified and merged token stream. `Span.Alignment` records one
span per parser token. An ordinary token, including a retagged name,
keeps its original span. A string covers the start of the first through
the stop of the last literal of its maximal run. The proof follows
the successful literal concatenation pass, proves an alignment exists
and then shows that the diagnostic pass realizes that alignment.

`Span.failure_report` ties the actual source wrapper's LR rejection to
the failing token, its UTF-8 byte range and the concrete call to
`ErrorReports.reportLocatedContext`. The range has positive width
inside the file, except that EOF is empty at the end. The sliding
buffer contains precisely the failing span and, after the first
token, the previous span. The compiler's executable algorithms are
unchanged in this checkpoint. The relevant helpers are now public.

The theorem requires a successful, terminated parser stream and
explicit lexer facts. `Span.Scanned.of_projection` takes the located
projection, freshness of names and EOF. `Span.widths_of_bounds`
and the pairwise premise use the located lexer range contract. The
separate integration lane has the lexer lemmas. This worktree does
not assume them as axioms. The proof covers LR rejection after the
token stage. Pre-parser errors, pretty-printing semantics and full C
scope correctness remain open.

Explicit builds of `Parse` and `ParseSpans` and the combined `LCC lcc`
build (2,233 jobs) passed. The parser boundary test passed 40 guards
including a UTF-8 multi-literal case and mismatched source. Of 49 axiom
receipts, 36 used the standard three, 11 used `propext` and `Quot.sound`,
and two used only `propext`. Both native smoke suites, 8/8 negative cases
and 84/84 byte-identical assemblies with matching status/stdout passed.
No build or test issues remain. Next, verify pre-parser failure cursors.

## 2026-12-14 — Pre-parser cursors and exhaustive rejection cases

The pre-parser now tracks the last consumed token up to identifier
classification. Internally, its exception carries a proof that the
cursor splits the original stream into consumed and remaining tokens.
The structured public error type is unchanged. The proof fields are
erased. `Preparser.classifyDetailed_failure` exposes this property
for the actual recursive-descent implementation. The `AtCursor` lemmas
give the current raw token and its location, the preceding token,
the exact implicit-end condition and the cursor bound. Lookahead and
deferred overrides may alter tags but preserve spelling and location.

`ParseFailure.lean` applies those results to the actual failure reports.
`Span.preparser_report` uses the raw token span at the cursor, before any
string merging, given the explicit lexer scan and byte-width contracts.
`Span.preparser_at_end` characterizes the line fallback when no token
remains. `Parse.parse_string_error_iff` characterizes all failures of
the automatic text driver as a lexer, pre-parser, literal-merging or LR
failure. An LR failure has an actual state and failing token at the
replayed index of the canonical word. The driver cannot introduce
an LR timeout. This statement needs no lexer or grammar hypotheses.
`parse_preprocessed_text_error_iff` adds the source check.
`check_preprocessed_error_iff` proves the two rejection conditions and
which message wins if both patterns occur.

The verification set covers every changed module explicitly and imports
all proof modules in `LCC.lean`. The combined `LCC lcc` build passed
(2,234 jobs). `lake env lean tests/ParserBoundary.lean` passed 47 guards
and 62 axiom checks. Of those, 45 used all three standard axioms,
14 used only `propext` and `Quot.sound`, and three only `propext`.
Cases cover previous/current tokens at byte and line boundaries, a
memoized typedef name, explicit and implicit EOF, and splice priority.

There are no unresolved build failures. Full C scope correctness and
coverage by the pre-parser remain open. A useful next step is to
represent C block and parameter scope entry and exit in the resolution
relation and prove that parser productions restore the correct preceding
frame. The sources of lexer failures, the meanings of the messages and
host I/O remain separate obligations.

The final native executable had SHA-256
`533fbf57021b79f4f8c2307f9e2e0c81d5cb8bf527139867444f6f31c918a1dd`.
It passed both smoke suites and rejected all eight negative cases with
the same exit status as ccomp. All 84 comparisons produced byte-identical
assembly and matching status and stdout.
