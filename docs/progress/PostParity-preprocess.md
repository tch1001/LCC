# Preprocessing proof work

## Current boundary

The original driver still invokes GCC. An opt-in freestanding implementation
and external-output validator take explicit source strings, initial macros and
header contents. Successful results feed the existing frontend through
`LCC.Driver.Preprocess.checkedRun` or `validatedRun`. The verified core is
unchanged. Proof modules require no assumption about a host preprocessor.

| Result in `LCC.Cparser.Preprocess` | Guarantee |
| --- | --- |
| `run_sound`, `translates_iff`, `Translates.unique` | Successful source/output derivation, exact acceptance at some fuel, unique text |
| `validate_sound`, `validated_iff`, `validate_iff_of_run` | Ordered candidate spellings agree with the derivation, ignoring whitespace, comments and restricted line markers |
| `Translates.ascii_output`, `single_line`, `no_splices` | Canonical ASCII output with one final LF and neither forbidden splice pattern |
| `Expands.normal`, `Preprocesses.ordinary` | No unresolved macro names at each expansion or directive operators in emitted tokens |
| `Expression.eval_lt` | Every successful conditional result is strictly below 2^63 |

`LCC.Driver.Preprocess.validatedRun_checked` proves every successful candidate
check yields the identical complete frontend result to checked preprocessing.
This is a composition equality. It does not prove the correctness of parsing,
elaboration, C2C, filesystem reads, CLI parsing or host processes.

The source language covers phases 1–4 for an explicit subset of C11. It
uses ASCII token spellings, permitting non-ASCII text in comments. It
supports CRLF, trigraphs, line splicing, maximal token recognition,
conditional directives, object, fixed-arity and variadic macros, argument
prescan, rescan, stringization, binary identifier pasting and direct
inclusion from a finite map. Default macro constants model a freestanding
C11 setup. The lexical opening table, directive line grammar, operator
precedence selector, arithmetic table, header policy and canonical rendering
are part of the chosen specification. There is no ISO C equivalence claim.

Cases outside the subset include recursive expansions, function invocations
spanning lines or replacement boundaries, arbitrary hash-operator bodies,
context-dependent builtins, unrestricted integer or character-constant
expressions, computed includes, host search paths, pragmas and location
preservation. Rejection is conservative. Execution fuel bounds derivation
height, with no total time, memory or file-size isolation claim.

### Reproduction

Run from the project root after `lake build LCC`. Set `CCOMP_INCLUDE` to
CompCert's runtime/include path when it differs from `../runtime/include`.

```sh
for test in PreprocessPhysical PreprocessTokens PreprocessMacros PreprocessExpression Preprocess PreprocessFrontend
do
  lake env lean "tests/$test.lean" || exit 1
done
lake env lean --run tests/PreprocessGcc.lean
lake env lean --run tests/PreprocessCorpus.lean --frontend
bash tests/preprocess-checked.sh
```

All 84 unedited `tests/c` inputs match GCC at the preprocessing-token level
and reach C2C with these fixture settings. The test uses C11, no implicit
include directories, CompCert stdarg.h/stddef.h and test-only stdio.h/stdlib.h.
No glibc or hardware result follows. The entries below are chronological and
earlier scope limits may have been superseded.

## 2026-12-14 • Physical source

`LCC.Cparser.Preprocess.physical_iff` proves soundness and completeness of
the first two translation phases for an ASCII C99/C11 subset. The specification
uses separate `Normalizes` and `Splices` derivations. The checked path rejects
lone CR, non-ASCII or disallowed controls, missing final newlines, and final
splices. Empty files are permitted. The default compiler still uses GCC.

Both modules, `lake build LCC` (1891 jobs) and
`lake env lean tests/PreprocessPhysical.lean` passed with the shared
`lean-job` wrapper. The theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. No open build failure. Next implement preprocessing token
recognition, comment replacement, directive interpretation and the frontend
bridge. No claim about the result of GCC or its environment.

## 2026-12-14 • Preprocessing tokens

`tokens_sound` derives `Tokenizes` from a successful scan. The proof composes
`physical_iff` with maximal paths through a shared lexical automaton and
longest punctuator recognition independent of search order. The automaton
describes ASCII C11 preprocessing tokens with explicit spaces, newlines and
one replacement space per comment. The theorem shares the bounded opening
table with the executable. It does not cover universal character names in
identifiers, arbitrary source encodings, header-name context, or convert
preprocessing numbers into C constants.

Both token modules, `lake build LCC` (1893 jobs) and
`lake env lean tests/PreprocessTokens.lean` passed. Only the three standard
axioms occur in `tokens_sound`. No open build failure. Next build phase 4
macro expansion, then directive interpretation, inclusion and frontend use.

## 2026-12-14 • Object and function macro expansion

`expand_sound` constructs fuel-independent derivations of `Expands`.
These use a forward relation for balanced argument collection, argument
prescan, simultaneous substitution and rescanning. `Expands.normal` proves
that no output spelling names an enabled or disabled macro, or an unsupported
operator. This intentionally restrictive subset rejects recursive expansion
and any use of a function macro without its own complete argument list.
It does not implement variadics, pasting, stringizing or context-sensitive
predefined macros. Fuel bounds derivation height, not total work or memory.

Both macro modules, `lake build LCC` (1895 jobs) and
`lake env lean tests/PreprocessMacros.lean` passed. Both theorems use only
the three standard axioms. No open build failure. Next implement directive
syntax and its state semantics, inclusion and the frontend bridge.

## 2026-12-14 • Directives, inclusion and source-to-output theorem

`LCC.Cparser.Preprocess.run_sound` links real input and output strings through
`Translates`. `Processes` carries macro definitions into and out of included
sources and requires each source to balance its own conditional stack.
`Step` and `Chooses` specify local execution, skipped groups, branch choice,
definitions, undefinition and expansion. Inputs are explicit strings and a
header association list, with quotes or angle brackets in the key. There is
no assumption on GCC, header search or the host filesystem. The result uses
one space between spellings and one final LF, then rechecks tokenization.
A successful result has both the source derivation and exactly the derived
spellings on the output side. This is a new path. Default GCC use is unchanged.

The specification shares the restricted line grammar, integer predicate,
header lookup policy, lexical tables and rendering convention. It is not
an equivalence theorem to ISO C or GCC. Conditions support ifdef/ifndef,
defined, one logical negation, and a macro-expanded single decimal constant
or identifier. Unknown directives, active errors, redefinitions, line
markers, pragmas, calculated includes, unrestricted expressions and
unrecognized active text fail. Headers have no per-directory search.
Default predefinitions model three freestanding C11 constants. Inputs must
supply other definitions explicitly. No source locations are preserved.

`lake build LCC.Cparser.Preprocess.DirectivesProof LCC.Cparser.Preprocess`,
`lake build LCC.Cparser.PreprocessProof`, `lake env lean tests/Preprocess.lean`
and `lake build LCC` (1899 jobs) passed. The first build includes the changed
directive module. `step_sound`, `process_sound` and `run_sound` use only the
three standard axioms. No open failure. Next connect to FrontendHook and test
the actual parser, elaborator and C2C on checked text.

## 2026-12-14 • Frontend composition

`LCC.Driver.Preprocess.checkedRun` preprocesses an explicit source and
environment, then hands the successful result directly to
`LCC.Driver.FrontendHook.run`. `checkedRun_sound` supplies `Translates`
for that exact string and equality to the real frontend result, including
diagnostics. It supplies no correctness lemma for the later frontend stages.
Only frontend options are read from `FrontendHook.Options`. The preprocessing
environment is explicit, independent of driver command-line flags.

`lake build LCC.Driver.Preprocess LCC.Driver.PreprocessProof`,
`lake env lean tests/PreprocessFrontend.lean` and `lake build LCC` (1901 jobs)
passed. The theorem uses the three standard axioms. The test inspects an
actual C2C atom after a header defines a declaration's name and initializer.
It also separates a missing header from an ordinary parser failure.
No open build failure. Next exercise a host-preprocessor differential and
validate supplied output without giving it control over frontend text.

## 2026-12-14 • External candidate validation

`LCC.Cparser.Preprocess.validate_sound` requires the actual output candidate
to have its own lexical derivation, allowing white space, comments and
restricted GNU line markers. The source derivation, candidate and canonical
output must agree on every preprocessing token spelling in order. Raw
candidate text must be unchanged by the physical source phases. The
validator discards marker metadata, and rejects pragmas and other
directives. Only canonical output reaches FrontendHook.
`LCC.Driver.Preprocess.validatedRun_checked` proves that every successful
validation gives the identical frontend result to direct checked preprocessing.
There is no assumption that running GCC is correct, or that lexing the
raw, uncanonicalized candidate would give identical locations.

Changed modules, the frontend test and `lake build LCC` (1903 jobs) passed.
`lake env lean --run tests/PreprocessGcc.lean` used the driver's
`Frontend.preprocess_command` for the fixed `tests/preprocess/check.c`
fixture. Actual GCC output with line markers and with `-P` validated and
reached C2C. In both modes the validator rejected separate source, header
and output mutations. The three printed theorems have only the standard
axioms. No open build failure. Next strengthen the acceptance result by
proving determinism of the preprocessing derivations.

## 2026-12-14 • Deterministic semantics

`Translates.unique` proves uniqueness of output for any two derivations,
independently of the implementation's recursion limits. It follows through
maximal lexical paths, argument parsing, macro expansion, directives and
recursive file application. `run_fuel_independent` derives equality of
successful texts for two arbitrary budgets. Rejection can still depend on
budget. `lake build LCC.Cparser.Preprocess.Unique`, the main preprocessing
regressions and `lake build LCC` (1904 jobs) passed with only standard
axioms in the new exported results. No open failure. Next prove completeness
for the restricted semantics at a sufficiently large budget.

## 2026-12-14 • Completeness for restricted semantics

`Translates.complete` proves every declarative translation executes at all
sufficiently large budgets. `translates_iff` characterizes those translations
exactly by existence of a successful budget. The lexical proof shows every
accepted token consumes at least one character and the fixed input-length
bound suffices. The expansion, conditional and include proofs establish
finite thresholds by induction on their derivations. These results concern
the documented subset, including the round-trip spelling requirement. They
do not establish a universal budget or resource bound for all C sources.

`lake build` on `LCC.Cparser.Preprocess.ScanComplete`, `MacroComplete` and
`Complete`, plus `lake env lean tests/Preprocess.lean` and `lake build LCC`
(1907 jobs), passed. Both new principal results use only the standard three
axioms. No open failure. Next extend this completeness result to external
candidate checking.

## 2026-12-14 • Exact validator acceptance and frontend reproduction

`validated_iff` characterizes the external checker for sufficient budgets.
For any given successful direct run, `validate_iff_of_run` gives an exact
acceptance criterion at the same budget using source-derived spellings and
the raw candidate grammar. The frontend `checkedRun_complete` and
`validatedRun_complete` results reproduce the entire given FrontendHook
result for sufficiently large budgets. These are composition statements,
independent of the semantic correctness of the frontend itself.

Explicit builds of `LCC.Cparser.Preprocess.ValidateComplete` and
`LCC.Driver.PreprocessComplete`, the GCC fixture/mutations and
`lake build LCC` (1909 jobs) passed. All four new audited theorems have
only the three standard axioms. Next expose the checked interface for
local source files, with explicit headers and an optional supplied candidate.

## 2026-12-14 • Local command

`lake env lean --run tools/check-preprocess.lean --help` describes the
opt-in command. It uses only explicitly supplied files. It supports
`--quote NAME PATH`, `--angle NAME PATH`, unsigned decimal `-D` values,
`-U`, a fuel override and an optional `--candidate FILE.i`. Success emits
the canonical text, never the candidate. Rejection exits with status 2
and leaves stdout empty. Argument parsing, files and IO are unverified.
The standard compiler driver is unchanged.

`lake env lean tools/check-preprocess.lean`, `bash tests/preprocess-checked.sh`
and `lake build LCC` (1909 jobs) passed. The script checks both output modes
against a fixture, explicit angle names, macro options and rejection of
wrong output, invalid definitions, exhausted budgets and missing headers.
No open build failure. Next review the lexical and conditional boundaries
against more real C examples and record any new exclusions.

## 2026-12-14 • Defined-test chains, aliases and corpus differential

Added homogeneous `&&` or `||` chains of optional-negation defined-tests,
with semantics in terms of universal or existential quantification. Mixed
operators and general arithmetic expressions remain outside the grammar.
Environment and CLI definitions now also admit a single identifier as the
replacement. These suffice for the ABI type macro in CompCert's stddef.h.
All soundness, determinism and completeness results still build.

`CCOMP_INCLUDE=/home/degen2/lcc/runtime/include lake env lean --run tests/PreprocessCorpus.lean`
ran unedited `tests/c` files with `-std=c11 -nostdinc`, actual CompCert
stdarg.h and stddef.h, test-only stdio.h and stdlib.h declarations, and
explicit macro inputs. 80/84 source texts accepted, with all 80 externally
produced GCC candidates validated. Both paths correctly rejected
48 (a non-ASCII comment), 65/83 (pasting, stringizing and variadics) and
84 (stringizing and general conditional expressions). This test checks
preprocessing only, with fixture headers and no glibc or runtime claim.
Changed modules, CLI, main preprocessing, frontend, GCC mutation tests
and `lake build LCC` (1909 jobs) passed. The audited theorems still use
only the three standard axioms. Next isolate Unicode comment contents from
the ASCII preprocessing-token grammar.

## 2026-12-14 • Non-ASCII comments, ASCII output

Physical decoding now permits non-ASCII characters above the C1 control
range through phase 2. Phase 3 admits them in comments only and checks
individual spelled tokens. This supersedes the earlier physical-character
restriction. `Scans.ascii_spellings` proves every scanned spelling is ASCII.
`Translates.ascii_output` proves the same for the whole canonical string,
including separators. Non-ASCII identifiers and literals still fail closed.

Changed modules, physical, token and main tests passed, with only the
standard axioms in the new output theorem. The corpus differential now
accepts 81/84 GCC outputs under the same explicit-header conditions,
rejecting 65, 83 and 84 on both paths as expected. `lake build LCC` passed
(1909 jobs). No open failures. Next review fixed-arity function macro
argument boundaries and the remaining unsupported macro cases.

## 2026-12-14 • Variadic and forwarded arguments

The final ellipsis may now bind `__VA_ARGS__` in an ordinary function
replacement. The required comma separating a fixed argument and its
variadic group cannot be omitted. Argument prescan also supports a whole
bare function-like macro name supplied for invocation in a substituted
body. Uninvoked function names left in final output remain rejected.
`ExpandArgs` now distinguishes these delayed invocations. The existing
soundness, determinism, completeness and no-macro-residue proofs still
pass. Changed modules, macro tests, main regressions and `lake build LCC`
(1909 jobs) passed with the standard axiom footprint. No open build failure.
Next check restricted single-token stringizing and identifier pasting.

## 2026-12-14 • Raw hash operands

Added a restricted grammar for unary stringizing of an identifier or a
digit-only token, and binary pasting of such operands into one identifier.
The entire body must be the operator form with the corresponding formal
parameters, including equivalent digraph spellings. `Prepares` distinguishes
raw operations from ordinary prescan and substitution. Pasting rescans the
result. Arbitrary multi-token stringization, pasted numbers, mixed operator
bodies and empty placemarker operands still fail closed. These limits avoid
guessing discarded whitespace or implementing only part of an escape rule.

All changed modules, main and macro tests and `lake build LCC` (1909 jobs)
passed. The same explicit-header corpus now checks 82/84 GCC candidates,
including the full 83_preprocessor_rescan.c, with expected rejection of
65 and 84. Standard axiom footprint for the audited results. No open build
failures. Next implement a bounded nonnegative conditional-expression
subset for the arithmetic and comparison tests.

## 2026-12-14 • Bounded conditional expressions

The conditional grammar now handles parentheses, defined operands, logical
negation, arithmetic, bitwise, comparison and logical binary operators.
`Expression.Evaluates` gives big-step derivations with soundness, uniqueness
and completeness for sufficient fuel. Precedence selection, lexical
resolution of defined operands and arithmetic tables are shared with the
implementation. Values remain in the nonnegative common signed/unsigned
range below 2^63. Unsupported suffixes, negative results, overflows,
shifts, division by zero, ternaries and uncheckable short-circuit operands
fail closed. Decimal, hexadecimal and octal literals accept a U/u suffix.

All changed modules, `tests/PreprocessExpression.lean`,
`tests/Preprocess.lean`, the GCC corpus and `lake build LCC` (1911 jobs)
passed. Audited declarations have only the standard three axioms. The
explicit-header corpus now validates 83/84 candidates, including 84 and
its conditional arithmetic and command-line definitions. 65 remains
outside the single-token stringization grammar. Next retain argument and
replacement-list whitespace for a restricted multi-token stringization.

## 2026-12-14 • Whitespace-preserving stringization and 84/84 fixture candidates

Preserve spaces in ordinary text and replacement bodies until directive
execution emits the expanded spellings. Whitespace between a function-like
macro name and an invocation is permitted. `stringize_iff` proves that the
raw argument transformation corresponds to separate whitespace-collapse
and quote/backslash escaping relations. The grammar still restricts hash
operators to an entire replacement body. Pasting remains binary with
single-atom operands and one resulting identifier. Unsupported shapes
reject without fallback.

`CCOMP_INCLUDE=/home/degen2/lcc/runtime/include lake env lean --run tests/PreprocessCorpus.lean`
now validates **84/84** GCC outputs over unedited C corpus sources,
including 65. The test sets C11, disables implicit headers, supplies
CompCert stddef.h and stdarg.h and two small test-only declarations headers
for stdio.h and stdlib.h, plus explicit macro inputs. This result concerns
ordered preprocessing spellings. It says nothing about system header
support, exact output spacing, location metadata, C execution or full
ISO C coverage.

All changed modules, the six standalone Lean test files, GCC marker and
mutation tests, CLI test and `lake build LCC` (1912 jobs) passed.
`#print axioms` results remain the standard three. No open build failure.
Next exercise the same fixture corpus through FrontendHook.

## 2026-12-14 • Full corpus frontend fixture

`CCOMP_INCLUDE=/home/degen2/lcc/runtime/include lake env lean --run tests/PreprocessCorpus.lean --frontend`
checked all 84 GCC candidates and passed all 84 canonical results through
`Driver.Preprocess.validatedRun` to the existing frontend and C2C with zero
frontend errors. The harness enables the declared struct-passing, packed
struct or unstructured switch options for the corresponding fixture.
The test-only stdlib.h now also declares exit. `lake build LCC` passed
(1912 jobs). No executable C code was run. These are regression results,
not proof of downstream frontend semantics. The fixture headers and
language restrictions from the preceding entries still apply.

No open build failure. Next derive canonical text properties needed at
the parser boundary, starting with absence of directive operators and
embedded newlines.

## 2026-12-14 • Exact parser input properties

`LCC.Cparser.Preprocess.Boundary` proves `Translates.single_line`,
`Translates.no_splices` and `Preprocesses.ordinary`. The proof excludes LF
inside individual token spellings, derives a single trailing newline for
the canonical text and rules out both backslash-LF and trigraph-LF
infixes, using the independent phase-1 derivation. No output token is
a directive operator or one of the unsupported dynamic macros.

`lake build LCC.Cparser.Preprocess.Boundary`,
`lake env lean tests/Preprocess.lean` and `lake build LCC` (1913 jobs)
passed. All new printed theorems have only the three standard axioms.
The parser agent reports that its separate commit 769cd08 exposes
`Parse.check_preprocessed_iff` with the exact `no_splices` conjuncts.
After integration the intended bridge is
`(Parse.check_preprocessed_iff filename text text).mpr ⟨rfl, h.no_splices⟩`
for `h : Translates env source text`. This lane does not import or build
the other branch. No open build failure. Next consolidate the proof
boundary and verify the numeric range of accepted conditional expressions.

## 2026-12-14 • Numeric bounds and raw defined operands

`Expression.eval_lt` proves the strict upper bound 2^63 for successful
conditional results via the checked numeric fold and every operator.
`Resolves` specifies bare and parenthesized defined operand lookup ahead
of macro expansion. `resolveDefined_sound`, `Resolves.complete` and
`Resolves.unique` connect that independent grammar to the evaluator and
its source-level proofs. All changed modules, expression and main tests
and `lake build LCC` (1914 jobs) passed. All printed declarations have
only the standard three axioms. No open build failure. Next perform the
final combined verification and hand off the exact parser bridge.

## 2026-12-14 • Recovery checkpoint

At 501d253 the explicit 25-module preprocessing build plus the root completed
successfully (1914 jobs). All six Lean regression files, both GCC marker
modes and all three independent mutations in each mode, 84/84 fixture GCC
candidate checks, 84/84 frontend translations and the CLI script passed.
Thirty distinct printed axiom receipts each contain exactly `propext`,
`Classical.choice` and `Quot.sound`. The lane source scan and
`git diff --check 4813629 HEAD` passed. No open build or test failure.

The next cross-branch action is to apply `Translates.no_splices` to the
parser lane's `Parse.check_preprocessed_iff` once both are integrated. The
proof boundary and remaining language exclusions are summarized above.
The default executable remains unchanged. No binary or post-expansion
semantics result is implied by this checkpoint.
