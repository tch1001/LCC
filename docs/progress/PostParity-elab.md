# Elaboration proof lane

## 2026-12-14 • Shared typed C observation

`LCC.Cparser.CSemantics.evalProgram : C.program → Option Int32` observes
the unique default-storage `int main(void)` returning an integer. This
standalone module provides the C-tree interface for Elab, C-to-C and C2C
proofs. It does not alter the production frontend.

* Variables are stamped. Reading an uninitialized local or assigning to an
  undeclared stamp fails. Automatic int declarations may have pure initializers.
  Hoisted locals must be uninitialized. Binding scopes rely on globally fresh
  stamps and well-scoped references, as in Elab. The evaluator retains
  inaccessible stamps on block exit.
* Pure int expressions use CompCert's signed 32-bit operations. Division by zero,
  signed division overflow and out-of-range shift counts produce no result.
  Unchosen operands of short-circuit operators and conditionals are not evaluated.
* Skip, sequencing, blocks, declarations, bare assignments, expression statements,
  conditionals and returns are supported. A return skips the rest of a sequence.
  Other function definitions and non-main extern declarations can be present.
  There are no calls, global accesses, observable events, volatile accesses,
  loops or pointers on a supported execution path. Unsupported operations on
  the path produce no result. This observation alone is neither a type checker
  nor a proof about CompCert Csem.
* The tests at `tests/CSemantics.lean` parse real C, invoke `Elab.elab_file`
  with the driver's builtin environment and run `FrontendHook.transformWithDebug`.
  All 13 checks passed for both endpoints, including shadowing, implicit main
  return, short-circuiting, undefined operations and unsupported paths.

Build using `lake build LCC.Cparser.CSemantics` and run
`lake env lean tests/CSemantics.lean`. The next step is a declarative
Cabs-to-C typing and binding relation, a checked executable translation
validator, and proofs relating their observations for the supported fragment.

## 2026-12-14 • Typed expression validation

`LCC.Cparser.ElabExprProof` adds a declarative relation `IntExpr Γ s t`
with independent source literal decoding (decimal, octal and hexadecimal),
lexical name resolution, exact int annotations, operator correspondence,
conditionals and explicit int casts. `checkExpr` is executable and produces
evidence for this relation. `checkExpr_complete` proves completeness for
the relation. `IntExpr.eval_eq` proves that for every pair of matching
name and stamp environments the Cabs and typed C evaluations agree, including
failure. The proof covers lazy operators and signed shift/division failure
cases. It uses the same 32-bit machine primitives on both sides. There is no
assumption about the implementation of Elab.

`lake build LCC.Cparser.ElabExprProof`, `lake build LCC` and
`lake env lean tests/ElabExprProof.lean` passed. The test invokes the real
parser and Elab on 11 return expressions, verifies invalid literal rejection
and attempts to corrupt types, values, operators and stamp resolution.
`#print axioms` for `checkExpr_sound`, `checkExpr_complete`, `literal_range`
and `IntExpr.eval_eq` reports exactly `[propext, Classical.choice, Quot.sound]`.

Next, lift the relation to statements, declarations, assignment and the
implicit return at the end of main. No claim yet about program preservation
or the set of outputs that the unmodified Elab can produce.

## 2026-12-14 • Whole-function translation validation

The executable `LCC.Cparser.ElabProof.validate` now checks a complete
Cabs file against a complete typed C output. Its declarative judgement
`TypedProgram` requires one `int main(void)` or `int main()` definition, the
corresponding typed signature, a typed body and the generated final
`return 0;`. Locations are ignored. Every branch and statement is checked,
including unreachable ones. The fragment includes expression statements,
skip, conditionals, nested declaration-free blocks, returns, single-name
automatic int declarations in the outer block and direct assignment.
The source interpreter updates names. The target interpreter updates stamps.
`MatchStore` preserves declared bindings, uninitialized status and fresh
stamps. The mutually recursive statement and block theorems cover changes
to the stores, early return and failure in lockstep.

* `validate_sound` proves `TypedProgram src p` and equality of the two
  partial return observations. A successful validation alone may therefore
  still describe an undefined execution such as division by zero.
* `checkedElab` invokes the real `Elab.elab_file`, runs the driver's
  diagnostic checkpoint and requires validation **and** a successful
  observation. `checkedElab_sound` recovers witnesses to both successful
  stateful runs, the declarative typing and equal successful observations
  of the source and exact elaborated program.
* These theorems do not imply that Elab accepts a particular input or
  always produces well-typed trees. The production driver does not invoke
  this validator. They make no assertions about diagnostics beyond the
  checkpoint witness, complete C semantics, parsing or subsequent passes.

Built `LCC.Cparser.ElabBindings`, `ElabStmt`, `ElabStmtProof`, `ElabProof`
and `LCC`. `lake env lean tests/ElabProof.lean` passed 16 success cases,
12 rejection cases and a group of six deliberate corruptions of typed
output. The five `#print axioms` checks (statement, block, program,
validation and checked execution) each report exactly
`[propext, Classical.choice, Quot.sound]`. Next, prove a direct link
between the independent digit semantics and Elab's executable integer
scanner, then widen supported block and assignment syntax.

## 2026-12-14 • Direct integer scanner proof

`LCC.Cparser.ElabIntProof` proves a property of the unmodified executable
Elab itself, independently of translation validation.

* `parse_int_correct` relates the real scanner loop and overflow checks to
  positional digit accumulation in base 8, 10 or 16. For arbitrary case
  digits normalized to uppercase at scanner entry and any magnitude below
  2^64, it returns the correct signed 64-bit representation. The loop-step
  factorization is checked by definitional equality.
* `elab_int_constant_correct` and `elab_constant_correct` prove that every
  spelling accepted by the independent signed-int literal semantics produces
  exactly the expected int value, kind and original text in the real Elab
  monad. They cover uppercase normalization, absence of suffixes, octal and
  hexadecimal prefixes, suffix/type selection and no state effects.
* The theorem is one-way. It does not specify errors on malformed input,
  suffixes, non-int types or other Elab entry points.

Built `LCC.Cparser.ElabIntProof` and root. `lake env lean tests/ElabIntProof.lean`
passed for upper-bound and overflow cases in each radix, and three proofs
using the direct correctness results. All three axiom checks report exactly
`[propext, Classical.choice, Quot.sound]`. Next, support int compound
assignments and both forms of increment and decrement in effect statements.

## 2026-12-14 • Typed C effect statements

Added `CSemantics.lowerEffect` and `execCore`. Effect-only compound assignments
and pre/post increment and decrement lower to ordinary updates. The only
accepted destinations are simple nonvolatile signed-int variables, so copying
the destination has no effects. Value-producing increments remain unsupported.
The prior fragment's preservation theorem still builds. The Cabs side will
be extended in the next checkpoint. Explicit builds of CSemantics,
ElabStmtProof, ElabProof and root passed. `tests/CSemantics.lean` now passes
20 real-C cases including all ten compound operators and all four step
operators. Compatibility with the switch addition from 5efa096 was checked
separately without copying its code into this commit.

## 2026-12-14 • Effect statement preservation

`ElabEffects` checks the original compound assignment and increment or
decrement operators, stamp bindings and type annotations. `Update.lower`
proves that these correspond to a pair of typed simple assignments with
matching pure right-hand sides. `Assignment.preserve` then proves the store
transition using the expression theorem. The scope is discarded updates
to simple int variables only. Value-producing updates and aliasing
destinations remain unsupported.

Built ElabEffects, ElabStmt, ElabStmtProof, ElabProof and root. The six
axiom checks of `tests/ElabProof.lean` report the standard three. The
suite now passes 21 successes, 15 rejections and six corruptions of typed
output. Next, support comma-separated local declarations in source order
and verify their expansion to successive typed declarations.

## 2026-12-14 • Grouped local declarations

`evalDecl` interprets a source int declaration as a left-to-right fold
over declarators. `evalBlock_expand` proves that splitting these declarations
into singleton statements preserves source evaluation for every input store,
including initializer failures and early return. The complete-file theorem
uses this result to check Elab's expansion to multiple typed Sdecl nodes.
Empty groups and unsupported declarators still reject.

Built ElabStmt, ElabStmtProof, ElabProof and root. The 24 success and 17
rejection cases and six typed-output corruptions in `tests/ElabProof.lean`
passed. All seven axiom checks report the standard three. Next, connect
the transforms lane's structured switch semantics to Cabs validation.

## 2026-12-14 • Structured switch validation

Synced the typed switch semantics from the transforms lane at d0f65ec
(5ccbf71 contains the shared file only). `ElabSwitch` gives Cabs its own
label extraction, selection and execution. The validator checks all case
casts and closed int expressions, their separately stored signed values,
default and case uniqueness, and each nested arm statement. Unsupported
arm syntax rejects even in unreachable cases.

`TypedArm.linearize` relates both lists of operations. `ArmCode.select`
proves the matching/default selection result, and `ArmCode.run` preserves
fall-through, break, update effects and early returns. `TypedArm.preserve`
lifts these facts to a complete switch and is used by the existing
statement, program and checked Elab theorems. This fragment permits
stacked labels and blocks, assignment, pure effects, skip, break and
return. General labeled control flow, declarations, conditionals and
nested switches inside an arm are outside it.

Explicit builds of ElabSwitch, ElabSwitchProof, ElabStmt, ElabStmtProof,
ElabProof and root passed. `tests/ElabProof.lean` and the 21 new checks
in `tests/ElabSwitchProof.lean` passed, including wrong converted labels,
a wrong cast, duplicate labels, default precedence and signed cases.
All five new axiom checks report only the standard three. Next, support
lexically scoped nested local int declarations.

## 2026-12-14 • Lexically scoped local declarations

Cabs now evaluates an explicit stack of named source bindings. Initializers
see their declared name already bound but uninitialized. Exiting a block
pops the new source bindings and keeps any changes to older ones. The typed
tree continues to use its stamped store, including inaccessible old values.
`Bindings` relates every live source binding, even a shadowed one, to its
typed value. `MatchStore.close` and `MatchOutcome.close` establish that the
relation survives scope exit. The checker verifies distinct names within a
block and increasing stamps in declaration traversal order, including across
both branches of a conditional. Legal shadowing and grouped declarations
are supported at arbitrary block depth, except in switch arms. These
restrictions are conditions of acceptance, not assumptions on Elab.

Explicit builds of ElabBindings, ElabEffects, ElabSwitch, ElabSwitchProof,
ElabStmt, ElabStmtProof, ElabProof and root passed. ElabProof tests now pass
34 successful C files, 19 rejections and seven targeted corruptions, including
a reused stamp across disjoint scopes. The 21 switch regressions pass.
`MatchStore.close` and `MatchOutcome.close` need only `propext`. All other
printed axiom sets are the standard three. Next, prove the converse
characterization of validator acceptance for the declarative fragment.

## 2026-12-14 • Validator completeness

`LCC.Cparser.ElabComplete` proves that every declaratively typed expression,
update, initializer, switch arm, statement, block and complete file is
accepted by its checker. `validate_iff` identifies successful translation
validation exactly with `TypedProgram`. `checkedElab_iff` characterizes
successful checked execution by witnesses for Elab and its diagnostics,
declarative typing and a defined source observation, without an extra
target-value premise. These results concern the declared fragment only.
They do not prove the unvalidated Elab accepts all well-formed C programs.

The explicit module and root built. `tests/ElabComplete.lean` derives
validation of a concrete file solely from a typing derivation. All seven
axiom checks report the standard three. Next, relate the name and stamp
invariant directly to the real environment operations.

## 2026-12-14 • Direct environment and local introduction proofs

`ElabEnvProof` proves the lookup equations for the real `Env.add_ident`
tree-map implementation. Insertion shadows by spelling but preserves
nonidentical stamped identifiers, including those with the same spelling.
`LocalScope` relates these two lookup modes to the checker context.
`enter_auto_base` and `enter_auto_run` prove that actual automatic local
introduction without a same-scope name or typedef conflict has no linkage,
increments the gensym exactly once and otherwise preserves both states.
`LocalScope.enter` combines these facts at a fresh block, proving preservation
of the local scope relation, the new lookup, freshness and same-scope
redeclaration detection. It requires the relation for outer locals, bounded
visible identifier and typedef stamps and a sufficiently advanced gensym.
No claim about arbitrary Elab control paths establishing those premises is
made.

The explicit module and root built. `tests/ElabEnvProof.lean` exercises
three actual monadic runs with shadowing, stamp lookup and scope restoration.
All seven axiom checks report exactly the standard three. Next, strengthen
the direct scanner result to cover overflow and successful-result inversion.

## 2026-12-14 • Integer scanner inversion and overflow

`parse_int_exact` proves the precise unsigned 64-bit boundary for valid
digit strings in bases 8, 10 and 16, including overflow, after uppercase
normalization. `parse_int_sound` proves that every successful scan, even
without an input-validity premise, has a fitting positional-value witness.
`parse_int_iff` combines both directions for uppercase-normalized input.
This strengthens the original one-way scanner lemma. The higher-level
`elab_int_constant_correct` guarantee remains restricted to unsuffixed
signed-int inputs.

The explicit module and root built. `tests/ElabIntProof.lean` passed,
including two theorem-based boundary/error checks and six standard axiom
checks. Next, connect the direct literal and environment results to the
actual primary-expression elaborator.

## 2026-12-14 • Public expression elaboration equations

The Elab module now ends with proof-only equations for the two primary
expression cases of its private recursive implementation. The equations
discharge the source-derived fuel gate and expose no new runtime entry.
`ElabPrimaryProof.Primary.run` proves actual `Elab.elab_expr` execution,
unchanged states, acceptance and value agreement for every supported
literal and bound automatic signed-int variable. It assumes the previously
specified lexical environment relation. No translation-success or
validator-success premise is used. More complex expressions still rely on
the separate validator.

Explicit builds of Elab, ElabPrimaryProof, ElabComplete and root passed.
`tests/ElabPrimaryProof.lean` checks both primary cases and reports only
the standard three axioms on the four public theorems. Next, prove direct
compositional equations for recursive arithmetic expressions.

## 2026-12-14 • Recursive arithmetic elaboration

`ElabArithmeticProof.arithmetic` (namespace `LCC.Cparser.ElabProof`)
checks only the input syntax and lexical scope and computes a sufficient
recursion budget. `arithmetic_run` proves that every accepted expression
within the actual source-derived budget elaborates successfully with
unchanged state, diagnostics and environment, is accepted by the typed
expression checker, and preserves partial signed-int values in matching
stores. There is no target or validator-success premise. The budget counts
one step per primary, cast, conditional or unary node and conservatively
two per binary node on the longest path. A cost at most 128 suffices
independently of any source representation. No universal lower bound on
the length of Lean's generated textual representation has been proved.

The proof covers the whole `IntExpr` fragment. `IntExpr.arithmetic_some`
proves source coverage, `IntExpr.unique` proves uniqueness of the typed
tree, and `IntExpr.elaborates` identifies it with the real elaborator
result under the scope and budget conditions. The actual Elab module adds
only proof declarations for casts, specifiers, the private recursive
workers and the public fuel gate. No executable pass changed.

Elab, ElabArithmeticProof, ElabComplete and root built explicitly. The
nine files `tests/{CSemantics,ElabExprProof,ElabProof,ElabSwitchProof,
ElabComplete,ElabIntProof,ElabEnvProof,ElabPrimaryProof,
ElabArithmeticProof}.lean` passed. All 53 axiom checks report only
`propext`, `Classical.choice`, `Quot.sound` or a subset. The new file checks
accepted and rejected grammars and proves execution of a conditional
whose unselected branch divides by zero. Next, lift direct elaboration
to expression statements, returns and control flow.

## 2026-12-14 • Direct function-body elaboration

`ElabBodyProof` proves a direct result for statement and function-body
elaboration. `DirectStmt` and `DirectBody` classify the **source** only.
They include nested blocks, if with or without else, null statements,
discarded pure expressions and value returns. `DirectBody.run` proves
successful execution of the real `Elab.elab_funbody`, including its label
scan, new branch and block scopes, and context construction, followed by
validator acceptance and preservation of normal, return and undefined
outcomes. Both states remain unchanged. Signed int locals in the incoming
environment are permitted. Declarations, writes, switches and whole-file
execution still use translation validation.

The statement and body worker proofs at the end of Elab consume a bound
for statement recursion in addition to the per-expression bound. No
runtime code was changed. Elab, ElabArithmeticProof, ElabComplete,
ElabBodyProof and root built. All ten lane files passed including eight
new parser-to-body checks and a theorem-level nested-conditional example
in `tests/ElabBodyProof.lean`. All 63 axiom checks report only the three
standard axioms or a subset. Next, connect direct body correctness to
the function-definition wrapper, which handles main's implicit return
and the special static function-name declaration.

## 2026-12-14 • From main's C99 declarator to the raw buffer

`ElabMainProof` proves a direct execution theorem for the real
`Elab.elab_definition` for `int main(void)` with a `DirectBody` input. It
includes the declarator and empty-parameter conversion, the fresh global
and local bindings, hidden constant array, implicit return of zero, and
both emissions. The anonymous void parameter consumes a stamp. Hence the
emitted main stamp is the original counter plus one, and the array stamp
and final counter are the original plus three. The implementation runs
with debug callbacks either enabled or disabled. The top-level maps
must be empty, the initial builtin table cannot contain main, and the
input environment must be free of prior main and __func__ identifiers
and typedefs. Statement and expression fuel bounds remain explicit.

`Main.elaborate` proves the exact raw reverse-order prefix, and typing
and partial return-value agreement of the singleton main definition
after projecting out the array. It does not yet prove the actual Cleanup
projection or success of the final warning checks. Elab adds proof-only
worker equations and a checked declarator result. Elab, ElabBodyProof,
ElabMainProof and root built. All eleven regression files passed with 70
standard axiom checks. `tests/ElabMainProof.lean` checks a general symbolic
location example and six complete real parser, builtin, buffer and
post-Cleanup executions. Next, recover the exact result of successful
`elab_file` and prove array removal.

## 2026-12-14 • Direct file-level preservation

`ElabFileProof.Main.file_cleanup` recovers the actual cleaned result of
a successful `Elab.elab_file` call, including Elab's reset, single-definition
loop and final diagnostic passes. `ElabFileSound.Main.cleanup_exact`
computes the exact array removal and ordered debug event. Its proof
first shows that the admitted expressions and nested statements at
empty scope add no references. It uses the public structural Cleanup
collectors from the transforms lane at `b6e0c7b`. The local buffer sync
`b4c7450` includes only that version of Cleanup. Skip this sync when
integrating with the transforms branch.

`ElabDriverProof` proves freshness by kernel reduction on the actual
`Driver.FrontendHook.initialEnvironment`. The resulting
`LCC.Cparser.ElabProof.DirectProgram.elab_file_sound` needs only a
source derivation, the driver's initial builtin field, and successful
file execution. Its conclusions are the independent declarative typing
relation, automatic validator success and agreement on partial return
observations. There is no output-shape or validator-success premise. This
direct result covers a single `int main(void)` definition with the pure
body grammar and recursion bounds described above. An abort in the final
diagnostic checks is not ruled out. The broader checked result continues
to handle old-style main, locals, assignments and structured switches.

Built Cleanup, Elab, ElabMainProof, ElabFileProof, ElabFileSound,
ElabDriverProof and root. All twelve regression files passed. The six
new checks in `tests/ElabDriverProof.lean` bring the total to 76 axiom
checks, all standard. Two arbitrary-location corollaries establish
implicit and explicit returns from actual successful runs. Next, make
the source-only derivation and its budgets executable and prove the
criterion exact.

## 2026-12-14 • Executable source-only criterion

`ElabDirect.direct` (namespace `LCC.Cparser.ElabProof`) computes the
source derivation and checks both families of recursion budgets.
`direct_iff` proves exact agreement with `DirectProgram` and
`direct_elab_file_sound` uses this boolean as the only syntax premise
for file preservation. The checker does not run the elaborator or
inspect its output. Unsupported subtrees fail even on unreachable
branches. Evaluation of undefined expressions can still return no value.

Built ElabDirect and root. `tests/ElabDirect.lean` passed all ten
accepted-source tests and eight parser-successful negative cases.
Both a 140-statement list and a 140-unary expression exceed 128 steps
and pass with the actual larger budgets. The five axiom checks add up
to 81 across the thirteen lane files, all standard. Next, investigate
whether successful final diagnostics can be derived directly.

## 2026-12-14 • Unconditional success from the source criterion

The preceding diagnostic caveat is now discharged for `DirectProgram`.
`Checks.Silent` is a proof-only interface at the end of the existing
Checks module. It identifies statements for which the check visitors
only encounter unqualified integer expressions and no declarations.
The proof handles arbitrary callback traversal budgets, the attribute
registry and the actual disabled branchless diagnostic option.

`DirectProgram.elab_file` now proves successful elaboration with the
driver's builtin environment for every admitted source. The resulting
diagnostic action is exactly pure, so there is no requirement that the
incoming diagnostic buffer be empty. The theorem recovers the final
stamp counter, sole removal event, declarative typing, and equality of
partial return observations. `direct_run` exposes the same guarantee and
automatic validator acceptance from the source-only boolean. Neither
theorem depends on a successful run. `DirectProgram.checked_iff` proves
that, with zero prior errors, the validated entry point produces a value
if and only if that value is the source result. The direct grammar remains
smaller than the separately validated grammar.

Checks, Elab, ElabMainProof, ElabFileProof, ElabFileSound,
ElabDriverProof, ElabDirect and root built. All thirteen lane files
passed, with 87 standard axiom checks. The new symbolic-location,
arbitrary-debug-mode example obtains the return value directly from a
source file with no output premise. Next, investigate direct support
for automatic declarations and writes. The validator already handles
those forms.

## 2026-12-14 • Direct automatic declaration elaboration

`ElabLocalProof` covers actual `Elab.elab_definition` for a singleton
`int x;` or `int x = e;` in block scope. It proves scalar initializer
execution through the zipper and exception transformer, allocation and
the two insertions of the local name, preservation of the lexical scope
relation, and derivation of the existing declarative statement judgment.
The first insertion is visible during elaboration of the initializer.
Consequently self-reads bind to the new variable. A defined return value
is a separate condition, as in the broader validator. A shadowing
corollary proves the needed freshness checks from a bounded enclosing
environment and a new scope.

The proof concerns the local declaration entry point. The direct whole
file grammar still has pure computations, blocks, conditionals, and
returns only. Integrating declarations with the recursive block worker,
debug insertions, and possible unused-variable diagnostics remains open.

Elab, ElabLocalProof, ElabBodyProof, ElabDirect and root built. All
fourteen test files passed, with 97 standard axiom checks. The new
`tests/ElabLocalProof.lean` includes a symbolic self-reference theorem and
five monadic tests in a shadowing environment. The repository's
`tools/check-proof-boundary.sh --scan-only` passed for its default
157-module driver closure. The separate lane proofs were checked via
explicit builds and axiom queries. Next, handle ordered declaration
groups and the block-body worker.

## 2026-12-14 • Direct declaration groups

`ElabGroupProof` extends the local result through the actual left fold
and final reversal in `elab_decdef`. The direct grammar threads stamps
through the source names in order. A nonempty group with distinct
spellings may mix initialized and uninitialized declarators. Freshness
checks refer only to the current scope. `DirectGroup.nested` derives
freshness from a bounded outer environment, and proves monadic success,
one stamp per declarator, preservation of the lexical scope relation,
and semantic agreement by the independently proved declaration splitting
theorem. The direct whole-file grammar remains unchanged.

ElabLocalProof, ElabGroupProof and root built. Their two test files
passed with fourteen standard axiom checks. The group file includes
a symbolic counter and source-location example and three parsed C
groups, checking order, stamps and dependency between initializers.
Next, connect the actual block-body worker and its debug callbacks.
