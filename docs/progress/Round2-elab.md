# Cabs loop semantics and Elab validation

## 2026-12-14 • Independent bounded source evaluator

`LCC.Cparser.ElabLoopSemantics` evaluates the existing Cabs syntax with
the earlier source-name stack, integer expression and assignment semantics.
It adds structured while, do/while and for statements. Break and continue
are consumed by the nearest enclosing loop. The increment follows continue
in a for loop. A return bypasses the increment and test. Declaration groups
are expanded in source order. For-declarations have a fresh block scope.
Sibling statements share one depth budget. A failed expression, unsupported
path or exhausted budget cannot supply a termination result.

Built TypedLoopSemantics, ElabLoopSemantics and root. The typed semantics
is a local dependency sync of transforms `f7ffeea`. Skip sync-only commit
`c2be141` when integrating that branch. `tests/ElabLoopSemantics.lean`
passed twelve guards, two standard axiom queries and both unchanged files.
With fuel 128, 03_if_while.c returned 83 and 04_for_break_continue.c
returned 100. With fuel 4 both returned no observation. Next, validate
the full Cabs and typed trees and prove agreement at every fuel.

## 2026-12-14 • Structured translation validator

`ElabLoopCheck` adds a declarative relation and proof-producing checker for
full Cabs and post-Elab typed main functions. It covers integer expressions
and effects, declarations and lexical scopes, both forms of if, while,
do/while, and for with any of its expressions omitted, an expression
initializer or a declaration group. The checker inspects unexecuted
branches too. Iterated bodies cannot redeclare locals, since the typed
evaluator requires a fresh stamp for each declaration. Declaration groups
and for declarations outside iterated bodies are supported.

ElabLoopCheck and root built. `tests/ElabLoopCheck.lean` passed ten
positive cases, seven negative or altered translations and the actual
parser, elaborator and diagnostic checkpoint on unchanged 03 and 04.
Both accepted translations agree across eight test budgets. The
`validate_typed` axiom report is standard. Next, prove monotonicity and
finite-fuel semantic equivalence for every accepted translation.

## 2026-12-14 • Monotonicity and uniqueness

`ElabLoopMonotone` proves successful statement, block and program results
persist at every larger budget. `evalProgram_unique` proves agreement
between arbitrary successful budgets on the same source, independently
of validation. The module and root built. Four standard axiom checks and
a corollary ordering failed and successful budgets passed in
`tests/ElabLoopMonotone.lean`. Next, carry stores across typed loop exits.

## 2026-12-14 • Preservation through loop back edges

`ElabLoopFlow` relates each exit to its typed counterpart. The store
relation tracks source names against typed stamps, restoring only the
source stack on scope exit. `ElabLoopStmtProof` proves agreement across
every checked statement and block at the same budget. It accounts for
failed evaluations, reinstates the induction hypothesis after a loop
iteration, and permits abrupt exits only in a loop body. Both modules
and root built. Seven standard or weaker axiom reports and an uncaught
continue exclusion corollary passed in `tests/ElabLoopStmtProof.lean`.
Next, lift the result to full programs and the validator.

## 2026-12-14 • Whole-program agreement

`ElabLoopProof` proves `validate_sound` for all Cabs and typed trees.
Validation yields declarative typing and equality of source and
pre-hoisting typed observations at every budget. This includes falling off
the end of main and the elaborator's explicit zero continuation.
`validate_transport` and `validate_unique` transfer observations between
two source trees independently checked against the same typed result.
`checkedElab_sound` recovers the actual Elab run, successful diagnostic
checkpoint, typing and matching successful source and typed evaluations.
The proof applies to checked results only. The full elaborator and
diagnostics have no unconditional correctness claim here.

Built ElabLoopProof and root. `tests/ElabLoopProof.lean` passed six
standard axiom reports, nine guards covering abrupt exits, exhaustion
and invalid expressions, and real parse and checked elaboration of
unchanged 01 through 04. Their results were 42, 30, 83 and 100,
respectively. Each translation also validated against an independently
parsed copy with different locations. A budget of one failed on all four.
Next, prove completeness relative to the typed relation.

## 2026-12-14 • Relative completeness

`ElabLoopComplete.validate_iff` (namespace `ElabProof.Loops`) identifies
validator acceptance exactly with a typing derivation. `checkedElab_iff`
characterizes acceptance of the real elaborator wrapper by the Elab and
diagnostics runs, that derivation and a successful source observation.
`checkedElab_mono` shows unchanged acceptance at any larger budget.
These results do not assert that every valid C program has a derivation.
The supported fragment excludes function calls, jumps outside structured
loops, declarations on repeated entries, switches, pointers and non-int
values. The earlier non-loop checker remains available separately.

Built ElabLoopComplete and root. `tests/ElabLoopComplete.lean` passed
seven standard axiom reports and two corollaries concerning rejections
and determinism. Next, give the bounded semantics a fuel-independent
big-step characterization for the structured source fragment.

## 2026-12-14 • Unbounded semantics on original syntax

`ElabLoopExec` introduces inductive execution rules for the original
Cabs tree, including direct for declarations. They use the signed-int
expression, update, declaration and switch primitives and have no fuel
parameter. The validator grammar remains unchanged and still excludes
switches. `ElabLoopGroups` proves splitting groups preserves every
bounded execution and derives a direct rule for evaluating a for
declaration, eliminating the evaluator's internal block construction.
Both modules and root built. `tests/ElabLoopExec.lean` passed three
standard axiom queries and two derivation examples. Next, prove that
every derivation is realized at a finite budget, then the converse.

## 2026-12-14 • Adequacy and determinism

`ElabLoopRealize` constructs a sufficient depth for every inductive
derivation. `ElabLoopAdequacy` recovers an inductive derivation from every
successful bounded execution. The two agree exactly on statements, raw
blocks and programs. The proof of determinism uses monotonicity at the
maximum of two witness budgets and requires no Elab assumption.
Both modules and root built. `tests/ElabLoopAdequacy.lean` passed nine
standard axiom queries and examples proving that an unconditional
continue in an infinite for loop admits no terminating derivation and
that an empty main returns zero. Next, connect the unbounded relation
to real checked Elab results and pre-hoisting typed execution.

## 2026-12-14 • Translation of unbounded observations

`ElabLoopTermination` proves a terminating source corresponds to a typed
result at one budget, equivalently at every sufficiently large budget.
A successful typed statement execution recovers a source derivation.
Two independently validated source trees share every terminating value.
The theorem `checkedElab_terminates_iff` characterizes existence of a
successful checked run entirely by the two real compiler calls, declarative
typing and a Cabs derivation. No conclusion about divergence follows from
an exhausted budget. The module and root built. Six standard axiom queries
and two corollaries passed in `tests/ElabLoopTermination.lean`. Next,
address repeated block-local declarations using the separate typed
lifetime semantics. Preserve the current API.

## 2026-12-14 • Repeated local declarations

`ElabScopedCheck` adds a distinct checker with a scoped typing relation.
The same name can shadow an outer binding. Redeclaration in a single block
is excluded. Declarations are permitted as block items, including inside
loop bodies, and extend only the remaining siblings. `ElabScopedFlow`
proves that the original source stack and typed store correspond after
exiting any executed prefix of a block. This handles abrupt exits before
later declarations as well as shadowed writes. The checker uses active
stamp freshness. Full-function uniqueness is a separate downstream check.

The six exact typed dependency files in `11dfe12` come from transforms
`1d04823`. All six, both new modules and root built.
`tests/ElabScopedCheck.lean` passed four standard axiom reports, eight
scoped program comparisons and three rejected alterations, including
unreachable code and a change to the destination of an update. The second
entry of a body did not inherit a previously initialized local's value.
Next, lift restoration to every scoped execution.

## 2026-12-14 • Scoped statement and program agreement

`ElabScopedStmtProof` and `ElabScopedProof` prove equivalent observations
at all budgets for the repeated-local validator. The statement induction
keeps the block's entrance store separate from the environment after each
declaration. It restores the entrance bindings on all exits. The final
program theorem includes the implicit return continuation, source tree
transport and the actual diagnostic checkpoint. The target is
`CSemantics.ScopedLoops.runProgram`, with scoped stamp removal on exit.
The original `Loops.validate` remains unchanged.

Both modules and root built. `tests/ElabScopedProof.lean` passed nine
standard axiom queries and ran unchanged 01–04 plus a nested loop with
shadowing, a declaration after a conditional continue, and writes to an
outer accumulator. Agreement held at ten budgets each. Next, establish
relative completeness and connect to the scoped transforms theorem.

## 2026-12-14 • Scoped relative completeness

`ElabScopedComplete` proves declarative and executable validation coincide,
including detection of declaration items. It also proves equality between
typed observations at every depth when both validators accept the same
translation. The checked Elab characterization uses the original
inductive source execution. The module and root built. Seven standard
axiom reports and a budget extension corollary passed. Next, compose
with scoped C-to-C validation and test the joint theorem.
