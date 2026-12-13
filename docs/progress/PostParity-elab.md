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
