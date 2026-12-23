# Cabs semantics and validation of the elaborator

Two fragments are finished. Each has a semantics on the Cabs tree, a checker for the output of
the real `Elab`, and proofs that accepted pairs have the same observations. The first section
below describes the larger one.

| Fragment | Unchanged corpus programs | Typed side |
| --- | --- | --- |
| Integer units (`ElabScalar*`) | 01-08, 16, 17, 32, 34 | `CSemantics.Scalars` |
| Int functions with calls (`ElabFun*`) | 01-05, 07, 08 | `CSemantics.Calls` |

# Integer units

Namespace `LCC.Cparser.ElabProof.Scalars`. Modules `LCC/Cparser/ElabScalar*.lean`.

## Scope

A unit is a list of function definitions and prototypes over all integer types (`_Bool`, `char` to
`long long`, signed and unsigned). Functions can call each other, also before their definition if a
prototype is in scope. One definition is `int main(void)`, at any place in the unit.

Expressions: integer and simple character constants with suffixes, variables, all unary and binary
operators except `&`, `*` and `sizeof`, casts, `&&`, `||`, `?:`, comma, assignments, compound
assignments, `++` and `--` inside expressions, and calls. Statements: all of C, with declarations of
integer variables in blocks and `for`, `goto` in every direction, and `switch` with labels at any
depth. Not covered: globals, storage classes (except `extern` on prototypes, whose definitions the
typed side then rejects), qualifiers, `void` functions, enums, typedefs, pointers, arrays, structures
and floating point.

## Semantics (a definition, and proofs about it)

- `ElabScalarTypes`: types of constants and operators, conversions and promotions, written from the
  standard and not from `Elab`. Operators on values are CompCert's `Cop`.
- `ElabScalarSemantics`: names and objects are separate. Each declaration in the text of a function
  has its own object, numbered by its place. A block makes its objects indeterminate at entry and at
  exit, but a jump to a label of the same block keeps them. `resume` runs a statement from a label
  inside it. The budget bounds loop tests, jumps and the depth of calls.
- Order of evaluation: an expression has a value only if no two unsequenced operands conflict
  (`apart`). The test is on the syntax, so a conflict in an operand that would be skipped also
  counts. For accepted expressions the order does not matter, which lane c2c proves for `Csem`.
- `ElabScalarMonotone`: a value stays with a larger budget (`evalProgram_mono`), so
  `Returns src v := ∃ n, evalProgram n src = some v` gives at most one value (`Returns.unique`).
- `sourceUnit` also checks rules of C that the evaluator does not need: distinct names and labels,
  existing goto targets, places of `break`, `continue`, `case`, equal types of repeated declarations.
  It does not detect two equal `case` constants in one switch. The first one is taken.

## Validation (a checked translation validation, with a proof about the checker)

- `ElabScalarCheck.validate src p` compares the Cabs unit with the typed program of the real `Elab`.
  All types and conversions are recomputed. Unreferenced prototypes, which `Elab` drops, may be missing.
- `ElabScalarProof.validate_sound`: if it accepts, then `TypedProgram src p` holds and
  `evalProgram n src = Scalars.runProgram n p` for every `n`, so undefined behaviour and exhaustion
  correspond as well. `validate_returns_iff` is the same for `Returns`.
- `ElabScalarComplete.validate_iff`: acceptance is equivalent to the typing relation.

As for the first fragment, nothing is claimed when `validate` rejects or `Elab` fails.

## Driver side

`LCC/Driver/Integration/SourceLanguage.lean` and `SourceInput.lean`, namespace `LCC.Integration.Source`.
They are generic in a `Language` (two evaluators and a sound checker), of which `scalars` is an instance.
`Returns L env name source r` is the meaning of raw source text, computed by `observe` (`observe_iff`,
`Returns.unique`). `read` checks the canonical tree and the tree of the captured compiler run against the
same typed program. `Input.typed` and `Input.typed_iff` give the premises of the later stages.

## Tests

- `tests/ElabScalarProof.lean`: the 12 unchanged files and 10 small programs through the real elaborator,
  with typed's `shape`, agreement at eight budgets, and a relocated copy. All values are those of gcc.
  13 undefined programs without a value, 16 invalid units, 20 altered programs checked in both
  directions, 10 changes made in the typed tree.
- `tests/ElabScalarMonotone.lean`: axiom reports and exact budgets of small programs.
- `tests/integration/SourceInput.lean`: the 12 files as marked transcripts through `read` with the real
  compiler front end, six rejections.

Every axiom report shows `propext`, `Classical.choice` and `Quot.sound` only.

# Int functions with calls

Namespace `LCC.Cparser.ElabProof.Functions`. Modules `LCC/Cparser/ElabFun*.lean`.
Nothing in the round 2 checkers or theorems changes.

## Scope of the fragment

A unit is a list of definitions `int f(int x, ...) { ... }` or `int f(void) { ... }` followed by
`int main(void)` as the last definition. There are no storage classes, `inline`, attributes,
prototypes, old-style parameters, variable arguments or globals. Function names are distinct,
none is `main`, and parameter names are distinct (`sourceUnit`).

Statements are those of round 2 plus `switch` anywhere: blocks, `if`, the three loops, `break`,
`continue`, `return e`, expression statements and `int` declarations. The body of a `switch` has
the round 2 form: labels, blocks, expression statements, `break` and `return`, with no loops,
`if`, declarations or `continue` inside it. Expressions are the round 2 int expressions plus
direct calls of an earlier function or the enclosing one. Assignments are statements only.

## Semantics (a definition, and proofs about it)

- `ElabFunExec`: inductive rules on the original Cabs tree (`Eval`, `Invoke`, `Exec`, ...,
  `Terminates`), without a budget. A callee starts from its parameters only, runs in the scope of
  its own definition, and must return a value. A local variable hides a function of its name.
- `ElabFunSemantics`: the evaluator `evalProgram`. The budget has the same discipline as `typed`'s
  `CSemantics.Calls.runProgram`: calls are fixed within an activation, and each call lowers it by one.
- `ElabFunMonotone`, `ElabFunGroups`, `ElabFunAdequacy`: `evalProgram_mono`,
  `terminates_iff : Terminates src v ↔ ∃ n, evalProgram n src = some v`, `exec_iff`, `invoke_iff`,
  `Terminates.unique`.
- `ElabFunConservative`: for a unit with main alone, a value here is the round 2 value at the same
  budget (`evalProgram_main`). The converse is not claimed. The round 2 evaluator ignores an
  assignment to an undeclared name, and here it has no value. Both checkers reject such programs.

Order of evaluation: the rules fix none. The evaluator goes from left to right, which is no
restriction because no expression changes a variable. The proof for the nondeterministic `Csem`
belongs to lane c2c.

## Validation (a checked translation validation, with a proof about the checker)

- `ElabFunCheck.validate src p` compares Cabs with the typed program of the real `Elab`:
  names against stamps, literals, operators, conversions, scopes, parameters, callee, arity, all
  functions and all branches, called or not.
- `ElabFunProof.validate_sound`: if it accepts, `TypedProgram src p` holds and
  `evalProgram n src = Calls.runProgram n p` for every `n`, exhaustion and undefinedness included.
  `validate_terminates_iff` and `validate_eventually_iff` give both directions for `Terminates`.
  `validate_transport` relates two source trees that differ in locations.
- `ElabFunComplete.validate_iff`: acceptance is equivalent to the typing relation.
  `checkedElab_iff` and `checkedElab_terminates_iff` characterize the wrapper that runs the real
  elaborator and its diagnostics.

The theorems hold for checked results. There is no theorem that `Elab` succeeds on every
well-formed unit, and none about programs that `validate` rejects.

## Driver side

`LCC/Driver/Integration/UnitLanguage.lean` and `UnitInput.lean`, namespace `LCC.Integration.UnitSource`:

- `Returns env name source r` is the meaning of raw source text: a preprocessing derivation, a
  derivation of the full grammar and `Terminates` on the resulting tree. `observe` computes it,
  with `observe_iff` and `Returns.unique`. `Returns.compatible`: it agrees with the round 2
  `LoopSource.Returns` where both hold.
- `read` checks the canonical tree and the tree of the captured compiler run against the same
  typed program. `Input.typed` gives `Calls.runProgram fuel c.typed = some r`, and `Input.typed_iff`
  relates every value of the typed program to `Returns`. Later stages add their own checks.

## Undefined behaviour

Division by zero, `INT_MIN / -1`, bad shift counts, reads without a value, a body that ends without
a return, wrong argument counts and endless recursion have no value on either side. A discarded
call of a function that ends without a return is defined in C. It also has no value here, so the
fragment rejects it. Signed overflow wraps, as in CompCert.

## Tests

`COMPCERT_ROOT` and the other variables are not needed for these. Each runs with
`lean-job lake env lean tests/<file>`.

- `tests/ElabFunSemantics.lean`: unchanged 01-05, 07, 08 give 42, 30, 83, 100, 83, 82, 85, which are
  the results of native runs.
- `tests/ElabFunAdequacy.lean`, `tests/ElabFunConservative.lean`: axiom reports.
- `tests/ElabFunProof.lean`: the same seven files through the real elaborator with agreement at ten
  budgets, and a relocated copy of each; six more programs (shadowing, activations, nested calls,
  switch) whose values were compared with gcc; ten undefined programs without a value; sixteen
  invalid units; thirteen altered programs (callee, swapped arguments, dead branch, uncalled
  function, missing return, ...), checked in both directions; ten changes made in the typed tree.
- `tests/integration/UnitInput.lean`: seven marked transcripts accepted through `read` with the
  real compiler front end, six rejected (altered transcripts and sources).

Every axiom report shows `propext`, `Classical.choice` and `Quot.sound` only.
