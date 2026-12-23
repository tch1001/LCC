# Cabs functions and their elaboration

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
