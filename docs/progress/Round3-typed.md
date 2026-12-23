# Lane typed: units of int functions with direct calls

## 2026-12-24 · Interface

`LCC.Cparser.CallSemantics` (`LCC.Cparser.CSemantics.Calls`) gives the
partial evaluator, the program entry and the static fragment check.
`LCC.Cparser.CallBigstep` gives the finite derivations in the same
namespace. Both are additive. The equivalence of the two forms is not
proved at this checkpoint.

* Every rule takes the meaning of calls as a parameter
  (`Oracle := Nat → List Int32 → Option Int32`, by callee stamp).
  `call E (n+1) i vs` enters the function with stamp `i` in a fresh store
  and runs its body with budget `n` and oracle `call E n`.
* The same `run` serves the tree from Elab and the transformed tree.
* A missing value covers undefined behaviour, forms outside the fragment
  and an exhausted budget. A body that falls off its end gives no result.
  For main, Elab has appended `return 0`, so the typed rule needs no
  special case and C2C receives no main that can fall off.

`lake env lean --run tests/CallSemantics.lean tests/c/0[1234578]_*.c`
passed 20 guards on the real parser, elaborator and transformation driver.
Unchanged 01-05, 07 and 08 give 42, 30, 83, 100, 83, 82 and 85 before and
after the transformations, which is also what gcc's executables return.
These are tests and prove nothing about other programs.

Next: monotonicity, determinism, adequacy, agreement with ScopedLoops on
units with a single main, then the transformation driver.

## 2026-12-24 · Stability, adequacy and agreement with the loop semantics

* `CallFuel`: `run_mono`, `call_mono` and `runProgram_mono` (budget and
  call function may grow), `call_unique`, `Returns.unique`, `returns_iff`.
* `CallAdequacy`: `evaluates_iff`, `executes_iff`, `invokes_iff` and
  `derives_iff` identify finite derivations with success at some budget,
  and derivations are single-valued. No premises about the program.
* `CallConservative`: `runProgram_scoped` proves
  `Calls.runProgram n p = ScopedLoops.runProgram n p` at every budget,
  failures included, if the unique main passes the grammar with no
  function in scope. `run_pure` is the same fact for one statement.

These are semantic proofs. `tests/CallAdequacy.lean` prints 12 axiom
reports with at most propext, Classical.choice and Quot.sound.

## 2026-12-24 · Preservation through the C-to-C driver

`CallCode` is the symbolic form shared by both trees, now with calls and
switches. `CallSource.source_sim` carries a defined run of a body to its
tree, `CallTarget.target_realizes` carries the tree to the hoisted body.
`CallTransform` compares frames, bodies and the whole function list:

* `call_sim`: each call that returns before the passes returns the same
  int after them, recursion included, at one additive budget.
* `validate_bound`, `validate_returns`, `validate_derives` for units.

`CallDriverProof` applies this to the trace of the production action:
`transformWithDebug_calls_bound` (explicit budget),
`transformWithDebug_calls` (`Derives p r → Derives out.program r`) and
`transformWithDebug_calls_stages` (all five intermediate units).

This is a checked translation validation with a proved checker. Premises:
the run of `transformWithDebug` succeeded, `checkCallTransforms` returned
true, and the unit from Elab has a defined result. The check evaluates no
program. The passes are not proved to satisfy it on every input. The
direction is forward only: hoisting can define a read that the source
leaves undefined. `-g` output is refused, since Unblock adds calls.

`tests/CallDriverProof.lean`: 13 positive and negative frontend guards,
nine refused mutants, 13 axiom reports (standard three at most) and
unchanged 01-05, 07, 08 with 42, 30, 83, 100, 83, 82, 85, as with gcc.
A switch in a loop passes when its arms have the linear form (effects,
return, break). `lake build LCC` passed (2443 jobs).

Next: with lane elab, the typed side of goto (06), other integer types
(16, 17, 32), embedded assignment and comma (34), general switch bodies.
