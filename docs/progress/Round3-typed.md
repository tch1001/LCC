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
