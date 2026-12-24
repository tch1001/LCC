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

## 2026-12-24 · All integer types, side effects, goto and general switch

`ScalarSemantics` (`LCC.Cparser.CSemantics.Scalars`) is a second typed
semantics beside `Calls`. New are:

* Values of all integer types. Operators, conversions and truth values
  are those of `Cop` at the converted type.
* Side effects anywhere in an expression, with the comma operator.
  Unsequenced operands that conflict give no value (`apart`), so the left
  to right order of the evaluator is not observable.
* `goto` and labels at any depth, and switch bodies of any shape, through
  `resume`, which starts a statement at a target inside it. A variable
  lives while its block runs and survives a jump within the block.

`run` is structurally recursive. The budget bounds loop iterations, jumps
of an activation and call depth, but not nesting. `ScalarShape` is the
static fragment. It requires the types that `Ctyping` recomputes in C2C.

Proved, without premises on the program unless listed:

* `ScalarMono`: `run_mono`, `resume_mono`, `call_mono`, `runProgram_mono`,
  `Returns.unique`, `returns_iff`.
* `ScalarFlat`, `ScalarSame`, `ScalarTransform`: the normal form of a body
  does what the body does (`run_flat`, `resume_flat`) and equals it for
  trees without blocks (`flat_run`, `flat_resume`). `validate_run` carries
  a result between two units whose normal forms agree up to names.
* `ScalarDriverProof`: `transformWithDebug_scalars_run` (same budget),
  `transformWithDebug_scalars` (`Returns p r → Returns out.program r`),
  `transformWithDebug_scalars_shape` and `transformWithDebug_scalars_stages`.

The last group is checked translation validation with a proved checker, as
above. Premises: `transformWithDebug` succeeded, `checkScalarTransforms`
returned true, the unit from Elab has a defined result. Refused are `-g`
output, switches that `-funstructured-switch` turns into gotos, globals,
pointers, aggregates, floats, void functions and qualified types.

`tests/ScalarSemantics.lean`: 62 programs with the values that gcc's
executables print, 17 undefined ones, 9 outside the fragment.
`tests/ScalarDriverProof.lean`: 13 preserved, 4 checked with an undefined source, 5
refused, 14 refused mutants, 20 axiom reports with the standard three at
most. In both, unchanged 01-08, 16, 17, 32 and 34 are accepted with 42,
30, 83, 100, 83, 85, 82, 85, 34, 84, 71 and 72, as with gcc.

## 2026-12-24 · Prototypes and type soundness

`shape` now admits prototypes, so functions may be mutually recursive and
defined in any order. Every function is checked against the types of all
functions of the unit. A prototype must have the type of the definition,
or declare a function that the unit neither defines nor calls. Names and
stamps of functions differ from those of parameters and locals. The
rules for `runProgram` only changed in `mains`, which skips prototypes
(`mains_of_findMain`: nothing accepted before is lost).

`lowered p`: no function has a block or a declaration.
`transformWithDebug_scalars_lowered` gives it for the unit after the passes.

* `ScalarValues`: `Num v t`, an integer value in the range of its type.
  `cast_num`: a cast between integer types succeeds, in every memory.
  `binary_sound`, `unary_sound`: an operator on such values does not depend
  on memory or composites, and its result has the type from `Ctyping`.
* `ScalarTyping`: for trees without blocks that pass the check, values of
  expressions have the type of the node and stores keep the types of the
  variables (`expressions_typed`, `run_typed`, `resume_typed`,
  `runFun_typed`). `shape_typed`: if `shape p` and `lowered p`, every call
  that returns gives a value of the result type. This is type soundness,
  not progress: undefined operations and conflicts still have no value.

`tests/ScalarTyping.lean`: premises on driver output, 10 axiom reports.

Next: results of `Calls` carry over to `Scalars`, and finite derivations
for `Scalars`.

## 2026-12-24 · Objects in memory

`LCC.Cparser.CSemantics.Objects` is a third typed semantics. Its state is
CompCert's `Mem`, so pointers, arrays, structures, unions, globals, string
literals, function pointers, static objects, `float` and `double` have the
representation that the compiler gives them. Operators are those of `Cop`,
layouts those of `Ctypes`.

* An expression gives an item (a value or a place), a memory and a log of
  the bytes it read and wrote. Operands whose logs conflict have no value.
  A log keeps only accesses to objects that existed before the operand.
* Every local object has its block from the entry of the function. An
  object of an inner block has no permissions outside the lifetime of its
  block. A jump within a block keeps its objects.
* `image` lays out the definitions and string literals and runs the
  initializers as assignments. `runProgram n p N` runs the unique main.
  `N : Names` has the atoms of tags and fields.

Not covered: external calls (`printf`), volatile, `_Alignas`, bit-fields,
compound literals, `long double`, variadic definitions, and structures as
results of calls. The last ones have no value in CompCert C either.

Proved:

* `ObjectDriverProof`: `transformWithDebug_objects_run` (same budget),
  `transformWithDebug_objects` (`Returns p r → Returns out.program r`),
  `transformWithDebug_objects_stages`. Checked translation validation with
  a proved checker. Premises: `transformWithDebug` succeeded,
  `checkObjectTransforms` returned true, the unit from Elab has a defined
  result. The direction is forward only.
* `ObjectLocal`, `ObjectLocalRun`: a computation changes only what its log
  says, blocks made by it are dead at its end, and it does the same in
  each memory that agrees on the bytes it read (`eval_local`, `run_local`,
  `call_local`). For bodies without nested declarations, as after the
  passes. `ObjectMove`: a masked memory and the memory injection for it.
* `ObjectAtoms`, `ObjectAtomsRun`: `runProgram_atoms`: two choices of names
  that are injective on tags and on fields give the same result, at each
  budget and for each unit. `Distinct.default` is the injectivity of the
  default. No premise about the program.

Tests: `tests/ObjectSemantics.lean` runs the definition on 41 programs with
the values from gcc's executables (one of them, a register array, gcc cannot
compile) and on undefined ones. `tests/ObjectDriverProof.lean` has preserved,
refused and mutated units. `tests/ObjectLocal.lean` and
`tests/ObjectAtoms.lean` print axioms, the standard three at most. The
driver check accepts all stages of 70 of 83 preprocessed programs in
`tests/c`. It refuses 19, 21, 22, 51, 54, 62, 63, 65, 66, 72, 75, 76 and 80.
At budget 256 the check passes and the result is the same before and after
the passes for 01-10, 12, 13, 16-18, 20, 23-26, 29 and 31-35.
