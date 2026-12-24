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
literals, function pointers, static objects, bit-fields, `float` and
`double` have the representation that the compiler gives them. Operators
are those of `Cop`, layouts those of `Ctypes`.

* An expression gives an item (a value, a place or a bit-field), a memory
  and a log of the bytes it read and wrote and of the events. Operands
  whose logs conflict have no value. A pointer that is compared, tested or
  used in arithmetic leaves a read of the header of its block in the log.
* Every local object has its block from the entry of the function. An
  object of an inner block has no permissions outside the lifetime of its
  block. A jump within a block keeps its objects.
* `image` lays out the definitions and string literals and runs the
  initializers as assignments. Of several definitions of one global the
  one stays that `cleanupGlobals` keeps.
* External functions are a parameter, `X : Model`. A run gives the result
  and the trace of events: `runLinked X n p N : Option (Int32 × Trace)`,
  `Behaves X p t r N := ∃ n, runLinked X n p N = some (r, t)`.
  `N : Names` has the atoms of tags and fields.

`Objects.Temp` is the semantics for units as Elab gives them. A call with a
structure result and a compound literal make an object without a name.
`Temp.Behaves` is the behaviour of such a unit. The unit after the driver
has neither, so its behaviour is `Objects.Behaves`.

### Preservation through the driver

`ObjectTempDriver.lean`, for a run of `transformWithDebug` with the result
`out`, if `checkResultTransforms flags initial es p ds N late` is true:

* `transformWithDebug_results_linked`, `transformWithDebug_results_behaves`:
  `Temp.Behaves X p t r N → Objects.Behaves X out.program t r N`, for
  `late = false` and `X.Natural`.
* `transformWithDebug_results_local`, `…_local_behaves`: the same for any
  `late`, if also `X.Local calm` for some `calm`. With `late` the check
  accepts `a[i] = f()` and `*p = f()` for structures. The driver finds the
  place after the call.
* `transformWithDebug_results_exact`: under the same premises the unit after
  the driver has this one behaviour and no other.
* `ObjectDriverProof.lean` has the same for units without structure results
  and literals (`transformWithDebug_objects_*`), with all five
  intermediate units (`…_stages`, `…_linked_stages`).

This is checked translation validation with a proved checker, not a proof
that every input passes. Premises: the driver succeeded, the check returned
true, the source has a defined result (a run that ends). The direction is
forward. `Behaves.unique` gives at most one behaviour per unit and model.
Nothing is said about runs that do not end.

`Model.Natural` (related memories give related results, as CompCert's
`external_call_mem_inject`) and `Model.Local` (the log has all that a call
depends on) are proved for all models in the tree:

* `Library.natural`, `Library.local`: any library of functions that read
  memory and answer with a value and an event (`Console`: `printf`,
  `puts`, `putchar`, …).
* `Library.math`: `fabs`, `fabsf`, `sqrt`, `sqrtf`, which are exact.
  `sqrt` of a negative number has no value. `exact_builtin` identifies them
  with the builtins of CompCert.
* `heap X`: `malloc` and `free` with the steps of `EF_malloc`, `EF_free`
  (`heap_malloc`, `heap_free`, `heap_natural`, `heap_local`). `allocator X`
  has only `malloc`.

### Locality and names

* `run_local`, `runFun_local`, `callWith_local`: a computation changes only
  what its log says, and it does the same in each memory that agrees on the
  bytes in its log. `Calm` says whether old blocks keep their permissions
  and new ones are dead, which `free` and `malloc` do not respect. For
  bodies without nested declarations, as after the passes.
* `eval_later`: an expression that only reads has the same value after a
  call without a conflict, also if the call allocates and frees.
* `runLinked_atoms`, `Behaves.atoms`, `Temp.runLinked_atoms`,
  `Temp.Behaves.atoms`: two injective choices of names give the same
  result, at each budget and for each unit. No premise about the program.

### What has no value or is refused

* As in CompCert C: `va_arg`, calls with more arguments than the definition
  has parameters, a function without prototype whose call does not match,
  `exit` (an external call has to return), `main` with parameters, reads of
  `stderr`, the first store into a bit-field of a fresh local structure.
* Stricter than C: two calls in one expression that both write the same
  global (`calls++` in both) count as a conflict. All bit-fields of one
  carrier count as the same bytes. A literal lives only until the next
  jump, and in a controlling expression until the test is over.
* Not modelled: `volatile` globals (their values come from the world),
  wide strings, `long double`.
* Refused by the check: units with such globals or with variadic
  definitions, `packed`, pragmas, an alignment on a typedef name
  (`_Alignas(16) t x;`), compound literals in initializers of
  static objects, `struct S s = (struct S){…}` whose values read through
  pointers, `-g` output, and what `-funstructured-switch` turns into jumps.

The refusal of such an initializer is not only for the proof. In

```c
struct S { int a, b; };
int main(void)
{
  struct S *p = 0; int n = 0;
back:;
  struct S s = (struct S){ .a = n + 1, .b = p ? p->a : 0 };
  p = &s;
  if (n++ == 0) goto back;
  return s.b * 10 + s.a;
}
```

the literal is an object of its own, so in `Temp.Behaves` (and as I read
the C standard) the second `.b` reads the old `s.a` and the result is 12.
gcc, clang and CompCert write into `s` directly and return 22.

### Tests

All of these compare with the exit status and the output of gcc's
executables (Csmith: the checksum). They prove nothing about other programs.

| Programs | Check accepts | Same value | No value | Stopped |
|---|---|---|---|---|
| `tests/c` (83, with glibc headers) | 73 | 55 | 21 | 7 |
| CompCert's `test/regression`, `test/c` (92 that link) | 81 | 42 | 47 | 3 |
| Csmith, no bit-fields (286) | 286 (11 only with `late`) | 284 | 0 | 2 |
| Csmith, bit-fields (53) | 53 | 38 | 14 | 1 |
| random units with structures (400) | 400 | 140 of 140 run | 0 | 0 |
| GCC torture tests (896) | not counted | 660 | 232 | 3 |
| the same with `__builtin_abort` … as functions (333) | not counted | 213 | 115 | 5 |

No program has a wrong value. For the torture tests `exit(0)` returned, in
this experiment only. One of the 896 is not UTF-8. The programs without a
value have one of the reasons above, use other library functions, or read
an uninitialized object. The Csmith programs and torture tests are not in
the repository.

Files: `tests/Object*.lean` print axioms (the standard three at most) and
have guards for preserved, refused, mutated and undefined units.
`tests/ObjectHeap.lean` has `results_late_behaves`, the driver theorem for
`heap Console.model`. `tests/object-programs.sh` runs the comparison with the
executables of CompCert for `tests/c` or for the given files (`JOBS` at a
time, each `LIMIT` seconds; the table has 400). It fails if a value differs.

Commands: `lake build LCC` (2498 jobs, passed), `lake env lean tests/X.lean`
for `ObjectSemantics`, `ObjectDriverProof`, `ObjectLink`, `ObjectLocal`,
`ObjectAtoms`, `ObjectTemp`, `ObjectBits`, `ObjectBuiltin`, `ObjectHeap`.

### Next

1. Two calls that only add to the same counter (corpus 37, 60, 69). The log
   needs an access that commutes with itself, and lane c2c needs the same in
   its proof about evaluation orders.
2. `volatile` globals: the model has to give the value of each load. The
   semantics of Asm has the same events, so all lanes are affected.
3. Runs that do not end: `none` is now both a stuck run and a budget that is
   too small.
