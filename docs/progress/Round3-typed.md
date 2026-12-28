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

### Next (as of 24 December; see the round 3 section below)

1. Two calls that only add to the same counter (corpus 37, 60, 69). The log
   needs an access that commutes with itself, and lane c2c needs the same in
   its proof about evaluation orders.
2. `volatile` globals: the model has to give the value of each load. The
   semantics of Asm has the same events, so all lanes are affected.
3. Runs that do not end: `none` is now both a stuck run and a budget that is
   too small.

## 2026-12-29 · Round 3: statements that count (`x++;`), updates in the logs

Commits on `round3/typed`: 45fd79e (semantics and the simulations), bc2a7d8
(locality), 4d26d03 (the same facts for bytes). Root build: 2500 jobs, passed.

### What changed in the semantics

A log entry has a fourth kind, `Touch.update`: the range is read and written
by one step that adds a number. `Access.clash` lets two updates of the same
range `b lo hi` pass; an update clashes with every other access that overlaps
it, and with an update of another range that overlaps it.

An update comes from one place only. `run` evaluates an expression statement
with `discard`. If the expression `counts` (`++x`, `--x`, `x++`, `x--` where
`x` is a plain variable of type `int` or `long`, signed or unsigned, not
volatile), the two entries `read`, `pending` of the variable become one
`update` (`fuse`). The value and the memory are those of the old rule.
Everywhere else (`for` clauses, initializers, operands, `x += 1`, a member, an
element, `*p`) nothing changed, and `declare` refuses a counting step in an
initializer so that the hoisted statement cannot get an update that the
source did not have.

So `f() + f()` where `f` does `g++;` as a statement has a value. `f() - f()`
with `return ++g;` has none, as before: the `++g` there is an operand of
`return`, its log is read + write, and the two calls clash. That is the
intended line: the first program has one result in every order, the second
has two.

### What is proved (semantic proofs, no validation involved)

* `value_counts`, `counts_log`, `count_iff` (`LCC/Cparser/ObjectCount.lean`):
  the closed form of a counting statement. It loads the variable, the loaded
  value is an integer, it stores the integer plus or minus one, and the log
  is `[.bytes .update b 0 size]`.
* The simulations of 45fd79e: `discard_sim` (`ObjectSim.lean:875`),
  `Temp.discard_simT` (`ObjectTempSim.lean:515`), and with them the driver
  theorems keep their statements: `Temp.validate_runLinked`,
  `transformWithDebug_results_exact`. A unit with counting statements that
  the check accepts has, after the driver, the behaviour of the source and
  no other.
* Locality with updates (bc2a7d8, `ObjectLocal.lean`). `After` has nine
  clauses; the first six are the old ones. New: (7) accesses that were in the
  log stay in it (`Free L → Free X`); (8) a run from a memory in which
  integers are moved by some amounts, in ranges that the log only updates or
  does not touch, gives the same result and the same log, and leaves them
  moved by the same amounts (`Near`); (9) a range of an old block that the
  log leaves free is either an integer before and a stored integer after the
  run (`Counted`), or unchanged and not written (`Still`).
  `eval_local`, `evalArgs_local`, `run_local`, `resume_local`,
  `runFun_local` (`ObjectLocalRun.lean:447`), `call_local` (`:592`),
  `callWith_local` (`ObjectModel.lean:313`) have their old statements with
  the nine clauses. The counting statement: `count_local`
  (`ObjectCount.lean:305`), `drop_local` (`:454`).
  Accessors: `After.updated` (`ObjectLocal.lean:985`), `After.near` (`:994`).
  Logs: `apart_free`, `apart_writes`, `Access.clash_comm`.
* The same in bytes (4d26d03, `ObjectUpdate.lean`): `After.shifted` — a run
  whose log only updates a range, started from a memory that differs only in
  the integer of that range (moved by `d`), has the same result and log, and
  its memory differs from the first run's only in that range, where the
  integer is again moved by `d`. `Mem.Near.one`, `Mem.Holds.put`,
  `Mem.Holds.concrete`, `Mem.Stored.bytes`, `Mem.Counted.adds`.

Premises, in plain words:

* `After.updated`: the computation is local; the log has an update of the
  range and no other access that clashes with it; the block existed before
  the run; the range is not empty.
* `After.shifted`: the same, and before the run the range has the bytes of
  an integer; the other memory has the same blocks and permissions and the
  same contents outside of the range.
* `Model.Local` (a premise of every theorem about a library model) is
  `∀ name sg vs, Local (X name sg vs) calm`, so it is **stronger** than in
  round 2: a model must satisfy the three new clauses. For a model whose
  logs have no update they follow from the old six (`After.of_plain`); the
  models of the repository (`Library.local`, `Heap.malloc_local`,
  `Heap.free_local`) are proved that way.
* All theorems about the driver have the premises they had (the check
  accepts; the model is local and honest).

### Limits and what is false

* Only expression statements on plain variables of `int` or `long`.
* `Holds` is about the value that `Mem.load` gives, not about bytes. Eight
  fragments of a `Vlong` load as that `long` (`decode_val`, `Mint64`), so a
  counted range need not have the bytes of an integer before the run. No
  store of the semantics writes such fragments, but `Local` speaks of every
  memory and there is no theorem that the memories of a run are free of
  them. Lane c2c stated its two facts about calls with `proj_bytes`; in that
  form they are false for such a memory (board, 29 December). Way out that I
  propose and have not done: `discard` does not fuse when the bytes before
  are not `Byte`s; the solidity of the range then has to pass through
  `discard_sim` and `Temp.discard_simT`.
* The example in `tests/ObjectLocal.lean` (two operands without a new block
  and without a conflict can change places) has a new premise: one of the
  two logs has no update. Without it the round 2 statement is false: two
  calls that both do `g++;` have logs without a conflict, and the second one
  leaves another number in `g` when it runs first. The memories then differ
  in `g` by the amount of the first call, which is what clause 8 says.
* `discard_local` and `After.fused` of an earlier state of this branch are
  gone for the same reason: the *value* of `x++` is not the same in a moved
  memory. Only the statement, which drops the value, is local.
* The proof that an expression has the same result in every evaluation
  order is lane c2c's (`Den`, `Reach.both`). It did not build against
  45fd79e (`apart` no longer gives disjoint writes). This lane gives the
  clauses above for it; the order theorem with slots joined to the typed
  semantics is not done in either lane as of this note.

### The three target programs

Run with `tests/object-programs.sh` (LIMIT 300) at 45fd79e:

* `37_binarytrees`: the check accepts; the run was stopped after 300 s.
  The cause is the runner, not a conflict: `Mem.retire` (called at every
  function return) maps over the whole contents of the memory, so a run
  costs calls × memory. A copy with depths 4 and 2 instead of the program's
  (not in the repository; the test programs are unchanged) gives 81 in
  3.2 s, the exit status and output of `ccomp`'s executable.
* `60_recursion`: no value. `memo_fib(n-1) + memo_fib(n-2)` reads and
  writes the same table in both calls; that is a conflict of the logs that
  no update can remove, and both orders do give the same number only
  because of what the table means.
* `69_side_effect_lvalues`: no value, rightly: CompCert C has two
  behaviours for it (traces `0 4` and `4 0`, from the two orders).

### Volatile objects with static storage, variadic definitions (goal 2)

Read off the Coq sources of CompCert 3.17; no typed semantics was added.

* Volatile (tests/c 61, 63, 80). A load from a volatile global is
  `deref_loc_volatile` (`cfrontend/Csem.v:65`), which is `volatile_load_vol`
  (`common/Events.v:559`): the trace gets `Event_vload chunk id ofs ev` and
  the value is **any** `ev` of the right type. A store is
  `assign_loc_volatile` (`Csem.v:98`) with `Event_vstore`. So CompCert C
  gives these programs one behaviour for every sequence of answers, each
  with these events in its trace, and not one value. The numbers that the
  three programs print are those of a world in which a load returns the last
  store; `ccomp -interp` uses that world (`driver/Interp.ml:566`,
  `world_program`), the semantics does not fix it. A typed semantics would
  need the answer of each load from the model, as for input, and the events
  in the trace down to Asm (lane elab: the machine has no counterpart yet).
* Variadic definitions (22, 51, 65, 75, 76). A call is `step_call` with
  `cast_arguments` (`Csem.v:194`), which has rules only for lists of the
  same length (`Cexec.v:719`, `sem_cast_arguments`, the same), and
  `bind_parameters` (`Csem.v:140`) likewise. A call with more arguments
  than the definition has parameters is stuck. `va_start` and `va_arg`
  become `__builtin_va_start` and helper calls in `C2C.ml:267-285, 353-400`;
  as `EF_builtin` they are not standard builtins, so their meaning is
  `external_functions_sem` (`Events.v:1486`), a parameter of the
  development. CompCert C gives such programs no behaviour that ends, and
  the check keeps refusing units with `fd_vararg`.
* `main` with parameters has no initial state (`Csem.v:830`,
  `initial_state` asks for the type `Tfunction nil type_int32s cc_default`),
  as before.

### Upstream findings

* (Carried over from the round 2 text above, "What has no value or is
  refused"; not run again in this session.) A compound literal that
  initializes an object of the same type and reads that object through a
  pointer: `struct S s = (struct S){ .a = n + 1, .b = p ? p->a : 0 };` with
  `p == &s` after a `goto` back. The literal is an object of its own, so
  `.b` should read the old `s.a` (result 12); CompCert writes into `s`
  directly and returns 22, as gcc and clang do. Smallest program: in that
  section.
* None found in this session.

### Tests of round 3

* `lake build LCC`: 2500 jobs, passed (29 December, tip 4d26d03).
* `lake env lean tests/ObjectCount.lean`: 19 `#print axioms` lines, all
  within `propext`, `Classical.choice`, `Quot.sound`; 8 guards for units
  that return a value in the source and after the driver (`f() + f()` with
  `g++;`, `long`, `--`, a loop), 13 guards for units without a value
  (`f() - f()` with `return ++g;`, `g++ + g++`, a read or an assignment of
  `g` next to the call, a `char`, an element, `*p`, a `double`, a `for`
  clause, the shape of tests/c/69). All pass.
* `lake env lean tests/ObjectLocal.lean`, `ObjectSemantics`, `ObjectTemp`,
  `ObjectAtoms`, `ObjectBits`, `ObjectBuiltin`, `ObjectHeap`, `ObjectLink`,
  `ObjectDriverProof`: no error, axioms as above (24 December, at the state
  of bc2a7d8).

### Next

1. With lane c2c: either its slots decode a range as `load` does, or
   `discard` fuses only when the bytes before are `Byte`s (see Limits).
   Then its order theorem builds against this branch and the integration
   lane can take 45fd79e again.
2. `return ++g;` and `g++` in a `for` clause are not updates. They could be
   when the value is not used; `f() + f()` with `return ++g;` stays without
   a value in any case.
3. The runner: a `retire` that does not walk the whole memory, with the
   proofs that use it, so that programs with many calls (37) run.
4. From round 2, still open: an alignment on a typedef name, compound
   literals in static initializers, runs that do not end (`none` is both a
   stuck run and a budget that is too small), hints on pointer types.
