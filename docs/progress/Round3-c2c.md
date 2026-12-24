# Direct calls through C2C, Csem and expanded assembly

## 2026-12-24 · Calls inside expressions under every evaluation order

`LCC.Cfrontend.C2CCallMemory` defines `Grows m m'`: every block valid in m has the same
permissions and contents in m'. Allocation, stores in blocks newer than m and freeing such
blocks preserve it. `Owned e m₀ m` is the invariant of an activation that started in m₀: its
environment holds freeable, pairwise distinct int blocks, all invalid in m₀.
`Owned.release` shows that leaving the function gives back a memory that `Grows` from m₀.

`LCC.Cfrontend.C2CCallExpr` gives Csyntax expressions with calls a value (`Den`), relative to
a relation R for call results. The rules fix no order. `Den.exits` proves that *every* Csem
reduction sequence, with operands interleaved and calls entered at any point a context allows,
silently reaches this value in a grown memory, provided calls satisfy `Returns ge R` for every
continuation. Cstrategy is not used. The proof is by the number of reductions left in this
activation: a step either stays in the activation, or enters a call whose return fills the hole
in a memory where the other operands still have the values they had (`Den.context`, `Den.grow`).

## 2026-12-24 · Whole units of int functions with direct calls

Semantic proofs, all without a converter output, a validator or an evaluator as premise:

- `convertCalls_correct` (`LCC/Cfrontend/C2CCallProgram.lean`). If `callProgram p` holds (a
  syntactic check, `unitCheck [] p`) and the typed semantics gives p the result r
  (`CSemantics.Calls.Returns p r`), then the driver's converter succeeds, installs every function
  under the atom of its name, and
  `∀ beh, ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r`.
  All evaluation orders are covered, since Csem itself is analysed and no Cstrategy is used.
- `convert_unit` is the part about conversion alone. It needs no typed result.
- `Linkage.returns` (`C2CCallRun.lean`) is the induction on call depth. An activation touches
  only blocks of its own, so the operands of a caller keep their values.
- `Execution.call_result`, `CallResult.behaviors`, `compileCallUnit_result`,
  `compileCallUnit_behaviors` (`LCC/Driver/Integration/CallTyped.lean`). For a driver execution,
  Csem, the compiler's Asm and the expanded Asm all have exactly the behaviours that the typed
  rules give to the unit from Elab.

Names in a body do not need a fixed table: the first recursive call interns the name of the
function itself. `Ready` and `Conv` (`C2CCallNames.lean`) fix the atom in advance and allow
this one addition.

Checked validation: `compileExpanded` executes the pre-expansion and the expanded program
(`AsmexpandProof.check`), as for loops. The step from Asm to expanded Asm therefore needs a
machine budget and takes time in proportion to the run. `callPasses` (lane typed) compares the
stages of `transformWithDebug` statically.

Scope of `callProgram`: int functions with int parameters, default storage, no attributes; a
function is defined before its use or is the function itself; a prototype has simple types and no
definition in the same unit; block-local declarations have been hoisted; switches are normalized;
a called function has none of the names that C2C treats as builtins (`specialNames`) and is not
hidden by a parameter or local; assignments occur only as expression statements or for clauses.

Tests (not proofs): `tests/C2CCalls.lean`, `tests/integration/CallTyped.lean`,
`tests/integration/CallRecursion.lean` (about two minutes) and
`tests/integration/check-calls.sh`. The unchanged files 01-05, 07 and 08 are accepted with the
results 42, 30, 83, 100, 83, 82 and 85. The script compares them with native LCC and GCC runs;
`FULL=1` adds 08. Division by zero, `INT_MIN % -1`, shifts out of range, uninitialized reads, a
missing return value and endless recursion have no typed result and are rejected. The theorems
depend on `propext`, `Classical.choice` and `Quot.sound` only.

## 2026-12-24 · The scalar fragment: all integer types, side effects in operands, goto, prototypes

The fragment is the one of lane typed (`Cparser.CSemantics.Scalars`): `_Bool` to `unsigned long
long`, assignments and `++`/`--` anywhere inside expressions, comma, conditionals, casts, goto,
switch with fallthrough, functions that call each other through prototypes.

Now evaluation order matters: `f(i++, j--)` has several reduction sequences with different
intermediate memories. The argument is a frame rule instead of an ordering:

- `LCC/Cfrontend/C2CScalarExpr.lean` describes the memory by the values of its cells and gives an
  expression a result, the cells it may touch and the cells it writes (`Den`). Two unsequenced
  operands need `Apart` footprints. `Den.context` and `Den.exits` (`C2CScalarOrder.lean`) show
  that then every Csem execution, in any interleaving, reaches the one described result.
- `runs_exp` (`C2CScalarDen.lean`) derives this description from the typed left-to-right
  evaluation. The typed rules give no value where the footprints overlap, so `x = x++` and
  `x++ + x` never get here. **The result is unique exactly under this side condition**: for a
  unit with a typed result, all orders agree; without the condition Csem has several behaviours
  or gets stuck. (The converse is not proved. One case that C defines, `x = (x++, x+1)`, is
  rejected by the typed rules, which ignore the sequence point inside the operand.)
- `C2CScalarStmt.lean`, `C2CScalarJump.lean`: loops, switch arms and goto. `Jumps` says that
  `find_label` and the typed `resume` find the same place, with a continuation that behaves like
  the rest of the statement. `sound` is the theorem for all statements.
- `C2CScalarFunction.lean`: `Linkage.returns` by induction on call depth, for any call graph.
- `C2CScalarTree.lean`, `C2CScalarConvert*.lean`, `C2CScalarFundef.lean`, `C2CScalarUnit.lean`:
  the real converter. `Conv c g` says that the monadic converter c succeeds and that its output
  is `g F` for the final names F, so all statements about the output are about one fixed tree.
- `convertScalars_correct` (`C2CScalarProgram.lean`): if `scalarProgram p` holds (a syntactic
  check) and `CSemantics.Scalars.Returns p r`, then the driver's converter succeeds, installs
  every function, and `ProgramBehaves (Csem.semantics tp) beh ↔ beh = .Terminates E0 r`.
- `compileScalars_levels`, `compileScalars_behaviors`
  (`LCC/Driver/Integration/ScalarTyped.lean`): for a driver execution and a typed result of the
  unit from Elab, the same exact behaviours for Csem, the compiler's Asm and the expanded Asm.
  `Levels` and `levels` are independent of the fragment.

Checked validation: `scalarPasses` (static comparison of the C-to-C stages, lane typed) and the
expansion check, which runs both programs on a machine budget.

Scope of `scalarProgram`: `shape` and `lowered` of lane typed; switch bodies normalized as
SwitchNorm leaves them; prototypes over simple types; no function with a name that C2C treats as
a builtin (`specialNames`). Functions declared `extern` before their definition, and static
functions, are outside (`Scalars.header`).

Tests (not proofs): `tests/integration/ScalarTyped.lean` and `tests/integration/check-scalars.sh`.
The unchanged files 01-08, 16, 17, 32 and 34 give 42, 30, 83, 100, 83, 85, 82, 85, 34, 84, 71 and
72, equal to native LCC and GCC runs, with three more units (mutual recursion, a goto loop on
`unsigned long long`, narrow types with side effects). 08 needs `FULL=1` and about two minutes;
32 needs a larger interpreter stack, which the script sets. Undefined and unsequenced programs
are rejected. Theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.

## 2026-12-24 · Objects in memory: globals, pointers, arrays, structures, floats, function pointers

The typed semantics is `CSemantics.Objects` of lane typed. Everything between Elab and expanded
Asm is covered by `compileObjects_levels` and `compileObjects_behaviors`
(`LCC/Driver/Integration/ObjectTyped.lean`): if the unit from Elab has the typed result r and
`compileObjects` returns q, then the converted unit has exactly the behaviour
`.Terminates E0 r` in Csem, in the Asm of the compiler and in the expanded Asm q.

Semantic proof, for all programs and all evaluation orders of Csem:

- `expr_runs` (`C2CObjectValue.lean`): every Csem reduction sequence of a translated expression
  comes to the typed value and the typed memory, up to block numbers. `Den.runs`
  (`C2CObjectOrder.lean`) does the interleaving. Operands may run in any order, calls may start
  at any point that a context allows, and other operands may have run before, partly or not at
  all.
- `call_moved` (`C2CObjectMove.lean`): the effect of a call does not depend on the moment at which
  it starts, as long as the bytes in its log have not changed.
- `sound` (`C2CObjectJump.lean`): statements, with goto and switch into any place.
- `activation`, `Linked.calls` (`C2CObjectFunction.lean`): whole calls, by induction on the depth.
- `place_sized` (`C2CObjectImage.lean`): each definition and each literal has exactly its bytes and
  rights in the typed start memory.

**When is the result unique?** The typed evaluator keeps a log of the bytes that an operand reads
and writes. Two operands without an order between them, the arguments of a call included, need logs
without a conflict: no byte is written by one and read or written by the other. This is the
condition `apart`. If it holds during the whole typed run, the proof shows that every evaluation
order gives the same result. If it fails, the evaluator returns nothing, and no theorem applies.
So `f() - f()` with `int f(void) { return ++g; }` is rejected. Csem gives it -1 and 1, and C
allows both. The condition is sufficient and not necessary: `f() + f()` has one result and is
rejected as well. Calls that only read common data are accepted.

Checked validation, once for each unit (`objectUnit`, `C2CObjectProgram.lean`):

- The converter's output is compared with the pure translation of each function (`trFun`), and the
  composites with the typed ones.
- `Genv.init_mem` of the converted unit is compared with the typed start memory: size and rights of
  each object, and each byte, with pointers renamed (`fits`). For this the check evaluates the
  initializers. It runs no function.
- Atoms are taken from the converter's final table. Nothing is assumed about the table.
  `Returns.atoms` of lane typed shows that the choice does not matter.

So it is proved that an accepted output is right, and not that C2C always succeeds. The scalar and
int fragments above keep their proofs of conversion without a check. The passes before C2C
(`objectPasses`) and the expansion are checked as before.

`fastCheck` (`LCC/X86/AsmexpandProof/Fast.lean`) equals `check` (`fastCheck_eq`), but keeps the
registers in a table. `compileExpanded` now uses it. The old run got slower with each step: 26 took
more than a minute and now takes 0.4 s.

Tests (not proofs): `tests/integration/ObjectTyped.lean` has 61 checks of accepted and rejected units, among
them the 22 unchanged corpus files, and the axiom checks. `tests/integration/check-objects.sh` compares
01-07, 09, 10, 12, 13, 16-18, 20, 23-26, 29, 31-35 and two more units with native LCC and GCC runs;
`FULL=1` adds 08 and 28, but the run of these two over objects has not been completed yet; 08 is
proved and compared in the scalar fragment. 160 units of the random generator of lane elab passed `objectPasses` and
`objectConversion`. For 60 of them the machine check ran as well: 58 were accepted, with the results
of GCC, and 2 were rejected.

Not covered:

- Those two units copy a structure with padding. The expansion copies eight bytes at a time through
  a register. If one of them is indeterminate, CompCert's loads make the whole word undefined, and
  the machine check fails. The Csem part covers such units.
- Bit-fields, volatile objects, compound literals and builtin functions. Structures as parameters
  and results.

## 2026-12-24 · Functions of the environment: events in every evaluation order

Units that call functions without a definition are covered from Elab to the Asm of the compiler:
`compileLinked_behaviors` (`LCC/Driver/Integration/ObjectTyped.lean`). If the elaborated unit has the
typed behaviour (events t, result r) for a model X of the imported functions, and `compileLinked`
returns p, then the converted unit in Csem and p in Asm have exactly the behaviour `.Terminates t r`.

- All theorems about expressions, statements and calls now carry the events: `Runs ge r O s`
  (`C2CTrace.lean`) says that every execution from s, after the events O, ends with the result and
  the whole trace r. Reductions are silent. Only the external call emits something.
- `Agrees X` (`C2CObjectFunction.lean`) is the premise about the environment: `external_call` of
  `EF_external name sg` has exactly the effect of X where X is defined, and X respects renamed blocks
  and unrelated memory (`Natural`, `Local` of lane typed). `Agrees.library` proves it for the
  instance `Library.calls` of any library of decision trees, so nothing is assumed there.
  `Agrees.none` needs no property of the instance and gives the earlier theorem.
- Two unordered calls with events have no typed result, since each order prints another text:
  `putchar('a') + putchar('b')` is rejected. Calls that only read (`strlen`) may stand in one
  expression, also with one call that has events.
- `runFun_quiet` (`C2CObjectQuiet.lean`): a run without external functions has no events.

Tests: `tests/integration/ObjectLinked.lean`. The unchanged files 14, 27 and 30 have the results 0, 106
and 20 and their texts.

Csem casts exactly the declared parameters, as CompCert's rule `cast_arguments` does. A call
`printf("%d", x)` with more arguments than parameters therefore has no behaviour in Csem, and
`linkedConversion` refuses such units.

## 2026-12-24 · Calls with variable arguments: `printf("%d", x)` from Elab to the printed Asm

No language of CompCert gives a meaning to such a call. The theorems do not add one. They use that
each call in a program text has fixed argument types:

- The unit gets one import for each combination of argument types (`Variant`, `variantsOf`,
  `LCC/Cfrontend/C2CObjectImports.lean`). An import has the name of the declared function, such as
  `printf`, and one parameter for each promoted argument. The calls go to these imports (`widened`).
- `wideUnit_behaviors`: if the checked unit has the typed behaviour (t, r), then this program has
  exactly the behaviour `.Terminates t r` in Csem, in every evaluation order. The typed semantics is
  unchanged, and it gives the model all arguments. `widens_run` (`C2CObjectWiden.lean`) shows that
  further imports do not change a typed run.
- `compileWide opts name c = some (p', p)` (`LCC/Driver/Integration/ObjectWide.lean`): `p` is the Asm
  of the compiler for the unit itself and `p'` its Asm for the program with the imports. The check
  `restore .. p' = p` says that they are the same code, apart from the names at calls and the number
  of fixed parameters recorded there. `compileWide_behaviors` gives `p'` the typed behaviour.

What this means for `p`: it is the same text. A call instruction of `p` goes to `printf`, and the
one of `p'` to an import with the same string `printf` and the full signature. So the argument
registers and stack places which the environment reads are described in `p'`. `Asm.semantics p` itself has
no behaviour for such calls, as in CompCert.

The premise on the model is `Plain X`: it does not look at the declared parameter types. The console
functions of lane typed satisfy it (`plain_console_builtins`). A unit whose calls all fit the
prototypes needs no import and has no such premise.

### Expansion with external functions

`openCheck` (`LCC/X86/AsmexpandProof/OpenCheck.lean`) runs the program before the expansion in
`Asm.semantics` and the expanded one in `Open.semantics` of lane machine, where an external call
is one step with the meaning of the library, and compares results and events. `openCheck_behaviors`:
then the expanded program has exactly this behaviour. `compileWideExpanded_behaviors` composes
everything: `q` is what the driver prints, `q'` the same code with the imports, and the only
behaviour of `q'` is the typed one.

Arguments may be in integer and vector registers and on the stack.

### Builtin functions

C2C declares `__builtin_bswap32` and the like as `EF_builtin` (`extern`). `Agrees` speaks about these
too. `Agrees.library` needs `Honest L`: where CompCert has a value for a builtin, the library has the
same. It holds for every library with the builtins of lane elab (`Honest.builtins`) and for the
console functions alone (`honest_console`). `console` is both together.

- `__builtin_fabs` and `__builtin_expect` are refused, as C2C makes an operator or a plain operand out
  of them. `__builtin_memcpy_aligned` and `__builtin_sel` are refused as well.
- The instructions for `clz`, `ctz` and `bswap` have no semantics in CompCert's Asm, so such units are
  covered up to the Asm before the expansion.

## 2026-12-24 · The expansion proved for all programs with a static stack bound

`compileStatic opts name c = some (q', q)` (`LCC/Driver/Integration/ObjectStatic.lean`) does what
`compileWideExpanded` does, **without running the program** and without the library as an input.
`compileStatic_behaviors`: for every library `L` (`Honest L`, `Plain L.model`) under which the typed
unit has events `t` and result `r`, the only behaviour of the expanded program `q'` with the external
functions of `L` is `.Terminates t r`, on one stack block of 8 MiB. `q` is what the driver prints.

This is a semantic proof, no longer a validation by running. The parts:

- `LCC/X86/AsmexpandProof/Static/`: a forward simulation from Mach, with one memory block for each
  frame, to the expanded code, with all frames in one block (`step_run`, `expand_forward`).
  `Asmexpand.expand_program` is the compiler's own function (`expand_covered`), not a copy.
- Mach needed three more facts in its semantics, which CompCert's Mach does not have: the slot of the
  return address is intact when a function returns, an external call does not read these slots, and the
  callee of a call has the signature of the call (`Mach.Origin.strict` in `LCC/Backend/Mach.lean`).
  `Stackingproof` proves them. The default instance does not ask for them, so the statements of the
  existing theorems are the same.
- `staticCheck` (`Bound.lean`) reads the Asm before the expansion: frames as laid out by Stacklayout, no
  builtins inside of functions, `main` has code, the external functions that calls can reach have
  arguments in known places, and a bound on the stack. A call through a pointer counts as a call of
  every function with its signature. `boundedStack_fits` proves the bound for all executions.
- `Static/Typed.lean`: RTL calls external functions with arguments of the declared types (`rtl_typed`).
  The machine needs this, and the later languages do not say it.
- `ExpandedCompiler.backward` (`LCC/Driver/ExpandedCompiler.lean`): the compiler from Csyntax to the
  expanded Asm, as a backward simulation from `Csem`, for all evaluation orders.

Accepted by the static check: 01-07 09 10 12-18 20 23-27 30-36 38-40 42-46 48 50 52 55 56 and more,
with bounds from 16 to 768 bytes. Refused: 08 28 60 (recursion has no static bound), 29 (copies of
structures are a builtin), 41 47 (`__builtin_sqrt`). `openCheck` still covers these by a run.

The compiler's helper functions such as `__compcert_i64_utod` are calls in the expanded program. Their
meaning is the one that CompCert gives them by name (`Open.assist` in `External.lean`).

### Recursion: correct, or out of stack

`compileCode` is `compileStatic` without the bound on the stack (`codeCheck` instead of `staticCheck`), so it
accepts recursive programs (08, 28, 60). `compileCode_behaviors`: either the only behaviour of the expanded
program is `.Terminates t r`, or `t = t₁ ++ t₂` and `Open.Overflows … q' t₁`: after the events `t₁` the
program starts a function whose frame does not leave 16 bytes of the 8 MiB. Which case holds is not decided
statically. `openCheck` decides it by a run. For programs with any behaviour in `Csem`:
`ExpandedCompiler.backward_or_overflows`. The proof is `star_run` in `Static/Overflow.lean`: the simulation
goes on until a step needs more stack, and only the start of a function does (`usage_step`).

### Structure parameters

Csem copies a structure argument when the function starts, like the typed semantics (`bind_vars` in
`C2CObjectFrame.lean`). The typed log of a call shows the bytes of the argument, so conflicts with other
operands are refused. 11, 53, 77 and 78 pass `compileWide` and the run of `compileWideExpanded` now. Their
expansion has copies of structures, which `staticCheck` and `codeCheck` refuse.

Tests: `tests/integration/ObjectStatic.lean`.
