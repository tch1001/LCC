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
