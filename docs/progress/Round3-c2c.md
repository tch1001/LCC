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
- `Execution.call_result`, `CallResult.behaviors`, `compileUnit_result`,
  `compileUnit_behaviors` (`LCC/Driver/Integration/CallTyped.lean`). For a driver execution,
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
