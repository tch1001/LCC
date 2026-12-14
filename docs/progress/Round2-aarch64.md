# AArch64 Linear and Stacking

## 2026-12-14 — Executable lowering and frame proofs

The AArch64 namespace now includes abstract location maps with invalidation
of overlapping slots, Linear syntax and small-step semantics, calling
convention bounds, typing and executable Stacking. The selected ABI is
carried by a local `ABI` instance without a default. The same instance
determines external arguments, incoming-slot validity, outgoing space,
tail-call admissibility and Mach stack layout. The port reuses the
architecture-independent arguments in LCC.Backend with the target's
registers, operations, floating-point semantics and external calls.

`Lineartyping.step_type_preservation` proves typing across each Linear
transition. `Bounds.function_is_within_bounds` covers inferred stack and
callee-save requirements. `Stackingproof` proves separation and preservation
for overlapping stack updates, prologues, epilogues, callee-save stores
and reloads, and labels. The simulation of arbitrary instructions remains
open. Next prove memory injection for AArch64 operations and comparisons,
then connect the step simulation with the existing Asmgen result.

Explicit builds of Locations, Conventions, Linear, Lineartyping, Bounds,
Stacking, StackingSlots, StackingFrames, LCC.AArch64 and LCC passed
(2371 jobs). Both tests/AArch64Stacking.lean and tests/AArch64.lean
passed. The new suite checks 14 cases including variadic arguments,
ABI-dependent tail calls, overlaps, overflow rejection and actual
translated frame instructions. Eleven axiom checks reported only the
standard Lean axioms. The production driver is unchanged.

## 2026-12-14 — Whole-program Linear to Mach simulation

`Stackingproof.transf_program_correct` provides a forward simulation for
every matched Linear and Mach program, with the AArch64 ABI fixed
throughout. A successful `Stacking.transf_program` gives the match.
The simulation accepts any return-address relation satisfying the static
call-site existence property. `Asmgen.return_address_exists` provides
that property for the actual next pass.

`EvalInject` covers all operations, all condition forms and all addressing
modes, preserving successful evaluations through memory injection with
injected argument lists, stacks and symbol addresses. The step proof
includes external and builtin calls using the AArch64 external-call
contract, plus stack, control flow, memory, internal calls and returns.
No termination, input behavior or instruction whitelist is required.

Explicit EvalInjectScalar, EvalInjectCond, EvalInject, StackingExternal,
Stackingproof, LCC.AArch64 and LCC builds passed (2376 jobs). Both
AArch64 Lean suites passed. The new tests now include 17 axiom checks
using at most the three standard Lean axioms. Next compose this proof
with Asmgen and prove source receptiveness and behavior preservation.

## 2026-12-14 — Linear to unexpanded assembly

`LinearBackend.compile a syms p` runs Stacking then Asmgen, failing if
either pass rejects. `stacking_correct` specializes Stacking to the actual
Asmgen return-address relation with its static existence theorem.
`compile_forward` and `compile_backward` apply to every success for
Linux AAPCS64 or Apple. They use the existing ExternalCalls contract,
symbol placement decisions and an Asm.Relocation model satisfying the
high/low address identity. There are no further syntax, safety,
termination or execution assumptions in either simulation.

`behavior_improves` maps each unexpanded assembly behavior to a source
behavior with CompCert's usual improvement relation. `same_behaviors`
gives equality of observable behavior sets if all source behaviors are
safe. Earlier lowering to Linear, expansion, printing, machine-code
execution and production driver selection remain outside these proofs.

Explicit LinearBackend, LCC.AArch64 and LCC builds passed (2377 jobs).
tests/AArch64Stacking.lean passed 19 guards and 24 standard-axiom queries,
including the composed simulations and behavior results. The original
tests/AArch64.lean also passed. Next add direct semantic execution checks
for internal calls, loops, stack slots and memory on both ABIs.

## 2026-12-14 — Checked internal Linear execution

`Linear.run` executes the silent internal transition rules, starting
with the actual initialized memory, entry symbol and signature. It
supports branches, loops, calls, tail calls, stack operations and memory
accesses. An unsupported step, builtin or external call, failed lookup,
stuck computation, non-integer return or fuel exhaustion fails the check.

`advance_sound` and `advance_unique` show that each accepted transition
exists in the Linear semantics and is forced. `run_correct` identifies
**every** source behavior, ruling out divergence, reactions and failure
on a successful run. `LinearBackend.check` returns the translation with
the source integer, without executing the target. `check_correct` proves
that the actual translation succeeds and that all source and target
behaviors are exactly silent termination with that result. This needs no
additional source-safety assumption. The unrestricted simulations do not
require this checker or impose a fuel bound.

Explicit LinearExec, LinearRun, LCC.AArch64 and LCC builds passed (2379
jobs). tests/AArch64Stacking.lean passed 39 guards and 29 axiom queries.
Thirteen tests also independently executed generated assembly with
`Asm.exec_instr`, including loops, Linux and Apple stack arguments,
a variadic Apple call, direct and indirect calls, tail calls, pointer
round trips, jump tables and floating point. Seven further guards reject
insufficient fuel and malformed executions. tests/AArch64.lean passed.
Next consider separate translation and linking. Expansion and physical
machine-code execution remain outside this backend.

## 2026-12-14 — Separate compilation at the unexpanded assembly boundary

`LinearBackend.compile_units` compiles each member of a nonempty list
independently. `compile_link` proves that, given successful per-unit
compilation and source linking, the target link succeeds and is exactly
the ordinary compilation of the linked source. `separate_correct`
provides both simulations on the linked programs. `separate_execution`
recovers the unique target behavior directly from a successful run of
the linked source. All units use a common ABI and symbol-placement
decisions. Linking uses CompCert's semantic program linker. There is no
assumption of a successful target link or a source-to-target result
comparison.

All 69 AArch64 modules, the umbrella and root built explicitly (2380
jobs). tests/AArch64Stacking.lean passed with warnings promoted to errors,
48 guards and 34 axiom checks. Of 16 independent assembly executions
three use separately compiled units, including indirect and variadic
calls. Negative tests cover invalid stack arguments, duplicate internal
definitions, entry-point mismatches, missing main, builtins and external
calls outside the execution checker. tests/AArch64.lean passed the prior
120 guards and 90 axiom checks. All reports use at most propext,
Classical.choice and Quot.sound. tests/AArch64Const.lean and
tests/aarch64-constants.py passed 7670 constant cases. The proof boundary
gate with all 70 AArch64 sources as additional files passed.

The verified pipeline begins at AArch64 Linear. A future increment can
specialize LTL and Linearize using the same location model and then
compose into this boundary. Assembly expansion, object-file linking,
physical execution and enabling AArch64 in the production driver are
still outside this result.
