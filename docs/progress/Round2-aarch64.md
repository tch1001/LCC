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
