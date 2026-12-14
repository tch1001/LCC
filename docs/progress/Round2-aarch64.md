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
