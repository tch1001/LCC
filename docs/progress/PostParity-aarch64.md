# AArch64 backend

## 2026-12-14 — target parameters, operators, registers and calling conventions

Build from this branch with `lake build LCC.AArch64 LCC` and test with
`lake env lean tests/AArch64.lean`. Both passed, as did explicit builds of
`LCC.Target.Spec` and `LCC.AArch64.{Archi,Op,Machregs,Conventions1,ConventionsProof}`.
The target specification is identical to the shared lane at ed8874b. The
AArch64 umbrella is separate from the root until integration.

* `Archi` maps Linux to AAPCS64 and macOS to Apple. Both use little-endian
  64-bit pointers. NaN selection prioritizes signaling NaNs and FMA examines
  its addend first. The shared AST's pointer type and chunk coincide by
  reduction. Target arithmetic still needs its own floating-point hooks.
* `Op` includes 127 operation constructors, 24 conditions, six addressing
  modes, bounded shift amounts, static typing and operator analyses.
* `Machregs` implements the upstream register numbering, names, aliases,
  clobbers, and constraints for all 60 allocatable registers. The proofs cover
  completeness and an injective positive index. R29 is callee-save as in the
  upstream executable tables.
* `Conventions1` uses a remaining-register list for each bank. The layout
  proof establishes non-overlap even between stack slots of different sizes,
  nonnegative aligned outgoing slots, caller-save arguments, type compatibility
  and one location per argument for every signature and either ABI. Apple
  variadic arguments go on stack in aligned two-word Tany64 slots. As in
  CompCert, small integer arguments spilled on Apple occupy four bytes even
  where the external ABI would permit a smaller slot.
* Regression checks cover all aliases, reserved registers, mixed signatures,
  overflow of each register bank, variadic arguments, normalization and
  NaN policy. The inspected theorems in tests/AArch64.lean use at most
  propext and Quot.sound. These checks do not run a target compiler.

Next implement operation evaluation with AArch64 floating-point semantics,
then assembly generation and preservation proofs. Stack layout, target-specific
selection and downstream pass integration, execution on the target and a
whole-compiler theorem remain open. The production driver continues to reject
both AArch64 targets.
