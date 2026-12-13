# ARM32 post-parity work

## 2026-12-14 · Target parameters, operations and machine registers

`LCC.ARM.Archi` uses the shared target specification from `ed8874b` verbatim.
Its configuration accepts all five models with either byte order and either
EABI variant. It defaults v7-M to Thumb, rejects ARM on v7-M and Thumb2 on v6,
and implements CompCert's v7-R/v7-M Thumb-only hardware divide decision.
Theorems cover target round trips, defaults and pointer/alignment properties.
The shared float policy is still pending here.

`Op` provides the ARM operand syntax, operation types, shifts and stack and
builtin manipulation. Pointer offsets are 32-bit, including inside builtin
arguments. Pointer signature projection and malloc's size argument use Tint.
`Machregs` ports the 29 registers, type, index, name and clobber tables and
fixed-register constraints. Index injectivity, complete enumeration, name
round trips, shift range/identity, stack-shift typing and move recognition
are checked in Lean.

Built `LCC.Target.Spec`, `LCC.ARM.Archi`, `LCC.ARM.Op` and
`LCC.ARM.Machregs` explicitly. Root build passed (1,893 jobs). `lake env lean tests/ARM.lean` passed,
including guards and axiom checks. The index and name proofs are axiom-free,
and the selected configuration and shift proofs use only propext.
The compiler driver still accepts only its existing target. No ARM operation
evaluation, memory semantics, code generator or simulation is claimed at this
checkpoint. Next implement and prove the two argument placement algorithms.
