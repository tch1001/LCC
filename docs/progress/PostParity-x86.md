# x86 target development

## 2026-12-14 — IA32 scalar ABI

The reference is CompCert 3.17 `x86_32/Archi.v`, `x86/Conventions1.v`,
`x86/Machregs.v`, `backend/Locations.v` and `driver/Frontend.ml`.
`LCC.X86_32` uses the shared target type from the targets lane at `ed8874b`.
Both systems use ILP32, four-byte alignment for doubles and long longs,
and stack arguments. BSD and Linux have different aggregate return styles.

The new code projects Xptr before using the existing location algorithm.
It proves the IA32 register tables form a partition, all result values have
compatible registers, stack locations are acceptable and disjoint, every
argument's type is preserved, and the stack size is exact. `stack_call`
proves encoding and reading an arbitrary list of concrete scalars recovers
the caller's values and remaining stack, provided their types agree with
the projected signature. Floats are encoded using LCC's IEEE bit functions.
A raw pointer-sized machine word is distinct from an abstract block pointer.

All commands ran under `../lean-job` and passed.

- `lake build LCC.Target.Spec LCC.X86_32.Archi LCC.X86_32.Conventions`
- `lake build LCC.X86_32.Stack`
- `lake env lean tests/X86_32.lean` (guards and seven axiom checks, all
  within propext, Classical.choice, Quot.sound)
- `lake build LCC` (1,893 jobs, existing warnings)

No new failing command remains. The executable driver and its theorem still
use 64-bit pointers throughout. Next work is to generate and prove IA32
scalar code for Cminor, run differential code-generation checks, and supply
ABI adapters for the remaining x86-64 systems.
