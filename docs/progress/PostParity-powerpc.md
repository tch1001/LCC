# PowerPC back end

## 2026-12-14 — Configuration, registers and ABI

The PowerPC configuration reuses `Target.Spec` from the targets lane
(`ed8874b`). All three processors have big-endian data and 32-bit pointers.
PPC64 and e5500 get native long instructions. All use register pairs for long
arguments and results. A nonvolatile GPR preserves only 32 bits. GNU
and Diab stacks differ on spilled single-precision arguments.

Ported the operation, condition and addressing syntax and type tables,
the allocatable registers and clobber/constraint tables, and argument/result
locations. Lean proves agreement with the shared target, complete and
injective register indexing, caller-save result registers, result type and
pair properties, and argument count and acceptable locations by induction
on unbounded argument lists. The argument theorem establishes alignment,
nonnegative offsets and caller-save register use. It does not assert
non-overlap of all arguments.

Verified with the shared lean-job wrapper using
`lake build LCC.Target.Spec LCC.PowerPC.Archi LCC.PowerPC.Op LCC.PowerPC.Machregs LCC.PowerPC.Conventions1 LCC.PowerPC LCC`
(1895 jobs) and `lake env lean tests/PowerPC.lean`. The four axiom reports
contain subsets of `propext` and `Quot.sound`. No outstanding failures.

Next port the activation-record layout, then the assembly semantics and
code generator. These modules do not change driver acceptance or the x86
compiler theorem. The global AST, memory and value semantics still contain
fixed x86 projections. The PowerPC modules use the shared syntax selectively
and project pointers locally.
