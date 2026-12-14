# Expanded Asm to linked AMD64 execution

## 2026-12-14 — Validated PC projection

`LCC.X86.Binary.LoopLayout` retains a row per expanded instruction. The
row is obtained from an actual `Encoded` derivation. `Layout.site` proves
that instruction lookup by index agrees with the opcode at the recorded
byte PC and provides a `Binary.Site` witness for the two file slices and
relocations. Whole-function byte equality, label consistency, marker
uniqueness and relocation checks use the original ELF validator. Zero-width
rows are permitted exactly for labels and CFI adjustment directives.

`LCC.X86.Binary.LoopTrace` executes AsmexpandProof's existing machine from
its actual startup state. Each step must remain in the main code block and
use a valid index. `LoopTrace.observe_sound` reconstructs a complete
`Path` through the checked layout. It proves the emitted PC list is bounded
by the fuel and every dynamic step has its `Site` proof, including repeated
backward branches. `Observed.terminates` reconstructs the expanded
`ProgramBehaves` proof with a balanced stack and an integer result.
`Observed.result` identifies that integer under a singleton behavior
hypothesis. There is no input for an expected return value.

Explicit builds of both modules and `LCC` passed (2,365 jobs).
`lake env lean tests/LoopTrace.lean` reported only standard axioms in seven
queries. `bash tests/loop-trace.sh` compiled the unchanged first four C
fixtures through `Integration.compileExpanded`, rendered their assembly and
ran the trace checker on their assembler objects and both GCC PIE and
non-PIE executables. The dynamic PC counts were 6, 6, 478 and 575, with
symbol sizes 23, 23, 128 and 62 bytes and results 42, 30, 83 and 100.
Both loop traces contained backward edges. Fuel exhaustion, a corrupted
object opcode and a damaged executable return were rejected in all eight
cases. The shared `lean-job` wrapper was used for builds and tests.

These are currently Asm executions with validated byte positions. Next
compare the full dynamic PC list and result with the independent AMD64
projection and compose both execution proofs for the same located symbol.
