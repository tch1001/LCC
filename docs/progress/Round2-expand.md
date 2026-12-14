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

## 2026-12-14 — Paired execution and a caller witness

Reviewed the separate AMD64 decoder and execution commits `7d3036c` and
`b39e9bc` before merging them. `LCC.X86.Binary.LoopRefinement` now checks
full trace and return-value equality for the Asm projection and
`Loop.evaluate`. Both executions must succeed. The check includes
`Binary.validate` on the supplied object and executable, with no expected
result or program shape supplied by the caller.

`paired` gives a single `Located` symbol, a dynamic Asm `Observed` path,
a bounded list of executed addresses and `Loop.Returns` on that same
list and integer. `check_sound` transfers the unique result supplied by
any expanded-behavior proof to actual projected byte execution.
`check_runs` constructs an aligned, disjoint stack at zero load bias for
each 64-bit caller address. The guard `exe.size + 64 < 2^64` reserves
enough address space for this witness. The general return proof applies
to arbitrary compatible load biases, stacks, memory, register contents
and flags under the projected entry contract.

The projected body is register-only. A standard 16-byte frame and its
scratch store and RET are handled separately. Unsupported decodings,
external calls, exceptions, startup, unrelated machine state and hardware
effects remain outside this model. The correspondence is by relative
PC trace and integer return, without assuming or proving equality of
intermediate register banks.

The three expanded-trace modules and root built in 2,370 jobs. The
13 axiom reports were within the standard three. The independent
comparison tests rejected unequal PC lists, unequal values and paired
failure. Repeating `bash tests/loop-trace.sh` now checked both machines
on all eight artifacts. They matched exactly at the address counts and
results recorded above. Exhausted fuel and both damaged files were
rejected for each artifact. Next prove local integer condition agreement
including signed overflow, independently of the whole-run check.

## 2026-12-14 — Integer comparisons and conditional operations

`LCC.X86.Binary.LoopFlags` compares the deployed `Asm.compare_ints` and
condition semantics to the independently defined arithmetic model.
`overflow` proves the equivalence of signed-range overflow and the
two sign-bit tests on subtraction for all pairs of 32-bit operands.
`compare_flags` covers ZF, CF, SF and OF. Asm deliberately leaves PF
undefined, so the two parity conditions are excluded.

`compare_jump` covers an immediate CMP followed by Jcc with agreeing
low register words. `test_condition` establishes the same decisions
after TEST with an immediate or register mask. `conditional_move` proves
the low word of the CMOV destination agrees for either selection, given
known inputs and matching condition decisions. These are local results
independent of the dynamic acceptance check. They do not claim a
full register invariant for all decoded instructions.

The module and root built (2,371 jobs) and `lake env lean tests/LoopFlags.lean`
passed signed/unsigned overflow edges, equality and the two parity
counterexamples. Nine axiom queries used only the standard three or fewer.
Next combine uniqueness of projected executions and Asm behaviors.

## 2026-12-14 — Complete observations under the projected return relation

Reviewed and merged the machine determinacy commit ending in `25ceb2b`.
`LCC.X86.Binary.LoopAgreement` proves `check_equivalent`. For each
compatible caller, a projected `Loop.Returned` derivation exists exactly
for the recorded trace and the unique terminating result of expanded
Asm. The theorem also constructs a compatible aligned caller for every
64-bit return address. It assumes no source observation or singleton
hypothesis. `pre_expansion` composes this with the real checked expansion
and recovers both its backward simulation and equivalence between source
Asm behaviors and the projected return observations.

The projected observations are finite successful returns only. They
do not model arbitrary machine exceptions or process-level behavior.
The explicit module and root built in 2,373 jobs. Five axiom reports
used only the standard three. Next link individual dynamic visits on
the two sides, including repeated PCs at distinct loop iterations.

## 2026-12-14 — Per-occurrence agreement

`LCC.X86.Binary.LoopVisit` identifies any individual occurrence of an
instruction in an accepted body trace by its prefix, PC and suffix.
`LoopTrace.Path.visit` gives the reachable Asm register/memory state, the
fetched instruction and the continued execution to the checked result.
`LoopTrace.Visit.instruction` extracts the matching deployed expanded
instruction equation from the small step.

`LoopRefinement.visits` pairs each occurrence with a machine state reached
after exactly the corresponding projected instructions. It provides an
actual step on each side and both remaining paths, with the checked
instruction bytes forming a prefix of the AMD64 decoder input from
post-prologue memory. This works for every compatible initial memory,
register and flag bank and distinguishes different iterations at the
same PC. The theorem does not assert equality of intermediate register
values or identify all decoded operands. Entry and return instructions
are accounted for separately by the existing `Loop.Returned` relation.

Final check in this lane through the shared `lean-job` wrapper ran
`lake build LCC.X86.Binary.{LoopLayout,LoopTrace,LoopRefinement,LoopFlags,LoopAgreement,LoopVisit} LCC`
successfully (2,374 jobs), then `lake env lean` on `tests/LoopAgreement.lean`,
`tests/LoopFlags.lean` and `tests/LoopTrace.lean`. All 32 axiom reports
stayed within the standard three. Repeating `bash tests/loop-trace.sh`
passed both PIE modes on all four unchanged programs and rejected each
corrupted input and insufficient bound. Next steps would be lifting
individual arithmetic correspondences to a register invariant and
expanding beyond register-only bodies.
