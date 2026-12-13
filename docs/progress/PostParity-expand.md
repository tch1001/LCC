# Post-parity x86-64 Asmexpand

## 2026-12-14 — Closed-program translation validation

`LCC.X86.AsmexpandProof.Machine` uses LCC's existing values, block memory,
registers, instruction indices and ordinary `Asm.exec_instr` semantics. Calls
push the next PC at RSP−8, returns load the PC at RSP and add 8, and the
model executes `Psubq_ri`, `Pcfi_adjust` and `Pnop`. The initial stack is a
fresh 8 MiB block with the outer null return address at its high end. The
final PC must be null, RAX an integer and the stack offset back at the top.
A target step uses the actual function, PC and instruction lookup. Jumps
resolve labels in the expanded code. Unexpanded frames, uninterpreted
builtins and external functions are stuck.

`LCC.X86.AsmexpandProof` establishes `expand_program_match`,
`symbols_preserved` and `init_mem_preserved` without execution assumptions for
any successful `Asmexpand.expand_program hooks`. The public
`expand_program_correct` requires `expand_program {} p = .ok tp` and
`check fuel p tp = true`. The executable validator accepts only if source
and target reach the same final int by silent internal steps. Its fuel bounds
validation only. The proof reconstructs source steps under any
`[ExternalCalls]` and uses decreasing target fuel to cover every possible
target step in `Smallstep.BackwardSimulation`. The source can take the entire
silent path at the final-state obligation. This is a closed-program result
about observable termination, with no instruction-by-instruction register
or memory correspondence implied.

The compiler CLI does not invoke this optional check. Divergence, exhausting
the bound, failure to initialize, unsupported instructions or observable
interactions yield no certificate. The target remains a CompCert-style
model with instruction PCs and abstract values, prior to assembly printing,
encoding, relocation and hardware. No claim is made for `expand_programWithDebug`
or arbitrary successful expansions. Next prove non-variadic frame effects
and label relocation without running either whole program.

Verification in the dedicated worktree via `/home/degen2/lcc-worktrees/lean-job`:

- `lake build LCC.X86.AsmexpandProof.Machine LCC.X86.AsmexpandProof` and
  `lake build LCC` passed.
- `lake env lean tests/AsmexpandProof.lean` passed the generated
  `PipelineTest.program` backend, a nested padded frame with a call and a
  conditional loop and unconditional jump, and negative cases for low fuel,
  unexpanded frames and unequal results. Guards are executable regressions.
- `#print axioms` for the three structural theorems above, `sourceRun_sound`
  and `expand_program_correct` returned exactly
  `[propext, Classical.choice, Quot.sound]`.

## 2026-12-14 — Local frame simulation

`Frame.lean` proves exact emitter equations for ordinary non-variadic
frames. `emit_prologue` requires the aligned frame size to fit in a signed
32-bit displacement. It includes the real CFI instruction in the four
emitted instructions. `emit_epilogue` identifies the ADD. The proof of
`Straight.steps` lifts a nonempty fragment to target steps at any matching
code tail and PC under the no-wrap code-length bound. `enter_correct`
and `leave_correct` characterize all data register effects, using the same
`exec` that the closed-program validator runs.

`Simulation.lean` proves `generated_layout` for the real successful
`Stacking.transf_function` and `Asmgen.transf_function` pair. Given a
writable and aligned non-wrapping stack region, `push_correct` establishes
the saved return address and `enter_simulation` constructs successful source
and target frame states. It proves both link stores, return-slot preservation,
RAX/RSP effects, and preservation of other data registers. The source uses
a fresh block while the target adjusts a pointer inside an existing block.
`leave_simulation` proves successful deallocation and return on both sides
from any state satisfying `FrameMatch`. The abstract and expanded return
addresses are parameters because code offsets change during expansion.

These results do not depend on validation fuel. They require normalized
source caller pointers, the saved target address already in memory, and
sufficient stack space. Preserving `FrameMatch` across arbitrary bodies,
relating return PCs, handling varargs and proving label relocation are open.
Next prove branch relocation and a complete constant-return family.

`lake build LCC.X86.AsmexpandProof.Frame LCC.X86.AsmexpandProof.Simulation
LCC.X86.AsmexpandProof LCC` and `lake env lean tests/AsmexpandProof.lean`
passed via the shared wrapper. The two emitter theorems use only
`[propext, Quot.sound]`. The other five added axiom reports have the three
standard axioms.

## 2026-12-14 — Relocation and a proof for all constant returns

`Relocation.lean` defines `translate` by concatenating per-instruction
fragments. For a non-variadic function with debug off, no builtins, and
ordinary-size prologues, `expand_function_exact` proves that the actual
stateful expander returns this code. It includes direct and indirect calls
and tail jumps with the AL fixup for variadic or unprototyped callees.
`relocate_tail` maps code boundaries by expanded prefix length.
`label_relocate` proves the first matching label is found at that position.
`jump_simulation` relates the actual `goto_label` results in pre-expansion
and expanded functions. This does not yet establish agreement on flags for
all conditional branches or across arbitrary bodies.

`ConstantMain.lean` proves termination with result n in both machines for
every 32-bit n, when the entry function is the indicated constant-return
shape. `constant_main_correct` eliminates the validation premise of
`expand_program_correct` under source-only hypotheses of successful memory
initialization and lookup of the four-instruction source main, debug off,
and successful expansion. Other functions and globals are arbitrary.
`constant_main_target` also stands alone at the seven-instruction target
shape (including the CFI directive). No evaluated test is used to prove
this family. The stack block, stores, loads, fetch and return are proved
from the model's initial state.

The shared wrapper built `LCC.X86.AsmexpandProof.Simulation`, `.Relocation`,
`LCC.X86.AsmexpandProof`, `.ConstantMain` and `LCC`. Regression checks in
`tests/AsmexpandProof.lean` passed including a duplicate label after a
variadic call and prologue. All 18 axiom reports are within the three
standard axioms. Next extend validation to supported, pure inlined builtins.

## 2026-12-14 — Pure builtins

`Builtins.lean` extends the source interpreter used in `check` to known
register-argument pure builtins. `sourceStep_sound` reconstructs
`Asm.Step.exec_step_builtin` with the real `EvalBuiltinArgs` relation,
name-and-signature lookup, builtin semantics and clobber set. Unknown
functions, signature mismatches and unsupported argument forms fail closed.
The target machine executes BSWAP32, BSWAP64, the 16-bit ROLW sequence and
SQRTSD. The two BSWAP32 spellings and both square-root spellings are covered.

`Swap.emitted`, `SquareRoot.emitted`, `Swap.simulation` and
`SquareRoot.simulation` cover all register choices including aliases.
Given equal input values, they establish the output agreement and
preservation of each side's memory and other data registers. The 16-bit
proof additionally requires zero high bits for a Vint because the real ROLW
retains them. The general validator evaluates this effect even on malformed
inputs. Tests include a high-bit counterexample, incorrect signature, all
four swap variants and conversion of sqrt(144) back to int.

The wrapper built all seven modules explicitly plus root. The test file
passed and all 23 axiom reports used only the usual three axioms or a subset.
No external-world events or runtime calls have been added. Next address
inline memory operations and their interaction with alignment.

## 2026-12-14 — Memory operations

`MemoryOps.lean` proves the executable evaluator for all builtin-argument
constructors and the silent cases of the Asm memory builtin specifications.
The memcpy path checks size, alignment, non-overlap (or equal addresses),
readability and writability. Vload and vstore require a nonvolatile block,
so no observable volatile event is silently discarded.

`StringMoves.lean` models forward MOVSB, MOVSW and REP MOVSL per element,
using raw memory bytes and updating RSI/RDI and the repetition count.
`moves_copy` proves the exact same memory result as bulk loadbytes then
storebytes for positive counts, non-wrapping ranges and disjoint or identical
addresses. This proof also covers arbitrary pointer fragments. The model
assumes the SysV direction flag is clear. Byte and word register loads
preserve high bits and require a defined old integer. Typed memory accesses
still follow LCC alignment requirements. Some legal x86 executions can thus
remain outside this validator.

`Memcpy.lean` proves `LargeCopy.emitted` and `LargeCopy.simulation` for the
actual expander when RSI and RDI already hold the operands, the size is a
multiple of four above 32, and the count fits in 32 bits. At equal input
memory and data registers and non-wrapping addresses, a successful source
memcpy has a corresponding two-instruction execution with identical memory
and more-defined data registers. The generic byte-count remainder and the
small inline load/store path have executable regression coverage only.

The shared wrapper built all ten modules and root. All 29 axiom checks
stayed within the three standard axioms. `tests/AsmexpandProof.lean` passed
7-, 8-, 36- and 39-byte copies, self-copy, nonvolatile accesses, and negative
cases for overlap and alignment. Next run the validator on actual source
programs through the existing frontend and compiler.

## 2026-12-14 — Real frontend and compiler fixtures

`lake env lean --run tests/AsmexpandPrograms.lean --recursion` passed using
the shared wrapper. The harness uses LCC's configured preprocessor command,
`Pipeline.parse_c_file`, `compile_csyntaxTrace`, the real atoms and flags, and
`Asmexpand.expand_program`. It checks the post-expansion validator directly.
Nineteen selected sources in tests/c/01–24 met the 5,000-step bound and
returned the expected integer. The optional 08_recursion.c run with fib(20)
also passed at a 1,000,000-step bound. The longer test checks the agreement
of both runs without a separate expected-value assertion.

The two expected rejections passed. 14_strings_write.c invokes external
functions. For 19_bitfields.c, tracing the existing Asm semantics showed a
load of the uninitialized containing word, partial updates propagating
Vundef, then Vundef in RAX at the final PC. Both sides fail to produce an
integer. The validator correctly declines to certify this execution. This
is an abstract-semantic limitation, not evidence of a generated-code fault.
The remaining corpus was not assessed by this harness. The tests exercise
the implementations, and do not prove correctness of frontend stages.
The root build also passed. Next cover periodic silent executions.

## 2026-12-14 — Silent periodic execution and balanced stack blocks

`Cycle.check` takes a prefix length and period for each side. Prefixes use the
full respective interpreters. A positive period may use selected integer,
flag, label and branch operations. `period_step` proves these preserve memory,
and `repeats_sound` uses an exhaustive list of registers to recover state
equality. `Cycle.check_sound` uses coinduction to prove infinite silent
execution of both programs. For the actual successful expander with empty
hooks, `Cycle.expand_program_correct` establishes backward simulation when
the check passes. Programs with external interaction, changing memory in
the period or no suitable witness are outside this checker's scope.

`exitResult` now checks the last allocated block as well as its offset.
The expanded machine allocates a fresh stack once and disallows external
calls and further frame allocation. The constant-return family proof now
tracks allocation and stores to establish the stronger exit condition.

Using the shared wrapper, `lake build LCC.X86.AsmexpandProof.{StringMoves,Machine,MemoryOps,Frame,Memcpy,Builtins,Simulation,Relocation,ConstantMain,Cycle} LCC.X86.AsmexpandProof LCC`
and `lake env lean tests/AsmexpandProof.lean` passed. All 32 axiom reports
were within the three standard axioms. Tests accept an unconditional loop
and a two-iteration XOR cycle. They reject a wrong register value at the
same PC, a zero period, a store inside the period, and an invalid stack
block at the right offset. Next prove that arbitrary target execution cannot
change the identity of the final stack block.

## 2026-12-14 — Stack allocation and permissions

`Stack.lean` proves `exec_footprint` by cases over every instruction of
the expanded machine, and `star_footprint` by induction on arbitrary finite
executions. Memory contents can change but allocation and permissions are
preserved even across repeated string moves and stack calls.
`stack_invariant` proves the startup RSP block remains the last block,
with permissions exactly on the half-open range [0, stackSize).
`balanced_exit` identifies that block and initial and final offsets on
every execution reaching a target final state. Intermediate RSP values,
absence of stack corruption, and sufficient space for arbitrary source
runs are not implied.

The shared wrapper built `.Stack`, the parent, `.Cycle`, `.ConstantMain`
and root. `lake env lean tests/AsmexpandProof.lean` passed, including 36
axiom checks within the standard three. The stronger block check also
passed `lake env lean --run tests/AsmexpandPrograms.lean --recursion` on all
20 accepted programs and both expected rejections. Next establish
whole-program behavior results, including uniqueness on the target.

## 2026-12-14 — Exact behavior of accepted programs

`Behavior.lean` proves the expanded semantics is deterministic and
determinate. In any determinate semantics, a silent step cannot be
preempted by a competing observable step. This yields a unique program
behavior when a silent execution terminates or is infinite, even for the
ordinary source Asm semantics with its external choices.

`check_behaviors` and `Cycle.check_behaviors` prove that the whole set of
behaviors on both sides is respectively a singleton termination with equal
result or a singleton silent divergence. `behaviors_eq` gives the resulting
`ProgramBehaves` equivalence. These statements hold for any accepted pair.
The expander-success premise used in the simulation theorems still connects
the target to a particular expansion and establishes public symbols.

`targetRun_sound` and `targetRun_complete` connect the target interpreter to
terminating program behavior in both directions with sufficiently large fuel.
`check_mono` proves increasing a successful fuel bound preserves acceptance.
`check_excludes_cycle` proves the two checkers cannot both accept the same
pair. No completeness result is claimed for the source interpreter or either
whole-program checker.

The shared wrapper built `LCC.X86.AsmexpandProof.Behavior` and `LCC`.
`lake env lean tests/AsmexpandProof.lean` passed, with all 45 axiom reports
within the standard three. Next steps for unrestricted expansion include
an invariant through memory-writing bodies, runtime interactions, variadic
frames, remaining opcodes and unbounded non-periodic divergence.

## 2026-12-14 — Local spill and reload simulation

`FrameMatch.local_store` proves the mapped local slot is writable in both
frames, both subsequent typed loads produce the specified load results
and all saved links and return addresses are preserved. It allows different
stored values and all memory chunks. The proof derives target alignment
and non-overlap from the layout, a properly aligned slot off the saved
words, and writable, aligned, non-wrapping stack space.

`Spill.simulation` proves actual instruction execution for 32- and 64-bit
integer and floating-point spill/reload pairs and the two Many64 register
save forms. Equal initial operands give equal reloads. The destination
can alias the source but must differ from RSP. The resulting frame relation
is suitable for `leave_simulation`. The proof covers an immediate reload,
not arbitrary accesses to previously stored values, interleaved writes,
or a general correspondence between pointers into different frames.

The shared wrapper built all fourteen expansion modules and root.
`lake env lean tests/AsmexpandProof.lean` passed all six forms for a
padded frame. An unaligned slot and a slot overwriting the source return
address both failed the expected-result test. All 48 axiom reports
fit within `propext`, `Classical.choice`, and `Quot.sound`.
Next steps would be a memory injection across active frames and general
load/store preservation under that injection. The two optional validators
remain separate from the default compiler path.
