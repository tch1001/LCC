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

## 2026-12-14 · Calling conventions and frames

`Conventions1` ports the allocation preferences for Thumb and ARM, the
caller/callee register classes, EABI and EABI-HF argument placement (including
the base convention for variadic functions), and byte-order-sensitive register
and stack pairs. These are CompCert's internal pre-expansion argument
locations. The shuffles into the external ABI remain a separate stage.
For all signatures, proved result compatibility, pair properties, caller-save
status, argument compatibility and acceptability. Each placement step bounds
the stack words it uses between its input and output cursors.

`Conventions` instantiates the LCC backend argument-area proofs on the ARM
types, through the tail-call test. `Stacklayout` computes frame boundaries,
including mixed-width saves. Proved alignment, ordering of byte intervals
and total size bounds. This is arithmetic separation, without the memory
separation-logic theorem.

Explicit module builds passed, root passed (1,896 jobs), and
`lake env lean tests/ARM.lean` passed on mixed signatures, both byte orders,
variadics, aligned FP spills and frame layout. Printed axioms are a subset
of propext, Classical.choice and Quot.sound. No failing tests outstanding.
Next implement ARM-specific Mach and Asm and the pre-expansion code generator.

## 2026-12-14 · ARM Mach to pre-expansion assembly

`Mach` and `Asm` define ARM-specific functions and programs, with 32-bit
relocations and offsets. The physical register map is injective and excludes
SP, LR, PC and condition codes. `Immediate` and `Asmgen` implement CompCert's
ARM and Thumb2 arithmetic and memory immediates, operation, condition, memory,
stack, call, builtin and control-flow translation, including parent pointer
tracking, prologues, epilogues and the 32-bit code-length check. The available
entry point is `LCC.ARM.Asmgen.transf_program cfg p` on ARM Mach programs.

Proved continuation-based translation equivalent to recursive translation.
Proved signature, size, body and program transformation inversion properties.
`ImmediateProof` proves that ARM and Thumb decomposition reconstruct every
32-bit operand under OR, XOR, BIC, addition and subtraction for every
starting accumulator. These are algebraic and structural properties. They
do not yet prove instruction execution, immediate encodability, or simulation.

Explicitly built all five new modules and root (1,901 jobs).
`lake env lean tests/ARM.lean` passed, including complete small Mach program
translation, model-specific shifts, divide validation, VFP, parameter loads,
ARM vs Thumb2 addressing and immediate cases and axiom checks (only standard
axioms). No known build failures. Next define ARM32 values and instruction
execution, then prove the generated arithmetic sequences correct.

## 2026-12-14 · ARM operation and register instruction semantics

`Values` and `OpEval` supply 32-bit CompCert values (including symbolic
pointers and undefined values) and evaluation of all ARM operations. Floating
arithmetic uses the shared NaN/FMA policies in `LCC.Target.Float` from
`b11a9e0`. Proved comparison negation, memory independence where applicable,
and stack-relative and offset addressing laws.

`AsmEval` implements CompCert register-only execution with flag invalidation,
integer and VFP comparisons, signed and unsigned divide failures and clobbers.
`Asmgenproof1` proves execution of `loadimm`, `addimm`, `rsubimm`, `andimm`,
`orimm`, `xorimm` for all operands, continuations, register files, symbols
and pointer-validity predicates. Each consumes a nonempty sequence, advances
the PC at each instruction, gives the required destination value and preserves
all other integer and FP registers, including SP and LR when distinct from
the destination. Proved shift translation and float comparison test selection,
including unordered operands.

Built all five modules explicitly and root (1,906 jobs). ARM guards and axiom
checks pass. The first attempt at a joint operation/list match left symbolic
argument cases open. Splitting on the operation before the operands resolved
these proofs. No outstanding build failures. Next connect the register
semantics to byte-accurate loads and stores, control flow and fetch steps.

## 2026-12-14 · Byte memory, control flow and fetched execution

`Memory` connects ARM values to the shared target layout and codec
(`e47ff77`, `b8ac058` verbatim) and the original permission-checked byte
memory. Proved both value conversion round trips, exact signature agreement,
same-address store/load normalization, noninterference on disjoint addresses
and permission preservation. `Globalenvs` initializes globals and relocations.
`AsmSemantics` adds memory operations, jumps, calls, stack frame operations,
fetch, external and builtin rules, initial and final states, and an internal
interpreter. External calls remain an explicit relation. The interpreter
stops on external calls and builtins. `Asm.run_sound` turns any successful
run into a silent sequence in the defined step relation for every external
call relation.

`Asmgenproof` lifts the straight-line proofs to actual instruction fetch,
using the code length bound to exclude PC wraparound. A complete instruction
lemma connects `transl_op` on integer constants to operation evaluation,
silent steps and register preservation. `ProgramProof` proves successful
whole-program translation preserves symbol environments and initialized
memory and maps each source function block to its translated definition.

Explicit builds passed for the seven new modules, and root passed (1,913 jobs).
`lake env lean tests/ARM.lean` passed, with actual translated programs
executing through initial memory, frame allocation and release, direct calls,
conditional branches, integer spills and global pointer loads in both byte
orders. Axiom checks remain within the standard set. No outstanding build
failures. Next prove execution across function boundaries and the Mach step
simulation. Instruction expansion, printing and the C-to-Mach path remain
outside this layer.

## 2026-12-14 · Mach semantics and call protocol

Ported the Mach small steps, initial and final states and well-formedness
results to the ARM memory, argument and operation model. Added an explicit
block index to `AtCode` so execution is tied to a particular function block
even when two functions have identical code. Proved the individual simulation
cases for entry, return, caller resumption and direct and indirect forms of
call and tail call. This includes the scratch register and large-offset
paths for saving and restoring LR, preservation of the parent-frame cache
when the generator claims it, and agreement of the actual BL continuation
with every valid Mach return offset. The offset exists for any such reached
translated call. General syntactic existence for unreachable calls remains
open.

`Match` uses equal memory and allows assembly registers to be more defined.
These cases do not yet cover stores of undefined values, which in general
require memory extension, or arbitrary external calls. Initial and final
states match for any successful translation. The five affected modules and
root built (1,917 jobs). The test suite includes translated nested indirect
calls followed by both forms of tail call. All guards and axiom checks
passed. Next integrate arithmetic and prove finite execution simulation for
a stated class of internal programs. Full Mach simulation and earlier and
later compiler stages remain open.

## 2026-12-14 · Finite execution preservation

`CoreOp.correct` proves register correspondence and straight-line execution
for 48 forms of arithmetic, shifted operands, moves, floating-point arithmetic,
constants and address calculations, including inputs with undefined values.
`core_termination_preserved` composes this with the call protocol. Its
premises are successful translation, the syntax restriction `CoreProgram`
and a finite Mach execution from initialization to an exit code. The
conclusion is silent execution from actual ARM initialization to that same
exit code. It uses the standard Mach and pre-expansion ARM step relations
and an arbitrary external-call relation. The syntax restriction excludes
external functions and allows those operations, labels, calls, tail calls
and returns. It does not include arbitrary control flow, explicit memory
instructions or builtins.

`CoreExample` proves successful compilation and constructs the source run
for a family of multiply-accumulate programs, for every pair of 32-bit
constants and every ARM configuration. The proof includes stack allocation,
stores and loads of parent SP and LR and frame release. The simulation
theorem then gives `Affine.run_asm` for all inputs. No evaluation fuel,
source execution, target execution or compilation hypotheses remain in
this example. Smoke tests cover modular overflow in both byte orders.
Three explicit module builds, root (1,920 jobs) and the ARM guards and
axiom checks passed. Next extend the core by proving memory accesses.

## 2026-12-14 · Explicit memory operations

`AddressProof` proves effective address agreement for every successfully
translated load and store in all four addressing modes. `AccessProof`
lifts these results to `Mload`, `Mstore`, `Mgetstack`, `Msetstack` and
`Mgetparam`. It covers direct and large offsets, integer and floating-point
memory accesses, both parent-frame cache paths and preservation of that
cache on stack stores. Loads use the actual byte memory. The store lemmas
require a defined source register, so equal memory continues to hold.

`core_termination_preserved` now includes all three load forms.
`memory_termination_preserved` extends that result to stores assuming
`StoresDefined` for the initial Mach state. This invariant concerns
reachable source store instructions only. It is needed because the target
register may hold a more defined value when Mach is undefined, and the
current match relation requires identical memories. Generalizing to memory
extension remains open. `CoreProgram.of_defs` reduces static membership
to checking the original list of program definitions.

All four affected modules built explicitly and root passed (1,922 jobs).
Tests included static membership of the global pointer load example and
execution of translated shifted-index stores and cross-frame parameter
loads in both modes. All guards and axiom checks passed. Next connect
translated label lookup to the fetched semantics.

## 2026-12-14 · Labels, offsets, jumps and jump tables

`LabelProof` and `CodeTail` establish that every successfully translated
instruction has its continuation as a suffix and can introduce only the
source label. These structural results apply to the full instruction set.
`return_address_exists` now covers arbitrary call sites, even unreachable
ones. `BranchProof` connects the first matching Mach label to the actual
assembly label position, using the code size check to rule out wraparound.
Both termination theorems now include `Mgoto` and `Mjumptable`. Explicit
builds and root passed (1,925 jobs). The tests check first-match behavior
with duplicate labels, table selection and an out-of-bounds stuck state.
Axiom checks passed. Next prove conditional branch execution.

## 2026-12-14 · Conditional branches

`CompareProof` proves the ARM flag tests implement signed integer and
unsigned integer or pointer comparisons whenever the source comparison
succeeds. `ConditionProof` covers every condition, including register,
shifted-register, immediate, negated immediate, loaded constant,
single-precision and double-precision forms. Both taken and untaken branch
cases now compose into the termination theorems. No extra restriction was
placed on the condition, address or operands. The four modules and root
(1,927 jobs) built successfully. The ARM suite includes backward branches,
overflow, immediate selection, comparison with a one-past pointer and an
unordered floating-point comparison. All guards and axiom checks passed.
Next extend the operation cases beyond the current 48 forms.

## 2026-12-14 · Complete operation simulation

`ArithmeticProof`, `ConversionProof`, `SelectProof` and
`OperationSimulation` remove the operation restriction from both termination
theorems. `transl_op_correct` applies to every successful translation and
source evaluation. The remaining cases include signed 8- and 16-bit casts,
truncating shifts, hardware and software division, integer/float conversions,
comparison results and conditional moves. The proofs account for clobbered
registers and selections in which the comparison yields no Boolean.
Malformed operand lists and residual long operations are ruled out by the
actual translation result.

All six affected modules built explicitly. Root passed (1,931 jobs), as did
92 guards and the axiom checks. `memory_termination_preserved` now covers
all internal programs without builtins whose explicit stores consume
defined values. Next remove the latter condition by lifting simulation to
memory extension. The main open areas remain external calls and builtins,
infinite execution, the earlier compilation path and post-expansion output.

## 2026-12-14 · Memory extension and unrestricted internal execution

`MemoryExtension` proves that encoding, decoding, loads, stores, allocations
and frees respect refinement of Mach values, including pointer fragments,
with identical permission maps. `ExtendedState` tracks this relation through
the source and target states and proves saved frame links and return
addresses stay defined. The simulation now permits copying an undefined
source value from a register to memory and reading it back with a more
defined result in assembly.

`core_termination_preserved` supersedes the conditional store theorem.
Only successful translation, internal functions, absence of builtins and
the terminating Mach execution remain as premises. The new tests exercise
storing the undefined R12 on entry, when the assembly register contains
the cached parent SP. Five explicit builds and root (1,933 jobs) passed,
as did 94 guards and the axiom checks. Next extend the trace relation to
builtins and external functions under an explicit compatibility hypothesis
on external calls.

## 2026-12-14 · Finite trace preservation for full ARM Mach

`ExternalArguments` and `ExternalProof` transport builtin expressions,
register and stack arguments, paired longs, caller-save clobbers and
results through the register and memory refinement relations.
`termination_preserved` applies to every successfully translated Mach
program and finite terminating execution. The assembly execution has the
same event trace and exit code. The one additional premise
`ExternalCompatible` concerns the external-call relation alone. It must
preserve observations and related results under argument and byte memory
refinement with identical permissions. No concrete C runtime or operating
system semantics is assumed to satisfy this without proof.
`core_termination_preserved` continues to apply without this premise for
internal programs without builtins.

The test suite proves a nonempty syscall trace for an external function
returning an arbitrary word, including compatibility of its external
semantics. Five modules and root (1,936 jobs) built, and the ARM suite and
axiom checks passed. Next strengthen the step theorem with a decreasing
measure on return stutters and connect it to the common forward simulation
framework.

## 2026-12-14 · Forward simulation in the common framework

Strengthened the internal step proofs to produce at least one real
assembly transition except on Mach caller resumption. The latter strictly
decreases a natural-number measure. This rules out infinite target
stuttering even on jumps to the current instruction. `Smallstep` embeds
event payloads in the common trace type, with a proof of injectivity for
all ARM traces. Only exported event offsets are widened. The symbol
projection agrees on lookup, public names, volatility and fresh block.
Memory and processors retain native ARM offsets.

`Asmgen.transf_program_correct` now proves LCC's
`Smallstep.ForwardSimulation` for successful ARM Mach-to-pre-expansion
assembly translation given `ExternalCompatible`. The corollaries
`safe_behavior_preserved` and `behavior_improved` apply to all behaviors,
including divergence and infinite reactions. `internal_program_correct`
needs no external assumption when the source definitions contain no
external functions or builtins. Both simulation theorems are instantiated
in the ARM tests. Twelve explicit module builds, root (1,938 jobs), tests
and standard axiom checks passed.

Open work includes a concrete external environment, the ARM path from C
through the earlier compiler stages, assembly expansion, printing and
object emission. The x86-64-only driver remains unchanged.

## 2026-12-14 · Physical calling convention moves

`Asmexpand.fixup_arguments` and `fixup_result` emit the concrete EABI and
EABI-HF register moves for both byte orders, including the base ABI for
variadics. Incoming shuffles reverse outgoing order. For EABI this also
reverses independent copies that upstream emits in forward order.
`argument_locations` proves their plans cover exactly the VFP argument
registers identified by `loc_arguments`. A free double and at most one
free odd lane implement hard-float packing. First-free and ordering
proofs cover all signatures. `arguments_correct` and `results_correct`
prove the emitted moves copy every planned 32-bit lane and preserve all
other lanes in an explicit aliased S/D register model. `call_roundtrip`
proves packing followed by unpacking preserves every planned argument
lane for arbitrary initial bits.

Four explicit modules, root (1,942 jobs), ARM tests (104 guards) and
standard axiom checks passed. This is a separate register-copy theorem.
Full post-expansion instruction semantics and integration with the
pre-expansion simulation are open. Next implement frame, call and builtin
expansion, then assembly printing and cross-assembler tests.

## 2026-12-14 · ARM expansion and frame execution

`Asmexpand.expand_program` lowers frames, calls and returns and routes
inline, volatile, memcpy and annotation builtins. It reserves fresh
labels above all original branch and jump-table references. Malformed
memory and frame operands, unknown builtins and nonvariadic va_start take
error paths. The expansion emits VFP for aligned eight-byte copies.
Literal loads remain symbolic until printing. Inline assembly, debug
and annotation records survive as directives.

`allocate_correct`, `release_correct` and `frame_roundtrip` cover every
successful expansion of the named frame operations, including offsets
above 4095 and the variadic argument save area. The straight-line model
shares the ARM arithmetic semantics and uses a total stack of words
indexed by physical 32-bit offsets. The setup theorem gives the exact
new words and register effects, and teardown only requires SP and the
saved link. This leaves byte-level permissions and aliasing open.
Neither builtin expansion nor the entire expanded program has a
simulation theorem.

Four explicit modules, root (1,946 jobs), ARM tests (120 guards) and
standard axiom checks passed. Next implement assembly output, constant
placement and cross-assembler tests without changing the main driver.

## 2026-12-14 · Linked and emulated ARM output

`TargetPrinter.emitMach` translates ARM Mach through Asmgen and expansion
to GNU unified assembly. It accepts an explicit symbol table. The emitter
handles ARM, Thumb2, VFP, calls, jump tables, CFI, variables and global
relocations. It places each literal behind a branch with local numeric
labels. It rejects inline assembly, unsupported symbol spellings,
unexpanded frame operations and unexpected builtins. It emits only a
comment for annotations and omits debug records. This is an experimental
API. Real frontend symbol tables, sections and debugging metadata are
still open. Model feature and operand legality depend on the generated
inputs and assembler. The production driver is unchanged.

`words64_image` proves word order agrees with the target memory image,
and `inverse_correct` proves complementarity for hardware flag bits.
`emitMach_boundary` identifies the verified pre-expansion simulation
and proves the connection to the precise expansion and printing results.
It gives no semantic guarantee after expansion or for object bytes.

Built `LCC.ARM.TargetPrinter`, `PrintAsm`, `PrintAsmProof` and root
(1,949 jobs). The ARM suite (130 guards) and standard axiom checks passed.
Run `LEAN_JOB=../lean-job tests/arm-smoke.sh` in this worktree, or
`tests/arm-smoke.sh` with normal Lake access. Clang 19, LLD 19, Python 3,
pyelftools and Unicorn 2.1.2 assembled, linked and ran all 32 valid
model/mode/ABI/endian combinations. The host's default LLD 14 produced
an incorrect big-endian R_ARM_ABS32 addend for the global load test.
The harness uses LLD 19, BE32 on ARMv6 and BE8 on other big-endian
models. It checks ELF class, byte order, flags, Thumb symbol bits,
return to LR and SP restoration. All 256 calls passed, covering
multiply-accumulate, large frames, global loads, switch dispatch, saved
variadic arguments, memcpy, mixed precision and an inter-function NaN
payload round trip. Unicorn executes a generic application CPU with
VFP enabled. This tests the generated samples, without establishing
availability of VFP on every physical chip or whole-program correctness.
No OS or C runtime is linked.

Next move the source boundary earlier through Linear and stack layout.
Full post-expansion simulation, runtime semantics, the rest of the ARM
frontend and backend and driver integration are still open.

## 2026-12-14 · Linear stack packing

Added the Linear syntax, executable Lineartyping checker, callee-save
and slot bound inference, Stacking translation and `emitLinear` entry
point through the experimental GNU printer. Stack offsets use 32-bit
pointers throughout. Bounds include nested builtin arguments, clobbers
and ABI-specific outgoing areas. The callee-save set is enumerated in
register-index order.

Proved bound coverage, label lookup, frame-header separation and
alignment, simplified store equality and load refinement. For any
successfully translated function, writable frame and typed initial
registers, `Stacking.callee_save_roundtrip` proves that the real Mach
steps save the designated registers and can restore them from
arbitrary subsequent register contents. `save_correct` additionally
preserves disjoint reads and permission maps. `restore_correct` works
with any memory satisfying the saved-word invariant. These results
use ARM byte memory. The separate `emitLinear_boundary` statement
still locates the whole-program simulation at Mach to pre-expansion
assembly. Linear operational semantics and the complete Stacking
simulation with stack memory injection are outstanding.

Five explicit modules built, along with root (1,954 jobs). The ARM
suite passed with 141 guards and only standard proof axioms.
`LEAN_JOB=../lean-job tests/arm-smoke.sh` passed all 288 emulated calls.
The added Linear fixture allocates a local slot, uses R4 and D8 and
checks that each physical callee-saved register survives intact.
Next formalize the ARM location-map and Linear step semantics and prove
the stack injection relation. The C frontend and earlier lowering
stages, post-expansion semantics and production driver remain open.

## 2026-12-14 · Linear operational semantics and stack steps

Added ARM location algebra with overlap invalidation and typed slot
normalization. `Linear.Step` covers all instruction forms, call and
return, builtins, external calls and stack allocation. The common
small-step adapter uses the existing ARM trace and symbol projections.

`Stacking.SlotMatch` relates register contents and valid local and
outgoing slots to the actual ARM stack block. It allows refinement
of undefined values. Proved initialization on allocation, aligned
disjoint intervals separated from the frame header, read/write
preservation including overlap, register clobbers and builtin result
updates. `outgoing_to_incoming` derives the incoming parameter relation
from the caller's outgoing area and a call site. `setstack_preserved`
and `getstack_preserved` match the corresponding checked Linear steps by
one real Mach step. They assume an existing matching frame, membership
of the instruction in checked code and, for reads, the caller link and
parameter and function lookup invariants. These are local step results.
The relation does not yet track relocation of pointers into stack data
or the rest of the call stack.

All 64 ARM modules were built explicitly. Root passed (1,957 jobs).
`tests/ARM.lean` passed 148 guards and 123 axiom queries, including
three with no axioms and the rest using only propext, Classical.choice
and Quot.sound or subsets. The original proof-source scan passed (157
modules), as did the same scan with the queue seeded by the eight ARM
root imports (95 modules). The linked suite passed 288 calls again.

Next extend the relation to memory injections for the shifted Cminor
data area and source pointers, prove frame entry/exit and preservation
across calls, and complete Linear-to-Mach simulation. General earlier
lowering from C, external runtime instances, physical expansion and
binary correctness and production driver integration remain open.
The first integration run selected `a751c2a` before the two Linear
commits. The [updated integration](PostParity-integration.md) includes
both changes through `b837c17`.
