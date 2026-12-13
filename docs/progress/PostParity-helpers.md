# Post-parity x86-64 Linux runtime

## 2026-12-14 — scalar conversions

`LCC.Runtime.Conversions` models the arithmetic in the SysV versions of
`runtime/x86_64/i64_{utod,utof,dtou}.S`. `utod_builtin` and `utof_builtin`
prove both outputs for every 64-bit word, including conversion to single
without intermediate rounding to double. `dtou_builtin` proves the
double-to-unsigned implementation whenever LCC assigns an unsigned result.
LCC's Flocq semantics supplies the signed conversions and floating-point
instructions with round-to-nearest-even arithmetic. The 2^63 threshold was
proved from its literal bits. The high branch uses a separate exact
subtraction proof because the existing 32-bit bias theorem needs a threshold
at most 2^53.

`lake build LCC.Runtime.Conversions LCC` succeeded (1,890 jobs).
`lake env lean tests/RuntimeConversions.lean` passed all ten boundary tests.
All three builtin theorems report only `propext`, `Classical.choice` and
`Quot.sound`. No failing commands remain. At this checkpoint these are
arithmetic results only. Next prove the byte-level branches and ABI results
against the SysV external-call step. The library, linker and physical
machine remain outside the compiler theorem.

## 2026-12-14 — conversion leaves and the external step

`Image.fetch` decodes the constrained x86-64 register and branch forms and
resolves signed RIP-relative displacements to little-endian data. `check`
checks every instruction boundary, both branches and the resolved operands.
`run` executes the fetched instructions. The validation schedule supplies
no instructions to it. `invoke` runs through RET using a real `Mem.loadv`
at RSP. For a checked image and a defined scalar input, `invoke_correct`
and `invoke_after_push` give an actual `Asm.Step` through the matching
`EF_runtime`, with silent trace, unchanged post-CALL memory and pointwise
`Val.lessdef` on all registers. The latter theorem derives the return
load from a successful saved-PC store and proves memory unchanged outside
its eight-byte slot.

The proof starts at a resolved symbol with a post-CALL stack. The abstract
entry hides its return-address slot by popping RSP and setting RA. This is
a local step theorem. It does not identify the code block with ELF bytes,
prove a caller simulation, establish hardware semantics, or cover undefined
casts. The model uses LCC scalar floating point, tracks only live flags,
and assumes the byte slices correspond to the loaded image.

- `lake build LCC.Runtime.Leaf LCC.Runtime.Call LCC` passed (1,892 jobs).
- `lake env lean tests/RuntimeConversions.lean` passed the ten boundary
  tests and five standard-axiom checks including both ABI theorems.
- `RUNTIME=/home/degen2/lcc/runtime python3 tests/runtime-linked.py`
  used two placements of read-only data, testing both displacement signs.
  Six linked slices passed and ten damaged candidates were rejected, all by
  `decide +kernel`. Host linking and extraction are regression infrastructure.
- No failing commands remain. Next relate the SysV variadic layout to
  `Asmexpand.next_arg_locations` and `loc_arguments_elf64`, then prove
  cursor loads/stores. These helpers use the external-function fallback
  because the builtin lookup table defines no semantics for them.

## 2026-12-14 — SysV va_list and argument fetch

`LCC.Runtime.VarargLayout` proves backend/expander agreement on arbitrary
lists of machine types. `next_eq` relates register and stack word counts to
`Asmexpand.next_arg_locations`. `placement` and `first_vararg` relate the
next locations after an arbitrary fixed prefix to `loc_arguments_elf64`.
`frame` proves the save area aligned and disjoint from the end of a frame
of at least eight bytes. `fixup` proves the emitted vector count. `va_start`
identifies the exact eight instructions emitted when both stack
displacements fit the signed immediate.

`LCC.Runtime.Vararg.fetch_correct` proves successful execution, the value
returned, maintenance of the four-field cursor and `Mem.unchanged_on`
outside the 24-byte object, for any valid position, represented writable
cursor and argument in its assigned slot. The executable model uses
`Mem.loadv/storev`, AP offsets 0/4/8/16 and unsigned tests against 48/176.
The int32 overflow load checks full qword readability and uses the
little-endian low word. Composite is the runtime's by-reference tail call
to int64. No native aggregate ABI or upper register bits are claimed.

`lake build LCC.Runtime.VarargLayout LCC.Runtime.Vararg LCC` passed
(1,894 jobs) and `lake env lean tests/RuntimeVararg.lean` passed six axiom
checks (subsets of the three standard axioms), the mixed memory test,
an invalid pointer and a stack-count test. A kernel recursion failure in
the first monolithic fetch proof was resolved by separate path lemmas.
No failing commands remain. Next establish cursor initialization, save
register behavior and checked encodings. Vararg functions are absent from
the builtin table so a general external-step theorem will additionally
require a concrete semantics for their external calls.

## 2026-12-14 — va_start execution

`LCC.Runtime.X86.Vararg.expanded_start_correct` in
`LCC.Runtime.VarargStart` combines the actual va_start emitter with
straight-line execution via `Asm.exec_instr`. Given a variadic signature,
direct displacement checks, a stack pointer, RDX pointing to a 24-byte
writable object and the fixed parameter count, it proves all instructions
execute, establishes `Cursor` at the fixed-parameter boundary, and preserves
memory outside the cursor plus all integer and vector registers except
RAX. It does not prove instruction fetch from the enclosing function,
signal behavior, emitted byte correspondence or a source-level semantics
for the va_start builtin.

`lake build LCC.Runtime.Vararg LCC.Runtime.VarargStart LCC` passed
(1,895 jobs). `lake env lean tests/RuntimeVararg.lean` passed including
the seventh axiom check. No failures remain. Next prove register save
memory effects, then connect the saved slots to argument fetch.

## 2026-12-14 — saving incoming arguments

`LCC.Runtime.SaveRegs` models __compcert_va_saveregs using R10 as the base
and the low byte of RAX as the branch input. On a 16-aligned writable
176-byte area and a count in 0…8, `save_correct` proves success, equality
of the saved scalar values to the GP/SIMD register inputs and
`Mem.unchanged_on` at every untouched address. The proof checks the
offsets, widths and disjointness of both schedules and inducts over their
actual stores. The scalar model records high SIMD lanes and the upper
bytes of narrow integers as unspecified. It does not identify those
unmodeled bits or model concurrent observations between stores.

`lake build LCC.Runtime.SaveRegs LCC` passed (1,896 jobs).
`lake env lean tests/RuntimeVararg.lean` passed, including all eight
axiom checks, register and stack tests, zero/nonzero AL and an AL wrap
test. No failures remain. Next join the saved-slot proof to the expansion
and retrieval proofs, then check runtime byte encodings.

## 2026-12-14 — composed variadic argument proof

`LCC.Runtime.VarargCall` proves that the machine register chosen by
`loc_arguments_elf64` is saved at the offset consumed by its va_arg helper,
including when the first vector argument is variadic. `first_fetch` threads
LCC memory from the save routine through the eight instructions actually
emitted for va_start and the first fetch. The retrieved result equals the
compatible incoming register or stack value. The final cursor is advanced
and memory outside the two write areas is preserved.

The input premises are explicit. They include the vector count from the
full argument list, R10 and the later RSP/RDX assignments, writable aligned
save storage, disjoint writable cursor storage, an incoming value of the
right kind, a readable nonoverlapping spill slot for stack arguments, and
the direct-displacement checks. This is local composition with separate
register maps at the prologue and va_start site. It does not simulate the
intervening function body.

`lake build LCC.Runtime.SaveRegs LCC.Runtime.VarargCall LCC` passed
(1,897 jobs). `lake env lean tests/RuntimeVararg.lean` passed, including
ten axiom checks. No failures remain. Next connect byte-level validation
to the variadic algorithms.

## 2026-12-14 — checked variadic bytes

`LCC.Runtime.VarargBytes` recognizes the two-basic-block fetch routine
shape, decoding the field offsets, limit, addressing modes, widths, stride
and writeback from text. JAE must point at the second block. A tail JMP
must resolve by signed displacement to the candidate int64 symbol.
The save decoder reads six GP stores, TESTB/JE, eight MOVAPS source
registers and disp8/disp32 addresses and checks the jump to RET. The
executors use those decoded operands. `runFetch_eq` and `runSave_eq`
prove the validated computations coincide with the proven algorithms.
`checked_first_fetch` uses both in the composed theorem. This remains a
scalar, memory-level model through each RET. It does not yet present
a fetch result in caller registers or choose an external-function model.

`lake build LCC.Runtime.VarargBytes LCC` passed (1,898 jobs).
`lake env lean tests/RuntimeVararg.lean` passed twelve axiom checks and
the memory regressions. `RUNTIME=/home/degen2/lcc/runtime python3
tests/runtime-linked.py` accepted all eight helpers at both placements
and rejected 20 altered slices or missing/corrupt data views by
`decide +kernel`. No failures remain. Next connect the names and
signatures to C2C and make the vararg external-call boundary explicit.

## 2026-12-14 — declarations and variadic return ABI

`X86.add_helpers` in `LCC.Runtime.Declarations` proves the actual
`C2C.add_helper_functions` succeeds for arbitrary state and input globals,
preserves diagnostics and produces all seven declarations with the exact
external names and signatures. It does not prove uniqueness, preservation
of declarations by later passes or final symbol assignment.

`LCC.Runtime.VarargABI` executes a checked retrieval and loads its return
address after the cursor update, using a readable disjoint stack slot.
`call_correct` proves the scalar result, restored RSP and PC, memory
framing, and pointwise register refinement. `step_iff` characterizes the
remaining assembly-step obligation for any `ExternalCalls` instance.
`dispatch` proves that all four names fall through to that instance. There
is no new assumption assigning that model a particular behavior. Defining
a lawful external-call instance and proving full caller and loader
simulations remain separate tasks.

`lake build LCC.Runtime.Declarations LCC.Runtime.VarargABI LCC` passed
(1,900 jobs). Both RuntimeVararg and RuntimeConversions Lean tests passed,
including 21 axiom checks with only subsets of the three standard axioms.
The linked regression again accepted 16 and rejected 20 candidates. A
kernel recursion error when rewriting the whole call was eliminated by a
separate execution lemma. No failures remain. Next prove the generated
Pallocframe instructions that call the eighth symbol and pass R10.

## 2026-12-14 — saveregs expansion and nested CALL

`Vararg.allocframe` proves the actual SysV `Asmexpand.expand_instruction`
output for a variadic frame of at least eight bytes whose aligned full
size fits a signed 32-bit immediate. This is the site that interns the
eighth symbol. `setup_correct` executes the emitted prefix and derives
R10, RSP and preservation of AL and argument registers. The scalar setup
model provides SUBQ and metadata handling for the two instructions with no
pre-expansion Asm semantics. PC counts instructions. LEAQ uses the existing
`Asm.exec_instr` semantics.

`Vararg.callSave_correct` proves a checked helper pushes, preserves and
reloads the nested return PC, restores RSP, saves the expected scalar
contents and preserves memory outside its two write intervals. It starts
with one aligned writable stack interval, deriving store success and
separation of the two areas. It assumes the supplied image is the resolved
callee at this site. The local instruction PC is not a linked-byte address.

`lake build LCC.Runtime.VarargCall LCC.Runtime.SavePrologue
LCC.Runtime.SaveCall LCC` passed (1,902 jobs). Both Lean regressions
passed with 25 axiom checks, all subsets of the standard three axioms.
The linked test again accepted 16 and rejected 20 candidates. New
execution tests on both save images check a full stack return, an absent
nested slot, and a misaligned SIMD base. No failures remain. Next compose
the prologue with the stack chain store and establish saved-slot contents
after that store.

## 2026-12-14 — executing the expanded variadic frame

`LCC.Runtime.SaveFrame` combines setup, nested call and the two trailing
stack-chain instructions. `Vararg.prologue_correct` proves execution of
the exact emitted Pallocframe list from entry PC, vector count, stack
and image premises. It derives both the link slot content and RAX using
modular target pointers. It proves all saved argument values survive the
link store and frames untouched memory. The link offset must be aligned
and below the save area. Symbol resolution and matching the stack to a
pre-expansion Asm memory injection remain outside this theorem.

`lake build LCC.Runtime.SaveFrame LCC` passed (1,903 jobs), both Lean
regressions passed with 26 standard-axiom checks, and the linked test
passed including six new complete-prologue runs across two images. A
parser error in the generated test was fixed by moving its dummy symbol
interner to a private instance. No failures remain. Next connect the
prologue output directly to the va_start and checked-fetch theorems.

## 2026-12-14 — from the incoming stack to the checked first argument

`Vararg.frame_first_fetch` combines both emitted fragments and both
checked runtime images on one stack. It derives R10 and the save base,
the va_start displacements, the local cursor's writable fields and the
preservation of incoming spilled arguments. It proves the returned scalar
equals the incoming argument and the updated cursor has advanced, with
no changes outside the frame and its nested return slot.

The assumptions include a variadic fixed signature, the incoming scalar
in the assigned register or stack position, the full AL count, an aligned
writable stack, link and cursor placements, a PC and direct displacement
bounds. The result is a local composition. It explicitly sets RDX to
the cursor at the va_start site and passes that pointer to the retrieval
body. No arbitrary function body, intervening retrieval CALL, linking
or global external semantics is inferred from these assignments.

All 15 runtime modules and `LCC` built explicitly (1,904 jobs).
`tests/RuntimeConversions.lean`, `tests/RuntimeVararg.lean` and
`tests/RuntimeExecution.lean` passed with 30 axiom checks using subsets
of `propext`, `Classical.choice`, `Quot.sound`. The linked test accepted
16 candidates, rejected 20 damaged ones, and passed 28 execution checks.
These include all four retrieval kinds using both the last register and
the third spill slot, with real expansion at both placements. No
failures remain. Next generalize retrieval to mixed sequences and connect
caller and loader interfaces after the relevant stages are integrated.

## 2026-12-14 — mixed sequences of arbitrary length

`LCC.Runtime.Sequence` executes lists of requested argument kinds on one
evolving cursor. The executor has no access to expected values or the
incoming caller state. `sequence_correct` proves success, the original
value list in order, the advanced cursor and framing outside that cursor
by induction over incoming argument placements. The vector count can
include additional arguments left unread. `frame_fetches` composes this
proof with the whole variadic prologue and va_start. `frame_first_fetch`
is now a corollary. As before, the placement, image, scalar ABI and local
composition assumptions in the preceding section apply.

All 16 modules and root built (1,905 jobs) and the three Lean test files
passed including 32 standard-axiom checks. The linked test accepted 16
candidates, rejected 20 and passed 32 execution checks. The new sequence
tests exhaust both register banks before four mixed overflow reads.
Truncating the last int32 slot to four readable bytes correctly fails at
the physical qword load. No failures remain. The next caller-side step
is to derive the AL count from actual fixup execution at the call site.

## 2026-12-14 — direct caller and outer return slot

`LCC.Runtime.Caller` starts before the direct call with no assumed AL or
R10 value. `expand_caller` checks the two emitted instructions.
`caller_correct` executes both via `Asm.exec_instr`, pushes RA on the
physical stack and derives the entry PC and count. `caller_fetches`
resolves the callee's first instruction in `Genv`, executes the full
prologue, local va_start and arbitrary checked retrieval sequence, and
proves the outer PC remains readable after every requested value is
returned. Nothing outside the interval including both return slots and
the frame changes.

Assumptions include agreement of the projected caller and callee types
with the arguments, the global symbol and first function instruction,
caller-supplied scalar arguments in the assigned locations, writable
stack, direct displacement and object layout bounds, and helper images
resolved at the specified runtime sites. The result composes local
fragments, with the cursor explicitly supplied to va_start and the
retrieval bodies. It does not assert arbitrary intervening code, a
source-level variadic external model or hardware execution.

All 17 modules and root built (1,906 jobs). All three Lean regressions
passed including 35 axiom checks, all subsets of the standard three.
The linked regression again accepted 16 candidates, rejected 20, and
passed 32 executions. The argument tests now begin at the direct caller
with RAX initially undefined, resolve the actual first instruction,
execute the prologue and check the outer PC after the retrievals. No
failures remain. Integration work includes deriving image correspondence
from linked symbols, relating the stack to the expander lane's physical
machine, and defining a lawful variadic external-call model.
