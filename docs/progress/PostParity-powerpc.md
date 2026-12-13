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

## 2026-12-14 — Stack layout

`PowerPC.Stacklayout` computes the EABI frame from nonnegative bounds and
the list of saved registers. It preserves the reserved 8 bytes, places the
return address in the current frame and rounds frame size up to 16 bytes.
`frame_env_separated` proves the permission split with LCC's separation
logic. It concerns abstract byte intervals and does not assert that LCC's
x86 memory encoding is a PowerPC implementation.

`lake build LCC.PowerPC.Stacklayout LCC.PowerPC LCC` passed (1896 jobs).
`lake env lean tests/PowerPC.lean` passed. Separation and alignment each
depend only on propext and Quot.sound. No outstanding failures. Next
implement word-level instruction semantics and a Cminor leaf-function
compiler with concrete EABI parameter and return registers.

## 2026-12-14 — Cminor leaf code generation

`LCC.PowerPC.Leaf.compile` accepts functions of zero to eight EABI Xint
arguments and Xint result, an empty frame, no locals, and one return
expression. Supported expressions are parameters, 32-bit literals,
8/16-bit integer casts, integer negation, complement, addition, subtraction,
multiplication and bitwise AND/OR/XOR. Unsupported expressions and
insufficient free caller-save registers fail. This is a direct partial
Cminor compiler, independent of the x86 RTL pipeline.

`Leaf.compile_correct` proves for any successful translation, incoming GPR
words, source memory and global environment that running the instructions
preserves the low word of every GPR outside R3–R12 and produces in R3
the exact value of a silent `Cminor.EvalFuncall` using the argument
registers. `Leaf.abi` connects these registers with `loc_arguments` on
all nine configurations. The proof constructs the source evaluation and
its memory allocation/free. It does not require successful source
evaluation as a premise. It uses [ExternalCalls] as in Cminor. The local
assembly semantics projects to GPR low words. No accepted instruction
reads carry, CR, memory, or a high register half. Calls, memory,
64-bit arithmetic, floating point and whole-program semantics are outside
this result. Body execution stops immediately before return to LR.

Explicit builds of `LCC.PowerPC.Asm`, `Asmgen`, `Leaf`, `Leafproof`,
`LCC.PowerPC` and `LCC` passed (1900 jobs). `lake env lean tests/PowerPC.lean`
passed. The expression and call theorems depend only on propext,
Classical.choice and Quot.sound. The immediate, binary selection and EABI
theorems use only propext and Quot.sound. No outstanding failures. Next
add a big-endian encoder with a checked inverse, text printer and
external assembler comparison.

## 2026-12-14 — Instruction bytes and independent assembly test

`Encoding.emit` encodes the D, X and XO instruction subset and appends blr.
`parse_emit` proves roundtrip for all code, and `compileBytes_correct`
proves the source-call and preservation result from the emitted bytes under
the local decode-and-run semantics. This is a statement about LCC's decoder
and low-word instruction semantics. It is not an ISA validation, a linked
object file or execution on hardware. The GNU printer fails closed on Diab.

Explicit builds of `Encoding`, `Encodingproof`, `TargetPrinter`, `LCC.PowerPC`
and `LCC` passed (1903 jobs). `lake env lean tests/PowerPC.lean` passed with
standard Lean axioms only. `bash tests/powerpc-asm.sh` emitted 272 identical
bytes via LLVM and the direct encoder, including each instruction family,
GPR 0 and 31, signed/unsigned boundary immediates and a compiled Cminor
expression. No outstanding failures. Next lift this result to Cminor
program behavior and a guarded Csyntax path.

## 2026-12-14 — Guarded Csyntax path and execution tests

`PowerPC.Compiler.compile` accepts a shared PowerPC target and typed integer
main with no variables, calls, or data definitions. It invokes SimplExpr,
SimplLocals, Cshmgen and Cminorgen. The leaf compiler now recognizes leading
skip and the sequence with unreachable trailing return 0 produced by the C
frontend. It still rejects unsupported reachable expressions. The model
is common to all nine PPC targets for this word-instruction subset.

`Main.compile_correct` proves silent termination in Cminor for any successful
translation. `Compiler.lower_correct` composes the four verified passes to a
Csem-to-Cminor backward simulation. `Compiler.compile_correct` and
`Compiler.compile_safe` respectively establish behavior improvement and (for
a safe source) matching silent C termination with the R3 value produced by
decoding the emitted bytes. These theorems assume [ExternalCalls],
[CompilerOptions], [SimplExpr.FreshIdentOracle] and [Cstrategy.StrategyDecisions].
The standard Csem in this checkout still uses its fixed data model. The guard
excludes Csyntax forms exposing pointer width or memory layout, including
sizeof and alignof. No theorem asserts that pre-Csyntax stages of the existing
x86 driver are PPC-correct. FrontendHook is used only on controlled scalar
fixtures. No driver deployment or general PPC pipeline is enabled.

The first emulator test of a closed main found that Unicorn's 970 model
stops on a self-OR (three equal operands). The checked return lowering now
omits a move when the result is already in R3. All 224 vectors then matched
all 32 GPR low words and return to LR on PPC32, PPC64 970 and e5500, for
672 runs with Unicorn 2.1.2. They include 9 C frontend configuration cases,
8 input patterns, maximum-arity calls and all encoded instruction forms.
The LLVM differential suite still passes with 272 matching bytes.

Explicit builds for Leaf, Leafproof, Program, Programproof, Compiler,
Compilerproof, LCC.PowerPC and LCC succeeded (1907 jobs). All reported
axiom sets were subsets of propext, Classical.choice and Quot.sound.
Run from this checkout with the shared lean-job wrapper and pipefail.

```bash
lake env lean tests/PowerPC.lean
lake env lean tests/PowerPCC.lean
lake env lean --run tests/PowerPCC.lean | python3 tests/powerpc-execute.py
bash tests/powerpc-asm.sh
```

No outstanding test failures. Next add target-specific 64-bit pair handling
and EREF lowering. The wider compiler, memory and floating-point operations,
control flow, allocator, Diab text printer and linked binaries are still open.

## 2026-12-14 — Split and native 64-bit arithmetic

`Long.compile` accepts Cminor functions taking two Xlong parameters and
returning the sum, difference, product, bitwise AND/OR/XOR of those
parameters in order. The proof `Long.compile_correct` supplies a silent
Cminor call with the result reconstructed from R3:R4 after decoding the
emitted bytes. PPC32 uses carry and borrow chains and a decomposed product.
PPC64 and e5500 insert R3/R5 in the high halves of R4/R6, use native
operations and extract the high result back to R3. The high halves of
incoming GPRs need not be zero. Word multiplication identities were adapted
from the private pure bit-vector lemmas of X86/SplitLongproof. There is no
x86 pointer-width assumption. The statement concerns the paired result,
not a complete ISA model or Csyntax long lowering.

Explicit Longmul, Long, Longproof, LCC.PowerPC and LCC builds passed (1910
jobs). The PowerPCC axiom checks show only standard Lean axioms. The
execution pipeline above now also checks 126 vectors against llvm-mc and
Python modular arithmetic. All 42 split long executions passed with
Unicorn, along with 672 common-word executions. For the remaining 84
native long vectors, `python3 tests/powerpc-execute.py --native-unicorn`
on the same stream raises UC_ERR_EXCEPTION at rldimi. A standalone
rldimi probe failed on every named PPC64 model in Unicorn 2.1.2. No native
long emulation success is claimed. Next implement EREF selection and seek
an independent PPC64 execution tool.

## 2026-12-14 — Independent execution of native long code

QEMU 6.2.0 (Ubuntu jammy-updates qemu-user 1:6.2+dfsg-2ubuntu6.32)
executed all 126 long vectors successfully. The runner checks the linked
raw leaf bytes against R3 through R7 and requires return to the harness.
PPC32 uses an ELF32 harness. QEMU's PowerPC 970 and e5500 CPU models require
the qemu-ppc64 runner here, so only the surrounding Linux test harness
uses ELF64. The leaf code uses high/low EABI integer pairs throughout and
receives nonzero high halves. This tests integer instructions, not a
production ELF64 ABI or PPC64 linker.

The unprivileged test dependency came from the Ubuntu archive, extracted
under a private ignored build directory only. gpgv verified the Jammy
InRelease signature using the installed Ubuntu archive keyring (fingerprint
F6ECB3762474EDA9D21B7022871920D1991BC93C), then sha256sum verified
the universe/amd64 Packages index
`a6702971fc9fe241e0257a82b46d455ca1e7f14527b4d627c61d4852f7266f3b`
and the .deb
`8d9c717bfc6e3151e6e12a8ecfd838d2876fd7bd43a2a74d5382e48508c70972`.
With llvm-mc, ld.lld, qemu-ppc and qemu-ppc64 on PATH, reproduce via
`lake env lean --run tests/PowerPCC.lean | python3 tests/powerpc-execute.py --qemu`.
No new Lean modules in this test-only checkpoint. The separate optional
`--native-unicorn` probe remains blocked as noted above. Next implement
the EREF conditional move path.

## 2026-12-14 — EREF conditional move

`Select.compile` accepts Cminor leaves with an Xbool first argument,
two Xint alternatives and a conditional returning one or the other.
As in powerpc/Asmexpand.ml, e5500 emits cmpwi and isel against CR0.EQ,
and PPC32/PPC64 construct an all-zero/all-one mask. The decoder rejects
isel without EREF. `Select.compile_correct` proves a source call producing
the decoded result under the ABI's zero-or-one boolean premise. No result
is claimed for noncanonical values in R3. The generic byte parser is
shared by all three subsets.

Explicit builds of Encoding, Longproof, Select, LCC.PowerPC and LCC
passed (1911 jobs). PowerPC.lean and PowerPCC.lean passed with standard
axioms only. The execution pipeline with --qemu passed 44 tests on each
CPU (42 long + 2 selection), all independently assembled, in addition to
the 672 common-word Unicorn executions and 42 split-long executions.
The native Unicorn limitation remains. Next check shared target
agreements and argument disjointness.

## 2026-12-14 — Argument allocation and machine projection

`loc_arguments_disjoint` establishes pairwise separation for the flattened
locations of an arbitrary signature. The proof tracks register indices and
the first available stack byte range across each step, including aligned
split integer pairs. `loc_arguments_type` preserves argument order and
proves the required subtyping, including Diab Tsingle spilled in Tany64.

`Config.machine_agreement` checks each powerpc configuration against the
shared Cparser machine projection, including integer register and pointer
widths, endianness, bitfield order, wchar and struct results.
`Config.float_agreement` proves agreement on the floating-point policies.
Shared Target.Machine and Target.Float were copied verbatim from the
target lane's e47ff77 and b11a9e0 respectively. These are specification
agreements. No production frontend or floating-point instruction lowering
is enabled.

Explicit builds of Arguments, Target.Float, Target.Machine, Agreement,
LCC.PowerPC and LCC passed (1915 jobs), as did PowerPC.lean, including
axiom reports with only standard Lean axioms. Next connect the word
subset to the target-indexed Cminor semantics.

## 2026-12-14 — Direct target Cminor semantics

Consumed exact copies of the shared target dependencies at a542cf4.
`Encoding.compileBytes_target`, `Long.compile_target` and
`Select.compile_target` prove silent steps from function entry to return
for arbitrary target external effects, continuations and initial memories,
using the target evaluator and the stated ABI preconditions. The
conditional move still requires a canonical boolean. These theorems
do not require an ExternalCalls instance.

`Main.compile_execute` proves that for every accepted main and each PPC
configuration there exists a finite budget under which
`Target.Cminor.execute` yields the decoded R3 value. The proof establishes
global initialization for function-only programs and replays the silent
steps. `Main.compile_target` transfers this to ProgramBehaves for arbitrary
external effects. `Compiler.compile_execute` covers the actual output of
the four Csyntax passes, retaining the compiler option and fresh name
parameters. The existing Csyntax source-side theorem still uses deployed
Csem semantics on the restricted scalar subset. The target-indexed part
starts at Cminor.

Explicit builds of the shared Target dependencies, Leafproof, Encodingproof,
Targetproof, IntegerTargetproof, MainTargetproof, LCC.PowerPC and LCC
passed (1928 jobs). Tests in PowerPC.lean passed with only standard Lean
axioms. PowerPCC.lean now checks the selected interpreter result for the
C fixtures, including all nine configurations. The execution runner again
passed 132 QEMU and 714 Unicorn runs. Next add floating-point instructions.

## 2026-12-14 — Floating-point leaves

Added eight floating-point instructions, selection and EABI F1/F2 code
generation for binary Cminor returns. The A-form encoder uses FRC for
multiply and FRB otherwise. All register combinations have a decoder
round-trip proof. `Floating.compile_target` establishes target Cminor
entry-to-return steps, the decoded F1 result and preservation of all other
FPRs, given argument values accepted by the signature. It uses the
PowerPC Target.Float Flocq arithmetic including the target's NaN selection.
Following powerpc/Asm.v the FPRs hold abstract singles and doubles. FPSCR,
traps and physical representations remain outside the theorem.

Explicit builds of Floating, Floatingproof, LCC.PowerPC and LCC succeeded
(1930 jobs). The new axiom reports contain only standard Lean axioms.
Run `lake env lean --run tests/PowerPCFloat.lean | python3 tests/powerpc-execute.py --float --qemu`
with the tools above. LLVM matched all emitted encodings. QEMU returned
the exact expected result bits in 120 cases per CPU, covering signed
zero, subnormals, overflow, infinities, signaling and quiet NaNs. The
separate integer runs still pass. This adds no floating Csyntax lowering
or production driver. Next connect target memory.

## 2026-12-14 — Pointer loads

`Loads.compile` accepts an Xptr parameter in R3 and an Xint result, with
a direct or signed-16 displaced address and a byte, halfword or word load.
`Loads.runBytes_emit` proves exact agreement with the target load including
failure. Signed byte reads use lbz and extsb. `Loads.compile_target`
connects the decoded result for arbitrary caller memory and pointer values
to Cminor steps, preserving the other GPRs. The proof transfers successful
reads across allocation of the fresh Cminor stack block. Pointer offsets
are the selected target's 32-bit Ptrofs, including on PPC64 and e5500.

Explicit builds of Targetproof, Loads, Loadsproof, LCC.PowerPC and LCC
passed (1932 jobs). All new axiom reports use only standard Lean axioms.
`lake env lean --run tests/PowerPCMemory.lean | python3 tests/powerpc-execute.py --load --qemu`
matched LLVM, independent big-endian byte decoding and QEMU for 40 cases
per CPU, covering negative and positive displacements and both limits.
Misaligned reads, out-of-range displacements and unsupported chunks have
negative tests. This does not imply general pointer or memory lowering.
Next implement stores and prove their observable caller memory effect.

## 2026-12-14 — Stores and observable caller memory

`Stores.compile` accepts Cminor leaves taking an Xptr and an Xint, storing
the latter through the former and returning the original input word.
stb, sth, stw and the final move from R4 to R3 are encoded, decoded and
interpreted over target memory. `Stores.runBytes_emit` proves the exact
store result including failure. `Stores.compile_target` gives target
Cminor steps, the same return value and preservation of other GPRs for
successful byte execution with the ABI arguments. The source allocates
and frees its stack block even at zero frame size. The source and machine
memories can therefore have different nextblock values.
`Stores.SameCaller` proves equal contents and permissions on all blocks
valid on entry. This implies equality of all reads on those blocks,
including overlapping reads of a different width.

Explicit builds of Stores, StoreMemory, Storesproof, LCC.PowerPC and LCC
passed (1935 jobs). All new axiom reports contain only standard Lean
axioms. Repeating the PowerPCMemory.lean pipeline now validates 120 stores
in addition to the 120 loads. LLVM and independent big-endian byte updates
match. QEMU checked all 240, including the untruncated register return and
surrounding bytes in each word. Next integrate the distinct leaf shapes.

## 2026-12-14 — Unified compiler and regression suite

`Backend.compile c f` chooses a checked instruction subset for a Cminor
function. `Backend.run` decodes its bytes and reads EABI registers, rejecting
incompatible register classes and noncanonical boolean inputs.
`Backend.compile_correct` constructs a terminating call on the selected
target for every successful compiled execution. This includes the exact
return value, contents and access rights on every block valid in the
caller. It works for arbitrary target external effects and continuations.
The earlier target-indexed leaf theorems now also include caller-memory
agreement. The unified runner projects the ABI result and memory only.
It is not a general PowerPC machine or linker.

`tests/PowerPCBackend.lean` compares the six families against the shared
target interpreter for all nine configurations, checking result and
post-call bytes. It also rejects incompatible arguments and an unsupported
operator. The unified theorem has only propext, Classical.choice and
Quot.sound. Built every PowerPC and imported Target module, the frontend
fixture dependency and LCC (1938 jobs). Ran
`bash tests/powerpc.sh --qemu` after the build. The 272-byte comparison,
714 Unicorn executions and 732 QEMU executions all passed. Without --qemu
the script still checks LLVM, Unicorn and the independent arithmetic and
memory reference calculations. Native Unicorn rldimi remains unsupported
here. Next add guarded program-level dispatch. General RTL/Mach lowering,
non-leaf control flow, a production PPC frontend and the complete ISA
and executable toolchain are still open.

## 2026-12-14 — Packed text and whole-program entry

`Text.compile` emits a contiguous big-endian instruction section and an
identifier-to-offset table for Cminor programs consisting of supported
internal leaves and unused external declarations. It rejects data, duplicate
identifiers, unsupported definitions and sections exceeding 2^32 bytes.
`Text.lookup_iff` and `Text.complete` prove exact recovery of the
individually compiled images resolved by Cminor Genv. Every symbol has a
positive, aligned and in-bounds extent, pairwise disjoint by
`Text.symbol_disjoint`. `Text.invoke_correct` projects calls back to
target Cminor steps with caller memory agreement.

`Main.compileText_execute` proves agreement of a packed main with the
selected target interpreter. `Compiler.compileText_correct` combines the
guarded typed Csyntax frontend, interpreter and packed main invocation.
The main identifier is preserved through all four lowering passes.
Source behavior uses CompCert's behavior improvement relation under the
same frontend parameters as before. This text section and lookup table
are not ELF or an OS entry stub. The generated bodies need no relocations.

Explicit builds of Compilerproof, Text, Textproof, Textlayout, PackedMain,
all PowerPC and imported Target modules, FrontendHook and LCC passed
(1942 jobs). All new axiom reports contain only standard Lean axioms.
`bash tests/powerpc.sh --qemu` passed, including a mixed seven-function
section per CPU. Each emulator calls the real bytes at the computed
symbol offsets. Cases include stores and subsequent memory checks, loads,
floating arithmetic, integer and long arithmetic, conditional selection
and a main at nonzero offset. The total is 753 QEMU executions and 714
Unicorn executions, plus the separate 272-byte text/LLVM comparison.
All nine configurations passed the mixed-section interpreter checks.
The baseline CLI and x86 deployment scope remain unchanged. Open work
includes general function bodies, ABI frames at machine level, calls and
branches, full RTL/Mach translation, target Csyntax semantics and the
production assembler and driver.

## 2026-12-14 — Scalar C companions

The packed Csyntax path now permits additional pure scalar return
functions alongside the guarded integer main. The frontend checks
parameter expressions and rejects layout-sensitive syntax. All lowered
Cminor definitions still have to pass the compiler. The raw single-main
path retains its original restrictions. `Compiler.compileText_correct`
relates source program behavior to the selected interpreter and packed
main invocation, with exact source termination under the safety
precondition of `Compiler.compileText_safe`. For a direct invocation of
another function, `Compiler.invoke_correct` relates it to the actual
lowered target Cminor definition. It makes no per-function Csyntax
simulation claim. The executable fixtures still use the existing host
parser and elaborator, outside the typed theorem.

The mixed C fixture contains integer addition, long long multiplication,
double division, float multiplication and main. The tests resolve all
five source names, check their packed calls on every configuration and
execute the same fifteen CPU-specific calls in QEMU. Companion functions
with pointers, sizeof and unsupported division are rejected. Explicit
builds of all PowerPC and imported Target modules, FrontendHook and LCC
succeeded (1942 jobs). The new axiom reports contain only standard Lean
axioms. Both `bash tests/powerpc.sh` and `bash tests/powerpc.sh --qemu`
passed. Totals are 768 QEMU and 714 Unicorn executions in the latter
mode. Next work should connect a general target-indexed RTL/Mach path,
including call frames and branch control flow, before enabling the
production driver.
