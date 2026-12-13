# x86 target development

## Current entry points

| CompCert configurations | Source tool | Semantic endpoint |
| --- | --- | --- |
| `x86_64-linux`, `x86_64-bsd`, `x86_64-macos` | `tools/X86SysV.lean` | Shared Csyntax to pre-expansion x86 Asm backward simulation |
| `x86_32-linux`, `x86_32-bsd` | `tools/X86Scalar.lean` | Selected scalar functions, checked IA32 Asm subset with split long and SSE2 |
| `x86_64-cygwin` | `tools/X86Scalar.lean` | Selected scalar functions, checked Win64 Asm subset with register homing |

Both source tools take a target name and a preprocessed file. They emit
assembly to stdout. The scalar adapter also accepts the three SysV
targets for cross-target comparison. The `--checked-main` option is
specific to the scalar IA32 and Win64 models. The production `lcc`
driver remains unchanged.

The IA32 path excludes pointers, single long, data definitions, layout
queries, locals, calls, branches and other syntax outside the checked
subset. Its ABI definitions are 32-bit, while the existing Csyntax source
semantics remains LP64. Its preflight is a source-level engineering check.
The Win64 path shares the scalar restriction. The proof endpoints exclude
physical assembly, linking and execution. BSD, macOS and Cygwin objects
were cross-assembled. Native runtime checks used Linux, including GCC's
`ms_abi` for Win64. Dated entries below record each checkpoint and later
extensions to its original proof boundary.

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

## 2026-12-14 — Scalar leaf code generator

`LCC.X86_32.compileTarget` accepts Linux/BSD IA32 and returns an executable
instruction list with an embedding into `LCC.Asm.Function` syntax.
`LCC.X86_32.emit` writes GNU/ELF assembly as a string. The compiler accepts
a Cminor leaf returning a pure expression with no stack data or locals.
It handles scalar parameters and constants, 32-bit add/subtract/multiply
and bitwise AND/OR/XOR, and SSE2 single and double add/subtract/multiply/divide.
Long arguments and constants use EDX:EAX. Floats use ST0 for ABI return.
Other signatures and operations fail. This API is separate from `lcc`.

`lower_correct` proves Cminor.EvalExpr and execution with the same result
and preserved stack for any accepted expression. `compile_correct` proves
that successful compilation and well-typed arguments on the specified
initial word stack give two silent Cminor steps, from internal call to
return, and a target run with the same scalar, original return PC, argument
words and arbitrary tail. It quantifies over ExternalCalls, source memory,
continuation, environment and initial register contents. There is no
premise about prior successful evaluation. `emit_spec` identifies the
compiler result behind successful rendering.

The target model observes EAX/ECX/EDX, XMM0/XMM1, abstract ST0 and a
word stack with uninitialised slots. It assumes sufficient stack extent,
models IEEE operations as in CompCert, and omits flags and FP environment.
The proof does not establish encoding or OS/hardware behavior, equivalence
to the 64-bit Asm semantics, or the unrestricted Csyntax compiler theorem.
Physical signaling-NaN behavior on x87 and other hardware FP edge cases
remain outside this test. BSD was not executed on a BSD host.

Passed checks under `../lean-job`:

- `lake build LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.LowerProof LCC.X86_32.Print LCC`
  (1,897 jobs with existing warnings)
- `lake env lean --run tests/X86_32Code.lean .lake/test32.s` including
  rejection guards, a stack execution check and four axiom checks. Only
  propext, Classical.choice and Quot.sound occur.
- `LEAN_JOB=../lean-job bash tests/x86_32-native.sh` assembles emitted
  assembly, links a freestanding Linux i386 program and calls all five
  functions from GCC `-m32 -msse2 -mfpmath=sse -O2`. The 4,096 vectors each
  test mixed signatures and exact integer or floating bit equality.

No outstanding build failure. Next work is the x86-64 OS and ABI bridge,
then extending coverage beyond leaf arithmetic.

## 2026-12-14 — x86-64 platforms

`LCC.X86.PlatformABI` selects the x86-64 ABI from the targets lane's
`Target.Selection` (identical source from `1735636`). It proves
register partition, caller-save results, argument acceptability including
Win64 home space, and agreement of the three SysV configurations with LCC.
The CompCert Cygwin machine is LP64 with the Win64 calling convention.
Variadic call fixup chooses the corresponding existing Asmexpand algorithm.

`LCC.X86_64.compileCsyntax` accepts the SysV systems, returns the actual
pre-expansion program and emits text using Pipeline's per-unit relocation
and printer configuration. `compileCsyntax_correct` gives the existing
backward simulation to that program under ExternalCalls and the source
strategy decisions. It also proves the resulting text is exactly the
result of Pipeline.compile_csyntax under those options. Expansion and text
correctness remain outside this theorem. Cygwin is rejected by the SysV
compiler. There is no change to host tool or driver validation.

Passed with existing dependency warnings:

- `../lean-job lake build LCC.Target.Selection LCC.X86.PlatformABI LCC.X86.PlatformCompiler LCC`
  (1,900 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-platforms.sh` checks seven axiom
  footprints (only propext, Classical.choice, Quot.sound), ABI tables and
  variadic fixups. It runs the current frontend on an ordinary arithmetic
  and external-call unit and feeds its Csyntax to the three configurations.
  The Linux program returns 38 against GCC helpers. Clang creates FreeBSD ELF
  and macOS Mach-O objects. llvm-objdump reports the expected Mach-O GOT load
  relocation for `_bias` and branch relocation for `_adjust`.

No remaining build failure. No BSD or macOS runtime was exercised. Non-Linux
frontend facilities and host toolchains remain separate work. Next, use
the Win64 argument layout for scalar Cygwin leaf functions.

## 2026-12-14 — Cygwin scalar leaves

`LCC.X86_64.Win64.compile` uses `loc_arguments_win64` for the first four
stores in the caller's home area and positional eight-byte stack slots
thereafter. Scalar leaves use native RSP adjustment, XMM0 return or
EDX:EAX recombination into RAX, and the existing Cygwin printer. Arity,
scalar types, default convention and legal offsets are checked. The SysV
Csyntax adapter remains closed to Cygwin.

`padded_env` proves padding leaves the Cminor environment unchanged.
`body_correct` connects the two actual Cminor steps to body execution for
any typed arguments, padding bits and arbitrary stack suffix after register
homing. The model covers body arithmetic and the resulting shift/or value.
A semantic proof of the initial home stores, physical RSP arithmetic, return
instruction, printer, unwind information and COFF loading is outstanding.
There is no native Windows or Cygwin runtime claim.

Passed `../lean-job lake build LCC.X86.Win64 LCC.X86.Win64Proof LCC`
(1,902 jobs with dependency warnings). `LEAN_JOB=../lean-job bash tests/x86-win64.sh`
checked four axiom reports (only propext, Classical.choice, Quot.sound),
generated Cygwin assembly, cross-assembled AMD64 COFF with Clang, and
executed the same assembly from a GCC `ms_abi` Linux harness. All 5 functions
passed 4,096 input vectors including stack arguments, mixed positional
registers, integer and exact floating results. No outstanding build failure.
Next work is a restricted C interface using the existing parser.

## 2026-12-14 — Preprocessed source

To generate assembly, use a preprocessed translation unit and the experimental
adapter. For example, from the project root:

```sh
lake build LCC.X86.ScalarSource
gcc -m32 -E -P sample.c -o sample.i
lake env lean --run tools/X86Scalar.lean x86_32-linux sample.i > sample.s
gcc -m32 -c sample.s -o sample.o
```

The adapter accepts CompCert's x86 names and aliases. The common source
subset consists of public prototyped functions with named scalar parameters
(or void) and a single return expression. Types include int, unsigned,
long long, float and double. Decimal int/unsigned and single/double literals
are allowed. The IA32 and Win64 leaf selectors check expression types and
operators again at Cminor. The frontend still uses the original LP64 data
model. A separate Cabs preflight rejects layout-dependent syntax including
single long, pointers, sizeof, aggregate declarations, attributes, calls
and global data before that frontend can fold anything target-dependent.
This preflight is an engineering check. No theorem about the validity of
the preprocessed source or its ILP32 meaning is claimed.

`toCminor_correct` composes the four existing pass proofs from Cstrategy
to Cminor. `ScalarLeaf.recover_call` recovers the actual Cminor steps
through sequences, skips and the extra fallback return that main receives.
`ScalarLeaf.ia32_correct` and `win64_correct` therefore apply to the original
unmodified Cminor functions. `emitDefs_coverage` proves that every internal
function of a successfully emitted unit contributed a piece of assembly.
`emit_ia32` and `emit_win64` identify the generating function and renderer.

All passed under the shared wrapper:

- `lake build LCC.X86.Win64 LCC.X86.Win64Proof LCC.X86.ScalarLeaf LCC.X86.ScalarSource LCC`
  (1,904 jobs with dependency warnings)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (12 preflight/compilation
  tests, seven standard-axiom checks, i386-linux alias and standalone
  adapter, assembly and object checks for all six targets). The same four
  parsed C functions were compared with GCC on 2,048 input vectors for each
  of native IA32 Linux, native SysV Linux and Linux using the Win64 ABI.
  FreeBSD i386 and x86-64, macOS x86-64 and Cygwin x86-64 were cross-assembled.

No new build failure. Next, compose the semantic results for a closed main
function under the current Csyntax model and state remaining premises.

## 2026-12-14 — Checked closed scalar main

`LCC.X86.ScalarSource.cminor_backward` composes the Csem strategy result,
the four validated Csyntax→Cminor passes and Cminor determinacy.
`ia32_main` and `win64_main` identify a terminating Cminor behavior, then
recover an original source behavior improved by that result. The emitted
assembly contains the rendering of the exact function whose execution is
proved. `checkedMain` checks conversion, internal entry lookup, standard
signature, memory initialization and successful emission. For safe shared
Csyntax, `checked_ia32_refinement` and `checked_win64_refinement` establish
source termination with E0 and the modeled integer return value.

The remaining hypotheses include the existing ExternalCalls and strategy
decision classes, source safety and a frame containing the return PC. IA32
pops that PC and restores the caller frame. Win64 needs no argument homing
for main and the model stops before hardware return. The source endpoint
is still shared Csyntax. No proof for Cabs, general ILP32, object code or
host execution follows from this theorem.

Checks passed under the shared Lean wrapper:

- `lake build LCC.X86.ScalarMain LCC` (1,905 jobs)
- `lake env lean tests/X86ScalarMain.lean` (eight acceptance/rejection
  checks and seven axiom reports, all standard)
- `lake build lcc` (662 jobs), followed by
  `CCOMP=/home/degen2/lcc/ccomp RUNTIME=/home/degen2/lcc/runtime bash tests/run.sh 01_return42 02_arith 07_args 09_arrays 14_strings_write 15_printf`
  (six byte-identical assemblies and six matching executions).

No new failure. Next, add unary and conversion operations to the verified
lowering and test signed edge cases and SSE2 rounding.

## 2026-12-14 — Unary operations and scalar conversions

The verified selector handles Cminor integer negation and complement, long
complement, signed and unsigned extension from 8 or 16 bits, narrowing and
widening between 32 and 64 bits, both SSE2 changes of precision and signed
integer→float/double. `X86_32.convert_correct` covers any register input
holding a well-typed operand, including negative signed values and both
halves of a long. The extended `lower_correct` composes conversion with any
supported expression and both the IA32 and Win64 body proofs. Conversions
are also accepted in the source preflight for scalar, pointer-free casts.
Integer division and partial float→integer operations remain rejected.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.Print`
- `lake build LCC.X86_32.LowerProof LCC.X86.ScalarSource LCC.X86.ScalarMain LCC`
  (1,905 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (17 guards, nine standard
  axiom reports, six assembled targets, twelve functions × 2,048 vectors
  per ABI against GCC, including signed boundaries and rounding cases).
- `lake env lean tests/X86ScalarMain.lean` (eight guards, seven standard
  axiom reports).

- `LEAN_JOB=../lean-job bash tests/x86_32-native.sh` and
  `LEAN_JOB=../lean-job bash tests/x86-win64.sh` (five functions × 4,096
  vectors for each ABI and a COFF cross-assembly).

No new failure. Next, evaluate long addition and subtraction as a low
word followed by a high word with carry or borrow.

## 2026-12-14 — Split long arithmetic

`X86_32.binary_correct` composes the saved right operand, low register,
high register and stack restoration. Long addition and subtraction
produce a low-word carry or borrow, load ECX without altering the flag,
then execute ADC or SBB on EDX. The model refuses a missing carry.
The proof uses `I64.decompose_add`, `decompose_sub` and their bitwise
counterparts, covering all 64-bit operands. The carry-producing operations
run before the stack adjustment that invalidates the flag. Nested long
expressions and mixed-width casts use the same `lower_correct` proof.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.Print`
- `lake build LCC.X86_32.LowerProof LCC.X86.ScalarMain LCC` (1,905 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (22 guards including
  missing and clobbered carry rejection, ten standard axiom reports,
  six assembled targets and fifteen C functions × 2,048 vectors on each
  of IA32, SysV and Win64 Linux harnesses). Include wraparound of the low
  word with and without overflow or underflow of the high word.

Long multiplication, shifts and division are still excluded. No new
failure. Next, establish the relation between Win64 entry register
values, shadow-space stores and the post-homing argument layout.

## 2026-12-14 — Win64 register homing and return

`LCC.X86.Win64Entry` executes the two actual Asm store opcodes from the
Win64 prologue. It decodes RSP-relative byte displacements and checks
alignment and bounds. `registers_incoming` proves the ABI register premise
is realizable for every scalar argument list, including arbitrary narrow
upper halves. `home_correct` starts with the 32-byte home area untouched
and the fifth and later arguments on the stack. It proves exactly the
post-homing invariant required by `body_correct`.

`run_correct` composes this with the original Cminor return sequence, body,
result transfer and return-address pop. It preserves unused slots, extra
arguments and the caller tail. `checked_win64_refinement` now also states
the return PC, restored stack tail and integer result of the model for any
incoming registers on main. The model uses abstract scratch registers for
the body and a result function for the epilogue. No physical processor
refinement, Windows unwind metadata or printer semantics is claimed.

Checks passed under the shared wrapper:

- `lake build LCC.X86.Win64Entry LCC.X86.ScalarMain LCC` (1,906 jobs)
- `lake env lean tests/X86ScalarMain.lean` (eight guards and seven standard
  axiom reports)
- `LEAN_JOB=../lean-job bash tests/x86-win64.sh` (15 guards including
  nonempty stack tails, a NaN payload, short home area and bad addresses,
  seven standard axiom reports, Clang Cygwin COFF and five Linux
  `ms_abi` functions × 4,096 input vectors).

No new failure. Next, support split long multiplication with the existing
x86 product decomposition.

## 2026-12-14 — Split multiplication and negation

`X86_32.decompose_product` proves a modular product identity directly in
the register order used by the IA32 emitter. Two IMULs compute low-half
cross products. Their sum temporarily replaces the now-dead high word of
the right operand. A full unsigned MUL of both low halves sets EDX:EAX,
then the saved sum is added to EDX. The other addition is long negation
using NEG, ADC of zero and NEG, with NEG supplying the borrow from
zero minus the low word. The updated `binary_correct` and `convert_correct`
proofs cover both new lowerings for every operand.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.Product LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.LowerProof LCC.X86_32.Print LCC`
  (1,907 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (24 guards, eleven standard
  axiom reports, all six targets assembled, 18 C functions × 2,048 vectors
  per ABI including nested products).

No new failure. Integer comparison, shift, division, memory and control
flow remain outside this lowering. Next, implement signed and unsigned
integer comparisons.

## 2026-12-14 — Integer comparisons

`LCC.X86_32.Compare` uses the existing CompCert x86 CMPL flag computation
on integer values. `signed_flags` and `unsigned_flags` derive all six
comparison results via `Asm.eval_testcond`, including sign XOR overflow
and carry OR zero. The scalar machine captures CMPL operands and
invalidates comparison state on subsequent integer flag writers. SETcc
uses the standard zero-extension sequence. `binary_correct` includes
these cases, also reachable from the source preflight.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.Compare LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.Print`
- `lake build LCC.X86_32.LowerProof LCC.X86.ScalarSource LCC` (1,908 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (29 guards, 13 standard
  axiom reports, all six targets assembled, 20 C functions × 2,048 vectors
  on each ABI, including masks of every signed and unsigned comparison).

No new failure. Float and long comparisons remain outside this lowering.
Next, decode the emitted Asm instruction list on an IA32 execution path
and connect the result to the existing closed main theorem.

## 2026-12-14 — Execute IA32 Asm instruction lists

`X86_32.decodeInsn_iff` characterizes the encodable subset of the shared
Asm instruction syntax exactly. Invalid operands, stack displacements and
opcodes are rejected. `runCode` consumes actual Asm instructions and
requires a final RET. `runCode_asm` establishes agreement with the scalar
word machine for every encodable body and state, including stuck states.
`compileAsm_correct` connects that semantics to Cminor call and return.
`ia32_main` and `checked_ia32_refinement` now conclude successful execution
of the generated Asm instruction list as well as its internal scalar form.

This supplies an IA32 execution path for the common Asm syntax. It does
not extend the default 64-bit Asm memory semantics or parse GNU assembly
text or machine bytes.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.Decode LCC.X86.ScalarMain LCC` (1,909 jobs)
- `LEAN_JOB=../lean-job bash tests/x86_32-native.sh` (32 guards, seven
  standard axiom reports and five functions × 4,096 vectors). Negative
  cases include malformed addressing, invalid registers, wrong-width
  immediates, missing RET and code after RET.
- `lake env lean tests/X86ScalarMain.lean` (eight guards, seven standard
  axiom reports).

No new failure. Next, check Win64 prologue/body separation, RSP width
and result epilogue from the emitted Asm list.

## 2026-12-14 — Execute Win64 Asm instruction lists

`Win64.decodeAsm` reconstructs the exact home-store prefix from the Asm
function signature, verifies the epilogue including 64-bit result assembly
and decodes the intervening instructions. `decodeWiden` rejects ESP changes
in long mode and requires 64-bit RSP stack adjustments. `decode_asm` and
`runCode_asm` prove the emitted Asm list decodes and executes identically
to the structured Win64 model. `compileAsm_correct` connects the list to
the Cminor call sequence under the existing ABI register and call frame
premises. `checked_win64_refinement` now includes the emitted Asm list
along with the corresponding rendering and source result.

These theorems use the Win64 scalar model, with hardware, physical stack
capacity, object code and assembly text semantics outside the proof.

Checks passed under the shared wrapper:

- `lake build LCC.X86.Win64Decode LCC.X86.ScalarMain LCC` (1,910 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-win64.sh` (24 guards, 11 standard
  axiom reports, COFF cross-assembly and five functions × 4,096 vectors).
  Negative cases include omitted home stores, an incorrect shift in the
  long return sequence and ESP writes in long mode.
- `lake env lean tests/X86ScalarMain.lean` (eight guards and seven standard
  axiom reports).
- `TMPDIR="$PWD/.lake" CCOMP=/home/degen2/lcc/ccomp RUNTIME=/home/degen2/lcc/runtime bash tests/run.sh`
  on the previously built unchanged production executable (84/84
  byte-identical assemblies, 84/84 matching exit status and stdout,
  84 unique complete receipts).

No new failure. Next, expose the checked closed main path to the
preprocessed-source CLI and test it on a real freestanding program.

## 2026-12-14 — Checked source CLI and semantic composition

```sh
lake env lean --run tools/X86Scalar.lean --checked-main x86_32-linux program.i > program.s
```

`--checked-main` accepts IA32 Linux or BSD and x86-64 Cygwin. The ordinary
adapter is unchanged for units without main. `frontend_spec` extracts the
exact successful parser, preflight and frontend computations.
`compileCheckedMain_spec` identifies the same translation and output as
ordinary compilation. `source_ia32` and `source_win64` combine this with
the closed entry theorem. From a successful CLI-level pure source
invocation, the generated Asm entry returns to the saved PC and the
result is a terminating behavior of the shared frontend's safe Csyntax.

The assumptions include external calls, strategy decisions, source
safety and a machine frame with a saved PC. Successful parsing and the
Cabs preflight are replay statements. There is no new theorem about
arbitrary C text, layout or deployed binary execution.

Checks passed under the shared wrapper:

- `lake build LCC.X86.ScalarSource LCC.X86.CheckedSource LCC` (1,911 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-checked-main.sh` (17 guards,
  eleven standard axiom reports, exact checked versus ordinary output
  for all three supported platforms, FreeBSD/COFF cross-assembly,
  missing-main CLI rejection, Linux IA32 and Win64 harnesses and GCC all
  returned 42).
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (all six targets,
  20 functions × 2,048 vectors per Linux ABI harness).

No new failure. Next, quantify temporary stack requirements for the
straight-line scalar subset.

## 2026-12-14 — Exact stack bounds

`X86_32.peakWords` calculates the maximum additional word count.
`execBounded` tests capacity at entry, after every instruction and before
RET. `step_length` and `execBounded_iff` relate those dynamic checks to the
static bound in both directions, including a possibly undefined stack tail.
`Win64.prologue_length` accounts for the in-place argument stores. Both
architectures' `compile_bounded` theorems recover Cminor results when
the bound is met and establish failure below the computed minimum.

Reported `frameBytes` includes the entire represented incoming stack,
return PC, arguments, any caller tail, the Win64 home area where applicable
and peak temporary use. The model does not determine how much physical
stack a particular host or process makes available.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.StackBound LCC.X86.Win64StackBound LCC`
  (1,913 jobs)
- `lake env lean tests/X86StackBound.lean` (eleven guards and seven
  standard axiom reports). The same nested arithmetic body succeeds at
  36 bytes with IA32 arguments and at 64 bytes with Win64 shadow space.
  Both runs fail one byte below the minimum.

No new failure. Next, statically prove that no temporary release in
generated code can pop any part of the incoming frame.

## 2026-12-14 — Caller preservation throughout the body

`X86_32.depth` validates temporary stores and releases against the number
of words reserved below the initial frame. `lower_depth` proves balance at
any depth, for every successful scalar expression lowering. The argument
uses no execution success assumption. `prefix_suffix` and both
`compile_suffix` theorems establish the complete initial word stack as a
suffix at every successfully executed instruction boundary. The number
of words below the frame never exceeds `peakWords`. For Win64, the
protected body frame starts immediately after the proved homing stores.

Checks passed under the shared wrapper:

- `lake build LCC.X86_32.StackSafety LCC.X86.Win64StackBound LCC`
  (1,914 jobs)
- `lake env lean tests/X86StackBound.lean` (18 guards, 13 standard axiom
  reports, including rejection of unreserved stores and early releases).

No new failure. Next, handle floating comparisons and the unordered
NaN cases in the IA32 and Win64 scalar selectors.

## 2026-12-14 — SSE2 comparisons, including NaNs

The model now uses the actual CompCert Asm flag maps for integer and
floating comparisons. For ordered less-than and less-than-or-equal the
emitter reverses the operands and uses above and above-or-equal. For
equality and inequality it combines two SETcc results to account for
parity on unordered inputs. `compare_double` and `compare_single` prove
these sequences for all floating inputs. The floating binary selector
returns Tint, and the existing decoding, stack and semantic theorems now
include both precisions. The hardware tests use default masked floating
exceptions. Floating exception state stays outside the scalar model.

The following checks passed under the shared wrapper:

- `lake build LCC.X86_32.Asm LCC.X86_32.Lower LCC.X86_32.Print LCC.X86_32.FloatCompare LCC.X86_32.LowerProof LCC.X86_32.Decode LCC.X86_32.StackSafety LCC`
  (1,915 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-scalar.sh` (36 guards, 15 standard
  axiom reports and six assembled targets). All 22 parsed functions ×
  2,048 vectors matched GCC on IA32, SysV and Win64 Linux harnesses.
  Included all pairs from signed zeros, signed infinities, quiet and
  signaling NaNs and signed minimal subnormals in each precision.
- Re-ran `lake env lean` on `tests/X86_32.lean` and
  `tests/X86StackBound.lean`, and the four `LEAN_JOB=../lean-job` scripts
  `tests/x86_32-native.sh`, `tests/x86-win64.sh`, `tests/x86-platforms.sh`
  and `tests/x86-checked-main.sh`. All passed.
- `../lean-job env PATH="/home/degen2/.vscode-server/extensions/openai.chatgpt-26.1209.22210-linux-x64/bin/linux-x86_64:$PATH" bash tools/check-proof-boundary.sh`
  passed for the unchanged production proof boundary. The new scalar
  proofs are checked separately by the reports above.

No new failure. Next, expose preprocessed C to the SysV compiler outside
the restricted common scalar subset.

## 2026-12-14 — Ordinary preprocessed SysV source entry

```sh
lake env lean --run tools/X86SysV.lean x86_64-macos unit.i > unit.s
```

`X86_64.compilePreprocessed` uses the ordinary frontend, target options,
full x86-64 SysV pipeline, expander and printer. It retains the translation,
diagnostics and pre-expansion Asm program. `compilePreprocessed_spec`
recovers successful frontend execution, diagnostic lines, system and
compiler result. `compilePreprocessed_correct` proves the output is the
selected pipeline rendering and establishes backward simulation from
that frontend's Csyntax to pre-expansion Asm with the existing external
call and strategy assumptions. Cygwin and non-x86-64 targets are rejected
before the common SysV compiler is invoked.

Checks passed under the shared wrapper:

- `lake build LCC.X86.PlatformSource LCC` (1,916 jobs)
- `LEAN_JOB=../lean-job bash tests/x86-platforms.sh` (nine standard axiom
  reports, SysV/Win64 register tests, ELF and Mach-O assembly including
  GOT and branch relocations, Linux execution and CLI rejection checks).
  The new source unit uses structures, pointers, sizeof, LP64 long, a loop
  and an indirect function call. Linux and GCC returned 94. The Linux and
  BSD assembly for that unit was byte-identical, and Clang assembled both
  FreeBSD and Mach-O objects.

No failing command remains in this lane. The next large step requires
threading target layout through the shared C/Cminor memory semantics and
the frontend, so arbitrary ILP32 pointer programs can enter the IA32 path.
The existing production compiler and its Linux proof remain separate.
