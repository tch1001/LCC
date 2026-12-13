# RISC-V post-parity work

## Try the experimental compiler

Use a preprocessed file containing a standalone integer main, for example
`int main(void) { return (int)((0xffffffffUL + 1UL) >> 16) - 7; }`.
The following builds both backends, checks the Lean proofs, and writes
GNU assembly for ILP32D and LP64D. The optional final two commands write raw uncompressed
function bytes without ELF headers, relocations or startup code.

```sh
lake build LCC.RISCV
lake env lean tests/RISCV.lean
lake env lean --run tests/RISCVEmit.lean rv32 --checked-main main.i > main32.s
lake env lean --run tests/RISCVEmit.lean rv64 --checked-main main.i > main64.s
lake env lean --run tests/RISCVBytes.lean rv32 main.i main32.bin
lake env lean --run tests/RISCVBytes.lean rv64 main.i main64.bin
```

`CheckedMain.compile_correct` connects the generated Cminor program
to the machine-register result. The C frontend adapter and assembly
rendering remain outside this guarantee. Omitting `--checked-main`
selects a larger, experimental arithmetic leaf subset that also supports
homogeneous single/double and RV32 split-64 functions. Neither command
changes the production driver's target selection. Differential tests
use `lake env python3 tests/riscv-leaf.py` with Clang, LLD, Unicorn 2 and
pyelftools. See the dated checkpoints below for the exact scope.

## 2026-12-14 · Registers, calling conventions and frames

The first checkpoint imports the model from ed8874b. Both widths use the
shared, width-indexed pointer type. No LCC.Ptrofs arithmetic or x86
projection of Xptr occurs in this path. The RISC-V port uses the shared
machine types, calling convention records, signatures and register pairs.

* LCC.RISCV.Archi and Machregs provide the model adapter, ABI, canonical
  NaN policy, register banks, order, clobbers and builtin constraints.
  The integer bank indexes x5 through x30. The register lookup round trip
  and index injectivity are kernel checked.
* Conventions1 covers integer, floating, split-long and variadic arguments.
  Fallback FP locations use the pre-expansion extra registers f0..f7.
  The result placement, argument count, caller-save restriction, and stack
  alignment are proved for arbitrary signatures. Stack offsets are natural
  numbers in four-byte words. There is no non-overlap proof for arguments.
* Stacklayout proves numeric frame ranges and alignments including 16-byte
  stack alignment. A separation-logic theorem requires a target memory model.
* Tests include the RV32 split between x17 and the stack, variadic
  register-pair alignment, double overflow, pointer projection, reserved
  registers and frame offsets. No assembly expansion or driver wiring yet.

Validated with the shared lean-job wrapper. Ran lake build on LCC.Target.Spec,
LCC.RISCV.Archi, Machregs, Conventions1, Stacklayout, LCC.RISCV and LCC
(1,895 jobs). Ran lake env lean tests/RISCV.lean. The printed dependencies
for argument acceptability, frame ranges and alignment, and index injectivity
are subsets of propext and Quot.sound. No failing command remains.

Next implement RISC-V integer instruction selection and constant generation,
then prove agreement on a fragment of the actual Cminor evaluator.

## 2026-12-14 · Register-only Cminor leaf compiler

Assembly operations, immediates, integer selection and a direct compiler for
a checked Cminor subset now build. The leaf compiler uses CompCert integer
word and long operators, takes up to eight register parameters and uses
x5–x7 and x28–x30 as a scratch stack. It rejects non-integer arguments,
memory, unsupported statements, excess scratch needs, stack allocation,
locals, non-default calls, and long operations on RV32. It does not pass
through RTL, allocation or Mach. Its execution model is pre-expansion
straight-line register updates, with abstract Vundef and no representation
of pointer, floating, PC, x31 scratch or memory values in the register file.

* loadimm32_correct and loadimm64_correct cover all bit patterns and all
  destination registers. The RISC-V immediate operands are 12 and 20 bits.
* selectUnary_correct and selectBinary_correct relate Cminor to the selected
  operators. run_unaryCode and run_binaryCode prove the generated instruction
  sequences, including comparison inversion, shifts and integer casts.
* translExpr_correct proves evaluation and preservation outside the scratch
  set by induction on LCC.Cminor.EvalExpr. compileLeaf_correct applies this
  to the actual compiler, requiring successful translation, the incoming
  ABI values, the extracted return expression and its Cminor evaluation.
  The result register has the source value and all other argument registers
  are unchanged. This does not prove call/return transitions, termination,
  whole-program behavior, or emitted text.

Explicit lake builds for LCC.RISCV.Asm, Immediate, Op, OpProof, Leaf,
LeafProof, LCC.RISCV and LCC passed (1,901 jobs). The ABI and compiler
tests in tests/RISCV.lean pass. Printed proof dependencies including
compileLeaf_correct are subsets of propext, Classical.choice and Quot.sound.
A timeout in cast lowering was resolved by applying the shift lemmas directly.
No failing command remains. Next generate assembly, assemble for both
widths, and compare execution against an independent compiler.

## 2026-12-14 · Assembly and register-level differential execution

The opt-in entry point reads preprocessed C. The deployed lcc executable
is unchanged. For example, after building LCC.RISCV, run

```sh
lake env lean --run tests/RISCVEmit.lean rv32 input.i > output.s
clang --target=riscv32-linux-gnu -march=rv32imafd -mabi=ilp32d -c output.s
lake env lean --run tests/RISCVEmit.lean rv64 input.i > output.s
clang --target=riscv64-linux-gnu -march=rv64imafd -mabi=lp64d -c output.s
lake env python3 tests/riscv-leaf.py
```

IntegerC uses Parse.parse_preprocessed_text and Elab.parse_int. Its restricted
Cabs adapter handles definitions with a single return, typed integer
parameters, signed and unsigned arithmetic, comparisons, shifts, common
conversions, explicit narrow casts and integer constants. Long is 32 bits
on RV32 and 64 bits on RV64. Long long is currently RV64 only. Unsupported
definitions fail the whole translation. This is unverified glue. It
bypasses C2C, SimplExpr and the RTL pipeline. It does not implement the
language's full constraints, diagnostics or preprocessor.

TargetPrinter selects width-specific instructions, expands comparisons
and width changes, and delegates large 64-bit constants to assembler li.
rv32_no_long proves that successful rendering of an instruction on RV32
requires its width tag to be word. There is no text-to-binary theorem.

The two changed modules, the aggregator, LCC (1,903 jobs) and
tests/RISCV.lean passed. The new width rejection proof uses propext and
Quot.sound. The differential script invokes the system Clang and LLD
because Lake's bundled Clang lacks RISC-V. It checks little-endian ELF
width and double ABI flags, runs both integer leaf implementations in
Unicorn, checks sp, gp, tp, all integer callee saves and return, and
compares the full result register against Clang -O2 -fwrapv.

| Target | Definitions | Compared calls | Mixed valid/invalid unit |
|---|---:|---:|---|
| RV32 ILP32D | 96 | 3,840 | rejected without assembly |
| RV64 LP64D | 108 | 4,320 | rejected without assembly |

The reference CompCert checkout is configured for x86-64. No RISC-V ccomp
parity claim follows. The bundled Clang failure and a namespace ambiguity
in the tests were resolved. Next strengthen the proof boundary for
accepted definitions and inspect target-specific floating-point support.

## 2026-12-14 · Terminating Cminor calls and entry points

CallProof.lean removes the separate expression-evaluation premise when a
terminating call is available. compileLeaf_call shows that Cminor.EvalFuncall
for a compiled leaf produces an empty trace, the value returned in a0, and
preservation of a1 through a7 for ABI-related incoming arguments.
emitLeaf_call recovers the corresponding instruction list for a successful
printer invocation. It does not give text semantics.

compileEntry looks up the main function and insists on signature_main.
compileEntry_terminates proves that, for every terminating Cminor big-step
program accepted by that function, execution of the entry block from
arbitrary register contents returns the source integer and the source
trace is empty. Source memory and environments are those of the existing
Cminor theorem. The compiler accepts no instructions that consume pointer
or memory values. No target memory model or general simulation follows.

The explicit LCC.RISCV.CallProof, LCC.RISCV and LCC builds (1,904 jobs)
passed. tests/RISCV.lean passed including both entry widths, lookup rejection
and the three new proofs at propext, Classical.choice and Quot.sound.
No failing command remains. Next use the shared Target.Float policies and
cover RISC-V hard-float arithmetic without importing the x86 NaN convention.

## 2026-12-14 · Hard-float arithmetic and compressed encodings

Merged the shared target selection and floating policies through b11a9e0.
The FP leaf compiler accepts homogeneous single or double argument and
result types. Its arithmetic operators are add, subtract, multiply,
divide, negation, absolute value, sqrt and single-rounding fused variants.
The input adapter accepts the corresponding direct builtins including
CompCert's double fmadd, fmsub, fnmadd and fnmsub. No implicit fusion.
There are no literals, mixed precision or mixed integer/FP arguments
on this path.

FP.compile_correct proves evaluation of an arbitrary accepted FP.Expr
tree from any scratch state for each width and precision using the shared
target-parametric Flocq arithmetic. FP.registers checks the mapping to
caller-save argument and scratch registers. FP.canonicalPolicy confirms
the RISC-V canonical NaN and conversion conventions. The proof ends at
the result in scratch f0 before the printed fmv.d to fa0. It is separate
from the Cminor integer proof. The adapter, assembly text, rounding mode
setup and machine encoding remain outside it.

The explicit builds of LCC.RISCV.Archi, FloatLeaf, FloatLeafProof,
IntegerC, CSubset, LCC.RISCV and LCC passed (1,910 jobs). The Target
integration build included LCCMain and ClightgenMain. tests/RISCV.lean
checks canonical invalid-operation NaNs, sign manipulation with a payload,
both precisions and the new proof dependencies. They are subsets of
propext, Classical.choice and Quot.sound.

The combined tests/riscv-leaf.py now cross-assembles and runs each corpus
with and without extension C. It checks ELF RVC and double ABI flags. Each
configuration matches Clang on all calls including edge bit patterns. The
reference uses -ffp-contract=off, -fno-math-errno and equivalent Clang fma
forms for the four CompCert builtin names. This tests the FP result bits
for the format, without testing flags or NaN boxing of the upper 32 bits.

| ISA | Integer definitions | FP definitions | Matching calls |
|---|---:|---:|---:|
| RV32IMAFD | 96 | 25 | 4,840 |
| RV32IMAFDC | 96 | 25 | 4,840 |
| RV64IMAFD | 108 | 25 | 5,320 |
| RV64IMAFDC | 108 | 25 | 5,320 |

No failing command remains. Next address RV32 split-long arithmetic.

## 2026-12-14 · Split 64-bit arithmetic on RV32

SplitLong compiles a separate RV32 expression subset to the same integer
Code as the native-width path. Its paired addition, subtraction and negation
follow riscV/Asmexpand.ml, with x29 for carry to preserve the return address.
It also supports bitwise complement, AND, OR, XOR, LL/ULL literals, and
up to four long long argument pairs. The adapter requires 64-bit operands
and an atomic right-hand operand. Unsupported layouts and operators fail.

SplitLong.abi relates argument pairs to loc_arguments. The carry and borrow
proofs connect SLTU to I32.add_carry and I32.sub_borrow. The generated
instructions and the result in x10/x11 are proved against I64 arithmetic
by SplitLong.compile_correct for arbitrary inputs occupying the argument
pairs. The expression semantics and proof are separate from Cminor call
preservation. Emission still uses the width-gated integer printer.

The explicit SplitLong, SplitLongProof, CSubset, LCC.RISCV and LCC builds
passed (1,912 jobs). The Lean tests pass and the printed proof dependencies
use at most propext, Classical.choice and Quot.sound. The differential suite
now includes 20 long long functions for each configuration and compares the
assembled pair on RV32. All 5,640 calls per RV32 configuration and 6,120 per
RV64 configuration pass (23,520 total). No failure remains. Next implement
and verify split multiplication using RV32 MULHU.

## 2026-12-14 · RV32 product and Cminor selection

The product decomposition proof combines I64.mul'_mulhu with a modular
arithmetic proof of both cross terms. Lowering uses three low-word
products and one MULHU. The printer rejects the 32-bit high-product
instruction in RV64 mode. The RV32 long long adapter now produces Cminor
expressions. SplitLong.compileCminor_correct proves the value in the
a0/a1 pair against Cminor.EvalExpr, assuming concrete integer inputs
in ABI-related locations and successful expression selection. The Cabs
adapter is unverified. This proof covers expressions, not call transitions.

The explicit Asm, TargetPrinter, Product, SplitLong, SplitLongProof,
SplitSelection, CSubset, LCC.RISCV and root builds passed (1,914 jobs).
tests/RISCV.lean passed with standard axioms only. The execution suite
matches Clang on all 5,800 RV32 and 6,280 RV64 calls per encoding
configuration, including mixed products and sums. Total 24,160 calls.
No current failure. Next add immediate shifts across word boundaries.

## 2026-12-14 · RV32 immediate shifts

SplitShift proves a three-way decomposition for left, logical right and
arithmetic right shifts. A zero shift leaves the registers alone, short
shifts merge cross-word bits, and counts from 32 to 63 move the surviving
half with zero or sign fill. Cminor shift counts must be valid immediate
words. The C adapter tracks signedness of the left operand, including
after signed/unsigned conversions within long long arithmetic.

Explicit SplitLong, SplitShift, SplitLongProof, SplitSelection, CSubset,
LCC.RISCV and LCC builds passed, 1,915 jobs. The tests/RISCV.lean
regressions and printed axioms including shift_correct and
compileCminor_correct passed with the three standard axioms at most.
The full differential suite exercises 0, 1, 17, 31, 32, 33, 47 and 63
for signed and unsigned right shifts and unsigned left shifts.

| ISA | Integer definitions | FP definitions | Matching calls |
|---|---:|---:|---:|
| RV32IMAFD | 144 | 25 | 6,760 |
| RV32IMAFDC | 144 | 25 | 6,760 |
| RV64IMAFD | 156 | 25 | 7,240 |
| RV64IMAFDC | 156 | 25 | 7,240 |

All 28,000 calls and four rejections passed. No current failing command.
Next connect paired expressions to Cminor function calls. Remaining
limits include variable split shifts and division, memory and control
flow, mixed FP calls, variadic fixups, the general RTL/Mach path,
source adaptation, printing and machine-level verification.

## 2026-12-14 · RV32 calls with split results

SplitLong.compileFunction now assigns Cminor formals using the RV32
loc_arguments results. The paired C adapter builds a Cminor.Function
and uses this path. SplitLong.compileFunction_call proves that a
terminating internal Cminor call produces E0 and a Vlong whose low and
high halves are the final a0 and a1. It needs a successful compilation,
concrete initial bits in the four argument pairs, and correspondence of
the actual arguments to their designated pairs. There is no memory or
instruction-fetch semantics in the target execution model.

Explicit builds of CallProof, SplitSelection, SplitCall, CSubset,
LCC.RISCV and LCC passed (1,916 jobs). The tests/RISCV.lean checks cover
0, 2 and 4 parameters, rejecting the fifth pair and pointer arguments.
The new theorems depend on at most propext, Classical.choice and
Quot.sound. The four emulated configurations from the preceding entry
passed again, 28,000 matching calls and four rejections. No failing
command. Next connect hard-float arithmetic to Cminor evaluation while
accounting for target-specific NaNs. General C, memory, control flow and
the production driver remain outside this subset.

## 2026-12-14 · Hard-float Cminor calls

FP.compileFunction and FP.emitFunction now handle homogeneous functions
with up to eight arguments. The C adapter routes arithmetic, negation
and absolute value through these Cminor functions. Square root and fused
builtin calls still take the FP.Expr path and carry only that expression
proof. Homogeneous.compiled_call factors out the parameter-assignment
and return-statement reasoning shared with RV32 split-long calls.

FP.compileFunction_call and FP.emitFunction_call prove E0 and value
agreement with terminating Cminor calls from corresponding inputs. Both
results are NaNs or they agree exactly, including signs of zeros, as
expressed by FP.Precision.same and same_value. The payload exception is
necessary because the existing Cminor evaluator and RISC-V use different
NaN policies. The result is observed in temporary f0 before the final
printed move to fa0. Neither that move nor the assembler, FP flags or
rounding-mode changes are modeled. These theorems use fixed nearest-even
rounding, and do not rely on the x86 pointer model.

Explicit builds passed for FloatLeaf, FloatSelection, FloatCall,
Homogeneous, SplitCall, CSubset, LCC.RISCV and LCC (1,919 jobs).
The Lean axiom reports are subsets of propext, Classical.choice and
Quot.sound. Tests reject mixed precision, extra parameters, and unbound
arguments. Differential tests added signed and quiet NaN inputs,
negated sums, absolute quotients and more deeply nested expressions.
All 28,960 calls matched, with all four rejection tests passing.

| ISA | Integer definitions | FP definitions | Matching calls |
|---|---:|---:|---:|
| RV32IMAFD | 144 | 31 | 7,000 |
| RV32IMAFDC | 144 | 31 | 7,000 |
| RV64IMAFD | 156 | 31 | 7,480 |
| RV64IMAFDC | 156 | 31 | 7,480 |

No failing command. Next address the gap between logical pre-expansion
register contents and the emitted integer comparisons. The general
C, RTL/Mach, memory and production-driver limitations remain.

## 2026-12-14 · Integer comparison expansion

Physical.expand creates actual comparison sequences used by the printer.
Physical.expand_correct verifies XOR and SLTIU or SLTU for equality and
inequality and both SLT variants against the logical pre-expansion test.
The operands must represent their logical values in XLEN bits. The proof
includes unsigned order on sign-extended RV64 words. Logical undefined
values have arbitrary hardware representatives. This is a register-level
semantics, before printing and instruction encoding.

Explicit Expand, TargetPrinter, LCC.RISCV and LCC builds passed (1,920
jobs), as did tests/RISCV.lean and all 28,960 emulated calls and four
rejections. The new proof uses propext, Classical.choice and Quot.sound.
No failure remains for this checkpoint. Next prove physical register
agreement on arithmetic, shifts, immediates and full integer blocks.

## 2026-12-14 · Integer calls and entry results in machine registers

Physical.run executes the complete integer subset on XLEN-bit banks,
including the comparison expansion, RV64 word sign extension, high
multiplication, masked variable shifts and RISC-V division by zero.
Physical.alu_correct and Physical.run_correct relate the machine results
to logical registers where defined. The latter requires successful text
emission to enforce encoder restrictions. Physical.emitLeaf_call proves
representation of the Cminor result assuming corresponding input bits.
Physical.split_call reads the RV32 argument pairs directly and proves
that recomposing final a1 and a0 gives the exact terminating call result.
Physical.compileEntry_terminates yields the sign-extended integer result
of a terminating main from arbitrary initial machine bits.

The semantics still stops before interpreting the characters and
directives in the printed GNU assembly or any object bytes. The li
pseudo-instruction directly denotes its constant. The model has no PC
or return jump, stack, memory or other instructions beyond the supported
register subset. It does not verify the C parser or the Cabs adapter.

Explicit TargetPrinter, MachineAlu, Machine, MachineCall, LCC.RISCV and
LCC builds passed (1,923 jobs). The tests/RISCV.lean checks for the new
instructions and calls passed. The five additional printed dependencies
contain only propext, Classical.choice and Quot.sound. All 28,960
differential calls and four rejections passed again. No current failing
command. Next check expression selection against the target-indexed
Cminor evaluator, including exact RISC-V NaN results.

## 2026-12-14 · Exact hard-float results in target Cminor

The RISC-V worktree now includes the shared target branch through
a542cf4. TargetCall.internal constructs Cminor silent steps from a
leaf call to the corresponding return, including frame allocation,
empty skips and freeing the empty frame. TargetCall.homogeneous also
proves the argument checks from ABI locations and the supported
homogeneous signatures.

FP.compileFunction_target constructs that small-step execution from
successful compilation and matching FP arguments without requiring an
existing derivation of source termination. The result exactly equals
the compiled scratch-register value, including NaN signs and payloads.
This uses Target.Cminor.step on the selected RISC-V target. The previous
NaN qualification remains necessary for comparison with the built,
x86-oriented LCC.Cminor.EvalFuncall. Intrinsics and FP instructions
after printing remain outside the exact call theorem.

All eleven shared modules through Target.CminorProgram were explicitly
built, then TargetCall, TargetFP, LCC.RISCV and LCC passed (1,936 jobs).
tests/RISCV.lean passed for both signaling NaN inputs. The printed proof
dependencies are subsets of propext, Classical.choice and Quot.sound.
This checkpoint changes no emitted instructions. No command is failing.
Next prove target independence on the selected integer fragment and
connect target small-step calls with the integer register proofs.

## 2026-12-14 · Target integer execution

TargetCall.Integer.independent derives a common optional integer value
for all targets for each expression admitted by its syntax and variable
checks. It accounts for stuck evaluation as well as success. The checked
subset excludes pointers, loads and global addresses. The proof of
translExpr_integer shows that successful selection and matching variables
establish these checks. No successful target execution is inferred from
a compiler success on a division by zero.

TargetCall.execute_entry uses Target.Cminor.execute with the selected
RV32 or RV64 initial memory and target operations. With a successful run,
entry compilation and emission, it proves the exact sign-extended result
in XLEN-bit a0 for every initial register bank. SplitLong.compileFunction_target
instead constructs a target-indexed silent return from a compiled paired
function and the actual initial machine bits, proving agreement with a1/a0.

Explicit MachineCall, TargetInteger, TargetEntry, TargetSplit, LCC.RISCV
and LCC builds passed (1,939 jobs). Lean checks include both target
executions, insufficient fuel and stuck division on each target, with
only propext, Classical.choice and Quot.sound in the axiom reports.
No failing command. The emitted code has not changed. Next connect the
target execution and integer machine results to the preprocessed C
adapter for a checked standalone main. The Cabs translation, final text
and object semantics remain outside the proofs.

## 2026-12-14 · Checked standalone main

CheckedMain.compile accepts a single int main definition in the integer
adapter grammar. It builds a Cminor program, executes it using the
target-specific semantics with a two-step bound (entry and return),
selects instructions and emits GNU assembly. The theorem
CheckedMain.compile_correct derives both ProgramBehaves with an empty
trace for every choice of external effects and the same XLEN-bit a0
result on every initial register bank. It records which adapter output,
instruction block and printed text were produced. It does not prove C
definedness, correct parsing and elaboration, a textual instruction
decoder, or object execution. The two-step bound relies on the adapter's
single Sreturn and does not support ordinary control flow.

Explicit CheckedMain, LCC.RISCV and LCC builds passed (1,940 jobs).
The tests/RISCV.lean regressions passed, and the new theorem depends
only on propext, Classical.choice and Quot.sound. The command at the top
of this note returned −7 on RV32 and 65,529 on RV64 in both the Lean
checks and the linked-image differential tests. The difference checks
that unsigned long arithmetic respects target width. All 28,960 earlier
calls plus four main calls matched Clang, and each configuration
rejected a pointer dereference and a stuck main without partial output.
No current failing command. The next integer emission step is explicit
lowering of full-width RV64 constants, presently handled by assembler li.

## 2026-12-14 · RV64 large constants

The li64 pseudo-operation now expands to LUI, ADDI and SLLI instructions.
The emitter and machine evaluator consume the same sequence.
LargeConstant.expand_correct proves that the sequence reconstructs every
64-bit constant from any initial destination bits. The highest prefix
fits a positive LUI and all following immediates are signed 12-bit fields.
The instruction count is fixed for this fallback. The earlier reliance
on assembler li and the potential for a separate scratch register are gone.

Explicit Asm, LargeConstant, TargetPrinter, Machine, LCC.RISCV and LCC
builds passed (1,941 jobs). A slow proof attempt was replaced with direct
reconstruction of the four digits. The new proof builds in under one
second locally and uses at most propext, Classical.choice and Quot.sound.
The Lean tests and linked comparisons passed including a check that the
generated assembly has no li pseudo-op. Each RV32 configuration matched
7,000 regular calls and one checked entry, and each RV64 configuration
matched 7,720 regular calls and one checked entry. All 29,444 comparisons
and eight rejections passed. No failing command. Next validate machine
instruction fields and bytes for the register-only entry path. Memory,
control flow, full RTL/Mach and the production driver remain open.

## 2026-12-14 · Uncompressed integer bytes

Encoding.checkedBytes supplies raw function bytes for the checked
standalone main. The encoding covers integer R/I/U fields and the final
JALR return. The decoder checks the supported primary opcodes but does
not decide whether arbitrary secondary opcode combinations are legal.
Encoding.decode_encode and encode_injective prove lossless field
packing, including little-endian byte order. checkedBytes_fields
combines the field round trip with the existing Cminor termination and
physical block result. No theorem yet assigns ISA semantics to the
decoded fields. The mapping from logical instructions to those fields
and execution of the final return receive differential checks only.

Explicit Encoding, EncodeInteger, LCC.RISCV and LCC builds passed
(1,943 jobs). Both tests/RISCV.lean and tests/RISCVBytes.lean passed.
The structural packing proofs use only propext and Quot.sound. The
combined theorem also uses Classical.choice. The differential test
matched every uncompressed integer body byte-for-byte against the
assembled and linked GNU-format output, 144 RV32 functions, 162 RV64
functions and the two checked main functions, totaling 308. All 29,444
execution comparisons and eight rejections passed again, covering both
compressed and uncompressed assembler configurations. There is no
direct byte encoder for compressed or floating instructions.

No current failing command. Next define execution on decoded fields and
prove agreement with Physical.run. Source elaboration, memory and
control flow, full RTL/Mach, real driver deployment and upstream
CompCert parity remain open. The shared integration gate selected the
earlier 7240654 checkpoint before this additive encoding work.
