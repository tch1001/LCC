# RISC-V post-parity work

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
