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
