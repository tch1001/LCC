# Projected AMD64 integer loops

## 2026-12-14 · Decoding and register effects

The body decoder in `LCC.X86.Binary.Loop.Decode` reads linked bytes directly.
It recognizes relative short and near jumps, 32-bit addressing LEA with SIB
and signed displacements, register MOV, 32-bit literals and arithmetic,
one-operand signed IMUL, SAR, SHR and 64-bit CMOVcc. It rejects unsupported
widths, truncated encodings, memory operands and registers outside the
SysV volatile integer set. The stack operations will use the existing
`Machine` model at the frame boundaries.

`LCC.X86.Binary.Loop.Integer` models 32-bit writes by zero extension, the two
halves of EDX:EAX and CF, PF, ZF, SF and OF. Inputs start unknown. An
unsupported read fails, including a conditional test on an undefined flag
after multiplication or a shift. Each operand read has a proof that it
remains successful with the same value as unknown inputs are instantiated.
`Effect.preserves` lifts this relation through register and flag updates.
`test_cc` proves agreement with the existing numeric-condition model for
all conditions emitted by Asm.

I compiled and disassembled the unchanged 03 and 04 inputs and ran both
PIEs. Both Lean modules and the root built in 2,365 jobs. All 30 guards in
`lake env lean tests/BinaryLoop.lean` passed. The axiom reports show
`propext` and `Quot.sound` for `test_cc` and an empty list for
`Effect.preserves`. No open build failure. Next add bounded dynamic decoding,
a proof of unbounded finite execution with an exact PC trace, and the
frame and return bridge for an arbitrary `Machine.Entry`.
