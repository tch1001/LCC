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

## 2026-12-14 · Projected execution through RET

`Loop.run` decodes at the current relative RIP. It stops only upon reaching
the stack restoration and RET at the end of the symbol. It needs a defined
RAX and enough fuel for both instructions. Transfers outside the body and
unknown operands fail closed. `run_sound` constructs a finite `Path` with
each instruction decoded from the current memory, for every refinement of
the initially known registers and flags. The relation itself has no fuel.
The result includes all relative PCs, with the prologue and epilogue.

`Loop.evaluate_sound` checks both files against expanded Asm and locates
the mapped main. The `Returns` conclusion holds for every `Machine.Entry`,
all incoming volatile integer registers and all possible flags after the
prologue. The frame steps use `Machine.step`. Body steps use the fixed RSP
and post-store memory, so the bytes are still loaded when the body runs.
The final two steps pop the original return address, set RSP to entry
RSP + 8 and preserve the computed low 32 bits of RAX.

The memory assumptions are the same as for the original constant-return
machine. They include valid 64-bit addresses, the image bytes at a common
bias, a return slot and eight scratch bytes disjoint from the symbol.
This leaf projection omits permissions, faults, alignment and canonical
address checks, dynamic loader and process startup, signals, other
instructions, library execution and complete hardware semantics.

The two new modules and root built in 2,367 jobs. All 40 guards and all
six standard axiom queries passed. Runtime checks on both linked PIEs
yielded 478 and 575 dynamic instructions including the frame. Both
low-byte results agreed with native execution. Next automate differential
checks on both PIE and ET_EXEC inputs, including artifact corruption,
and verify regression coverage. The comparison with the expanded Asm
trace is a separate proof in the expansion lane.

## 2026-12-14 · Differential and mutation checks

After building `lcc`, `LCC.X86.Binary.Check` and `LCC.X86.Binary.Loop`, run
`bash tests/binary-loop.sh`. It preprocesses the original inputs, recompiles
them, links each as PIE and ET_EXEC, runs both natively and compares the
native exit status with the checked low byte. The checker independently
recomputes the default frontend and expanded Asm. No expected result is
supplied to execution.

All ten artifacts passed, with 6, 6, 478, 575 and 6 instructions respectively
for 01, 02, 03, 04 and the negative signed return case. Exact fuel succeeded
and one fewer step failed on all ten. All 336 mutations failed closed. The
test changes the last byte of each distinct executed body instruction in
the object alone, the linked image alone and both together. Separate checks
damage the frame or RET and invoke the interpreter without validation.
The existing `bash tests/binary-check.sh` regressions passed unchanged,
including the earlier call and relocation tests.

No current build failures. Next show that any two complete projected
executions from the same entry agree on the trace and result.

## 2026-12-14 · Uniqueness of a complete trace

`LCC.X86.Binary.Loop.Witness` proves determinacy without relying on the fuel
used for checking. The `Returned` predicate now explicitly records the
fetched ADD RSP and RET bytes, which the checker already validated.
`Path.unique` uses the fact that the register-only decoder cannot step
past that point. `Returned.unique` shows equality of the relative PC lists
and 32-bit results for any two executions from the same entry.
`Returns.iff_returned` characterizes all such results for every compatible
entry and `Returns.image` supplies a concrete memory under layout premises.

The two modules and root built in 2,368 jobs. All 40 guards, ten axiom
queries, 10 artifact pairs and 336 mutations passed again. Next prove
that the machine trace length is exactly the minimum fuel for acceptance.

## 2026-12-14 · Exact fuel threshold

`LCC.X86.Binary.Loop.Fuel` proves `evaluate_fuel` for any accepted case.
For a supplied budget at least as long as the returned PC list, the whole
checker returns that same list and result. For every smaller budget the
checker returns none. This covers all frame instructions and RET, including
budgets below the length of the prologue. The fuel module and root built
in 2,369 jobs and all 40 guards and 13 axiom reports passed with at most
`propext` and `Quot.sound`. Next allow independent concrete choices at
each dynamic instruction that leaves an architectural flag undefined.

## 2026-12-14 · Concrete values for every arithmetic flag

`LCC.X86.Binary.Loop.Concrete` instantiates every missing bit at each
dynamic step. A choice stream supplies a fresh five-bit vector on every
visit, including successive visits to a loop instruction. Only genuinely
undefined output bits use these choices. Every register and modeled flag
is total at every step. The concrete machine uses the same decoder and
operand semantics as the checker. Its frame and return execute through
`Machine.run` on the loaded memory.

`Returned.completed` proves that every checked path runs for every such
stream. `Completed.unique` proves trace and result uniqueness for a fixed
stream. Together, `Returns.iff_completed` proves exactly the certified
trace and result across all entry layouts, initial register values and
flag choices under the existing memory assumptions. The decoder and
projected semantics remain definitions of the covered architectural
fragment. The proof does not establish their physical implementation.

The module and root built in 2,370 jobs. All 42 guards and 20 proof
queries passed with at most `propext` and `Quot.sound`. A negative example
shows opposite undefined ZF choices changing a conditional branch after
IMUL. The checker rejects that dependency. The ten PIE and ET_EXEC
executions, 336 artifact mutations and 40 additional concrete replays
passed. Replays vary load bias, stack and return address, registers and
flag choices, and check every PC and the final RSP, RIP and return word.

No build or test failures remain in this lane. Composition with expanded
Asm and source checking proceeds in the expansion and integration lanes.
Calls, body memory operations, nonvolatile registers, different frames
and architectural faults remain outside the loop proof.
