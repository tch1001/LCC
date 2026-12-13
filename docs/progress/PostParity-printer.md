# Post-parity x86-64 Linux assembly printer

## 2026-12-14 · Register spellings and label allocation

`LCC.X86.ATT` reads GNU AT&T integer and vector registers, conditions, signed
immediates, low/high hexadecimal words, base/index/scale addresses, and symbol
addends, using its own tables. The register and condition round-trip theorems
are unconditional over the real `TargetPrinter` functions, including negated
condition spellings used by compound jumps. The parser is conservative about
names, widths, displacements and decimal bases.

`LCC.X86.PrinterLabels` proves an invariant for the existing
`PrintAsmaux.transl_label`, `label_literal32` and `label_literal64` operations.
Starting from a valid mixed map, a query preserves all existing assignments,
associates the requested key with the returned number, and preserves validity.
Two consecutive queries alias exactly for identical keys. A temporary from
`new_label` cannot alias any live key. This does not yet establish an invariant
through the full instruction printer, pool emission and per-function resets.

- `lake build LCC.X86.PrinterLabels LCC.X86.ATT` passed.
- Root `lake build LCC` passed (1,891 jobs).
- `lake env lean tests/PrintAsmProof.lean` passed. All seven spelling theorems
  and `temporary_fresh` have no axioms. `allocate_alias` reports only
  `propext`, `Classical.choice`, `Quot.sound`.
- Next implement an independent reader for instruction groups, labels,
  literals, jump tables, ELF directives and initializers. The printer erases
  signatures and has non-injective encodings, so the reader needs explicit
  metadata. Reject elided or unsupported operations. These results imply no
  correctness claim about host as/ld or machine execution.

## 2026-12-14 · Contiguous instruction groups

`LCC.X86.ATTCode` decodes x86-64 AT&T instructions with typed source and
destination operands, transfer names and PLT choice, CFI adjustments, constant
pool references, SSE masks and compound jump/setcc/table patterns. It reads
the input lines independently of the target printer. `Hint` carries grouping,
type ambiguities, transfer signatures, local label binders and table lengths.
No hint contains a register, literal, branch destination or memory operand.

`ATT.readCode_sound` and `ATT.Reads.complete` establish both directions between
the reader and a contiguous partition of all input lines into instruction
groups. `ATT.Reads.unique` fixes the meaning given the context and hints.
`ATT.Reads.fetch` recovers the concrete group and preceding/following code for
any fetched instruction. These facts concern the syntax interpreted by the
reader. The context still has to be built from the actual directives.

- `lake build LCC.X86.ATTCode LCC` and `lake env lean tests/PrintAsmProof.lean`
  passed. The four new theorems use only the three standard axioms.
- Tests read back actual `TargetPrinter.print_instruction` output for examples
  of 172 constructors, plus alternative immediate, address and table forms.
  Examples do not prove coverage. The reader rejects unexpanded frames,
  builtins, erased `Pmovls_rr` and the invalid `testl` with a 64-bit register
  emitted for `Ptestq_ri`. It does not repair or change the printer.
- Next read the enclosing directives, resolve labels and pools, and prove
  whole-program round-tripping when the executable validator succeeds.

## 2026-12-14 · Checked whole-program printer

`LCC.Backend.ReadAsm` constructs the reader context from actual Linux ELF
assembly. It checks function alignment, linkage, CFI start/adjust/end,
symbol type and size, label declarations, relative jump-table entries,
literal pools, floating masks, the standard data sections, .comm/.local,
integer and floating initializers, address relocations, octal .ascii bytes
(including the trailing NUL), space and the non-executable stack marker.
It requires complete input consumption and disjoint names. The only extra
extern it permits without a declaration is the expander's interned
`__compcert_va_saveregs`. Only safe banner and floating annotation comments
are skipped.

`PrintAsmProof.guide` carries declaration order and identifiers, signatures,
external declarations, public names and entry, readonly and volatile flags,
whether an object is external, the auxiliary helper identifier and the
instruction hints above. `PrintAsmProof.decode` uses that metadata plus the
printing configuration and assembly file, with no original bodies or data.
`PrintAsmProof.check` compares the decoded AST to the complete input AST,
using a private product representation proved lossless. It never calls the
printer. `checkedRender` runs the unchanged `PrintAsm.renderProgram` through
this checker. `checkedRender_iff` proves that success is equivalent to actual
printer output plus exact reconstruction. `checked_injective` proves
uniqueness given metadata. `checkedRender_roundtrip` transports any given
interpretation of expanded Asm through the reader. These are conditional
syntax results. They do not establish equivalence to GNU as or execution of
the concrete instruction expansions, and the normal driver still does not
enforce acceptance.

- Explicit builds of both new modules, `LCC.Driver.PipelineTest` and root
  `LCC` passed. `lake env lean tests/PrintAsmProof.lean` passed, including
  the actual pipeline's `return 42` program, combined instruction and data
  programs, and negative tests for changed code, linkage, CFI, literals,
  tables, masks, strings, offsets and stack note. The new public theorems
  report only `propext`, `Classical.choice`, `Quot.sound`.
- `lake env lean --run tests/PrintAsmCorpus.lean /home/degen2/lcc/runtime tests/c/*.c`
  initially accepted 62 of 84 actual pipeline outputs. The four varargs
  rejections lacking a global definition for `__compcert_va_saveregs` were
  fixed and those four passed on rerun. Eighteen files use the completely
  erased `Pmovls_rr`. The strict checker rejects those files.
- Debug, non-Linux, no-CFI, custom sections, ISO inline elision, inline asm,
  other builtins and the invalid testq-immediate output remain unsupported.
  Next prove a separate result for erased register view changes and report
  their auxiliary metadata explicitly.

## 2026-12-14 · Zero-line low-word register views

`LCC.Backend.PrinterViews` adds an optional second checker and keeps the
strict one unchanged. An additional position map identifies each elided
`Pmovls_rr` and the affected register. No visible instruction, branch target
or initializer comes from that map. `Views.render_erase` proves, for **all**
programs and configurations, that deleting those views leaves the actual
`PrintAsm.renderProgram` bytes unchanged. It uses a new proof-only
`PrintAsm.renderProgram_congr` lemma in the emitter module. The executable
printer definitions are unmodified.

`Views.lowword_step` proves a local machine-state fact for a typed Vlong
input. The same bits represent its low-word view after the Asm step.
Memory and other integer registers are unchanged and the abstract PC
advances. This does not give a whole-machine simulation across PC renumbering.
`Views.render_sound` proves that on successful rendering the reader recovers
all visible instructions and data from the actual assembly and guide, then
the entire original AST using the extra view layout. The layout is essential
metadata and the affected register cannot be inferred from a zero-line text.

- Explicit build of `LCC.Backend.PrintAsm`, `LCC.Backend.PrinterViews`,
  `LCC.Driver.PipelineTest` and `LCC` passed. `lake env lean tests/PrintAsmProof.lean`
  passed including new negative cases. The new axioms receipts list at
  most the three standard axioms.
- Real non-debug compilation of all 84 files using the corpus command above
  yielded **66/84 strict**, **83/84 with low-word layout**. The single remaining
  rejection is `63_bool_inline.c`. Configuration removes the complete body
  of ISO inline `iabs` (10 instructions). Both checkers intentionally reject
  that case. The corpus harness distinguishes expected rejection of erased
  views or ISO definitions from an unexpected result.
- Next strengthen the successful reader postcondition to locate each
  instruction in the complete file. Debug information, host toolchain
  semantics and the unavailable ISO inline body remain outside the result.

## 2026-12-14 · Arbitrary fetch and object occurrence in the complete file

The reader's input cursor now carries a proof that its remaining lines are
a suffix of the entire input. Every extracted block comes with a proof of
contiguous occurrence. Internal functions retain an `ATT.Reads` certificate
for the complete body plus exact .text, alignment, visibility, label, CFI
and function type/size lines. Nonempty variables retain an `ELF.ObjectAt`
certificate for either the .comm allocation or the section, alignment,
visibility, label, decoded initializers, and object type and size.

Given successful checking, `PrintAsmProof.printed_fetch` relates an arbitrary
`Asm.find_instr` success to an actual nonempty group of 1–4 lines in
`PrintAsm.renderProgram`, with decoded prefix and suffix covering precisely
the surrounding code. `Views.printed_visible_fetch` gives the corresponding
statement after counting the typed view erasures before that instruction.
Both versions of `printed_object` locate every initialized variable's data.
These results are stronger than AST equality alone but still concern the
reader's syntax. They do not derive machine-level effects or addresses.

- Explicit builds of `LCC.Backend.ReadAsm`, `LCC.Backend.PrintAsmProof`,
  `LCC.Backend.PrinterViews` and `LCC` passed. Both Lean test commands above
  passed, including additional framing, .comm and size corruption tests and
  the expected ISO rejection. Counts unchanged at 66/84 and 83/84.
- Added eight `#print axioms` receipts. All are subsets of the standard three.
- Next verify grouped conditional branches, low-byte set and relative table
  arithmetic locally. Full CPU execution and linking remain separate.

## 2026-12-14 · Local effects of x86-64 printer choices

`LCC.X86.PrinterEffects` adds local semantic results, without changing
the compiler or checker.

- `Effects.emitted_move` relates the real Pmovq_ri printer action to a
  movl, movq or movabsq whose extension rule produces exactly the requested
  64-bit pattern, including the unsigned 32-bit boundary.
- `Effects.emitted_branch` proves the two emitted condition names perform
  the same transfer or fall-through at the Asm group boundary as a **defined**
  Pjcc2 step, given flags in the undefined/zero/one domain. Separate
  `flags_ints`, `flags_longs`, `flags_floats` and `flags_singles` discharge
  that domain for the four real comparison functions. `branch_labels_distinct`
  proves the fresh skip number differs from the destination under the mixed
  label invariant. If the second condition is undefined the source may get
  stuck while the machine skips it, so no converse is asserted.
- `Effects.emitted_set` checks the condition and three register spellings,
  writes a low byte into arbitrary old physical bits, then zero-extends the
  byte. The result agrees with the original Psetcc step on a defined test.
- `Effects.tableDestination_correct` proves signed slot load and base addition
  recover the indexed target whenever that displacement is representable.
  Actual relocation, PC addressing, memory reads and linker range checking
  are not derived.

Final local verification used the worktree's Lean job wrapper on each command.

```
lake build LCC.X86.ATT LCC.X86.ATTCode LCC.X86.PrinterLabels LCC.X86.PrinterEffects LCC.Backend.PrintAsm LCC.Backend.ReadAsm LCC.Backend.PrintAsmProof LCC.Backend.PrinterViews LCC.Driver.PipelineTest LCC
lake env lean tests/PrintAsmProof.lean
lake env lean --run tests/PrintAsmCorpus.lean /home/degen2/lcc/runtime tests/c/*.c
```

All passed. The final combined build reported 1,897 jobs. The 42 tests of
axiom dependencies report eight with none, four with propext, three with
propext and Quot.sound, and 27 with propext, Classical.choice and Quot.sound.
The corpus rerun after the location proofs gave 66/84 strict and 83/84 with
view layout as above. The subsequent effects module is proof-only and is not
imported by the corpus harness.

**Recovery point.** The checker is opt-in. All changes to existing compiler
modules are proof-only. The remaining rejected corpus file needs a separate
linkage argument for omitted ISO inline definitions. A next step towards
execution correctness is a refinement relating this reader's grouped
instructions to an independent byte decoder, with explicit instruction
addresses, relocation and literal-pool hypotheses. The present proof does
not claim general machine-code correctness, assembler equivalence, DWARF
correctness or parsing of arbitrary GNU assembly.
