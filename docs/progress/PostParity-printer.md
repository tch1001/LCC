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
