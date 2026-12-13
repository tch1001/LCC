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
