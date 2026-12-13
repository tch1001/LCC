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
