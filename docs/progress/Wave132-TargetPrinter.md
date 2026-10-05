# Wave 132 — TargetPrinter audit

## Scope

- Lean module: `LCC/X86/TargetPrinter.lean`
- CompCert implementation: `/home/degen2/lcc/x86/TargetPrinter.ml`
- Interface contract: `module type TARGET` in
  `/home/degen2/lcc/backend/PrintAsmaux.ml`
- Outer printer interface: `/home/degen2/lcc/backend/PrintAsm.mli`

There is no `x86/TargetPrinter.mli` in this CompCert checkout.  The target
printer implementations are constrained by `PrintAsmaux.TARGET`, while the
only standalone printer `.mli` exposes `PrintAsm.print_program`.

## Audit result

ELF, Mach-O, and Cygwin directive spelling, alignment units, common/local
declarations, RIP-relative addressing, signed symbol offsets, leading-`$`
symbol protection, and user-section quoting were checked against the OCaml
source.  The following surprising forms are source-faithful and remain:

- a nonzero symbol offset prints `symbol + -8` rather than subtraction;
- Cygwin `Section_user` contains a trailing newline, so `section` emits an
  additional blank line;
- user section names and external symbols are inserted without extra escaping;
- a jump-table label and its first `.long` directive share one line.

The Cygwin deferred `.refptr` workaround had one demonstrable over-collection
case: it scanned arbitrary inline-assembly lines matching the `Pmov_rs` text.
Recovery now ignores the source printer's `# begin inline assembly` / `# end
inline assembly` region and accepts only complete 64-bit integer-register load
records.  A focused guard proves that an inline-only `.refptr` is not declared
while a real `Pmov_rs` target still is.

Additional guards pin ELF/Cygwin section directives, Mach-O `.lcomm` alignment,
leading-`$` symbol protection, zero/nonzero RIP-relative symbol operands, and
the Cygwin declaration sequence.

## Verification

```text
lake env lean -DwarningAsError=true LCC/X86/TargetPrinter.lean
flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.X86.TargetPrinter
```

Both pass; the focused build completed 48 jobs.

## Integration note

The stateful printer path now selects labels, comments, symbols, and sections
from `PrintAsmaux.Config.system`.  `LCC/Debug/PrintAsmAdapter.lean` still uses
the pure build-default `TargetPrinter.label` and `TargetPrinter.comment`; a
future platform-aware debug adapter must receive the selected platform or
equivalent callbacks.  This wave does not edit that unrelated module.
