# x86 ELF assembly printer port (PrintAsmaux / PrintOp / TargetPrinter / PrintAsm)

Status: GREEN for the pure x86 ELF printer boundary; filesystem-backed source
line copying and full driver wiring remain outside this module.

Files (all under `LCC/`, pure Lean, no IO, `StateM`-based `emit`):

| Lean file | OCaml source | Status |
|---|---|---|
| `Backend/PrintAsmaux.lean` | `backend/PrintAsmaux.ml`, `backend/Fileinfo.ml`, `backend/AisAnnot.ml` | GREEN (`lake build LCC.Backend.PrintAsmaux`) |
| `X86/PrintOp.lean` | `x86/PrintOp.ml` | GREEN (`lake build LCC.X86.PrintOp`) |
| `X86/TargetPrinter.lean` | `x86/TargetPrinter.ml` (ELF_System + Target) | GREEN (`lake build LCC.X86.TargetPrinter`) |
| `Backend/PrintAsm.lean` | `backend/PrintAsm.ml` | GREEN (`lake build LCC.Backend.PrintAsm`) |

## Verified so far

`%.18g` (glibc round-half-even exact decimal) reimplemented on the Flocq
representation; checked with `#eval` against `ccomp -S` output for
pi, 1.5e300, 1e-7, 1, 2, 0, -0, 0.1, 12345, inf, nan, denormal min,
-1.0f, 2.5f, 0.1f, and `%.15F` (OCaml lexeme form) for 1., 0.1, 1.5e+300.

(Full coverage table, deviations, tests and gotchas are added at the end.)

The printer now also exposes `renderProgramWithFiles`: GNU debug source files
are passed through `Fileinfo.print_file` at the CompCert epilogue boundary,
before the final `.text` switch.
