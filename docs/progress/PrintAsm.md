# x86 ELF assembly printer port (PrintAsmaux / PrintOp / TargetPrinter / PrintAsm)

Status: IN PROGRESS — PrintAsmaux, PrintOp, TargetPrinter green; PrintAsm being written.

Files (all under `LCC/`, pure Lean, no IO, `StateM`-based `emit`):

| Lean file | OCaml source | Status |
|---|---|---|
| `Backend/PrintAsmaux.lean` | `backend/PrintAsmaux.ml`, `backend/Fileinfo.ml`, `backend/AisAnnot.ml` | GREEN (`lake build LCC.Backend.PrintAsmaux`) |
| `X86/PrintOp.lean` | `x86/PrintOp.ml` | GREEN (`lake build LCC.X86.PrintOp`) |
| `X86/TargetPrinter.lean` | `x86/TargetPrinter.ml` (ELF_System + Target) | GREEN (`lake build LCC.X86.TargetPrinter`) |
| `Backend/PrintAsm.lean` | `backend/PrintAsm.ml` | pending |

## Verified so far

`%.18g` (glibc round-half-even exact decimal) reimplemented on the Flocq
representation; checked with `#eval` against `ccomp -S` output for
pi, 1.5e300, 1e-7, 1, 2, 0, -0, 0.1, 12345, inf, nan, denormal min,
-1.0f, 2.5f, 0.1f, and `%.15F` (OCaml lexeme form) for 1., 0.1, 1.5e+300.

(Full coverage table, deviations, tests and gotchas are added at the end.)
