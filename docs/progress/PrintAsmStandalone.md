# Standalone assembly program printer

`LCC.Backend.PrintAsm` ports the program/function/global-initializer boundary
from `backend/PrintAsm.ml` on top of the existing explicit `PrintAsmaux.PM`
state and x86 ELF `TargetPrinter`.

The port includes:

- x86 function section selection, labels, alignment, symbol visibility,
  source locations, CFI boundaries, literal pools, jump tables, and function
  metadata;
- integer, floating-point, space, and address initializers, including string
  literal `.ascii` output and common/local common symbols;
- global-definition traversal and AIS annotation section emission;
- version/options, non-executable-stack, and optional debug-emission hooks;
- `renderProgramWithMetadata`, which exposes the symbol, function-address,
  and source-label events that CompCert sends to its debug backend;
- `renderProgram`, a pure string adapter for callers that own filesystem or
  process IO.

The DWARF generator remains an explicit `DebugHook`; the metadata adapter keeps
the printer independent of mutable debug state while preserving the event
ordering needed by DWARF. This file does not modify `PrintAsmaux`,
`TargetPrinter`, or active driver and frontend files. The completed printer and
debug adapters are imported by `LCC.lean`.

Verification:

- `lake env lean -DwarningAsError=true LCC/Backend/PrintAsm.lean`;
- `lake build LCC.Backend.PrintAsm`;
- an empty-program smoke test produces the CompCert version header and
  `.note.GNU-stack` section.
