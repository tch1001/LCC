# End-to-end debug-to-assembly adapter

`LCC.Debug.DebugToAsm` composes the explicit boundaries without introducing
global state. It first performs the assembly printer's metadata pass, so the
debug collector sees the same printed-symbol, function-range, and source-label
events as CompCert:

1. `PrintAsm.renderProgramWithMetadata` records the printer events;
2. those events are folded into `DebugInformation.State`, together with
   `DebugInformationAdapter.Naming`;
3. `Dwarfgen` produces typed `debug_entries` through `runGnu` or `runDiab`;
4. generated entries feed `PrintAsmAdapter` and the final pure x86 assembly
   render.

`renderGnuProgram` and `renderDiabProgram` return `Except String String`, so
callers can decide how to report errors or perform filesystem IO. The module
does not fabricate collector data; when `option_g` is disabled it bypasses
DWARF generation and uses the ordinary printer, matching CompCert's
`PrintAsm.print_program` branch. It does not modify the active driver or
shared printer files.

Verification: strict warning-as-error compilation and standalone module build.
