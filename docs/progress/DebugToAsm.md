# End-to-end debug-to-assembly adapter

`LCC.Debug.DebugToAsm` composes the explicit boundaries without introducing
global state:

1. `DebugInformation.State` and `DebugInformationAdapter.Naming` feed
   `Dwarfgen` through `runGnu` or `runDiab`;
2. generator failures remain `Except String` errors;
3. generated `debug_entries` feed `PrintAsmAdapter` and the pure x86 assembly
   renderer.

`renderGnuProgram` and `renderDiabProgram` return `Except String String`, so
callers can decide how to report errors or perform filesystem IO. The module
does not fabricate collector data and does not modify the active driver or
shared printer files.

Verification: strict warning-as-error compilation and standalone module build.
