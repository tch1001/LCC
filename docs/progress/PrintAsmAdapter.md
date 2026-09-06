# Assembly/DWARF printer adapter

`LCC.Debug.PrintAsmAdapter` connects the pure x86 `PrintAsm` boundary to the
pure `DwarfPrinter` boundary.

- `target` derives x86 ELF section, symbol, label, pointer-size, and comment
  spelling from explicit assembly configuration;
- `debugHook` converts already-generated `DwarfTypes.debug_entries` into the
  `PrintAsm.DebugHook` state action;
- `printProgramWithDebug` and `renderProgramWithDebug` expose effectful and
  pure-string forms respectively.
- `printProgramWithDebugFiles` and `renderProgramWithDebugFiles` preserve the
  GNU collector's source-file enumeration, emitting `.file` directives before
  the epilogue's final `.text` switch.

The collector/generator remains an explicit upstream input: this adapter does
not fabricate debug entries or mutate `DebugInformation.State`. It also does
not modify active printer, driver, or shared import files.

Verification:

- `lake env lean -DwarningAsError=true LCC/Debug/PrintAsmAdapter.lean`;
- `lake build LCC.Debug.PrintAsmAdapter`;
- empty-program smoke test through `renderProgramWithDebug`.
