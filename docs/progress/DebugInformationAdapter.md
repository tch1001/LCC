# Debug-information/DWARF generator adapter

`LCC.Debug.DebugInformationAdapter` connects the persistent
`DebugInformation.State` collector to the read-only `Dwarfgen.Information`
boundary. Atom-to-section and atom-to-name conversion remain explicit inputs,
as do target/configuration services; no mutable global tables are recreated.

`runDiab` and `runGnu` preserve the generator's `Except String` result and
explicit counter state.

Verification:

- strict warning-as-error compilation;
- focused standalone build and state-shape guard;
- no forbidden proof escapes.
