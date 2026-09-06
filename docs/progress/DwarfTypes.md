# DWARF data types

`LCC.Debug.DwarfTypes` ports the typed DWARF data model from
`debug/DwarfTypes.mli`: encodings, location expressions, ranges, tag payloads,
entry trees, location/range/string tables, and the target-printer interface.
`LCC.Debug.DebugTypes` ports the source-debug type/global/local metadata
records from `debug/DebugTypes.mli`.

`LCC.Debug.Debug` now uses the real `DwarfTypes.debug_entries` type rather than
an opaque placeholder. The filesystem-writing DWARF generator and printers
remain separate implementation boundaries.

Verification:

- strict warning-as-error compilation of `DwarfTypes`, `DebugTypes`, and
  `Debug`;
- focused standalone builds for all three modules;
- no forbidden proof escapes.
