# DWARF generator

`LCC.Debug.Dwarfgen` ports the pure/stateful generation boundary from
`debug/Dwarfgen.ml`:

- type entries, composite members, arrays, enums, function types, variables,
  locations, lexical ranges, and compilation units;
- DIAB and GNU entry assembly;
- explicit generator counters, subrange cache, section base, and GNU string
  table;
- typed `Target`, `Configuration`, and `Information` boundaries with
  `Except String` for missing source data.

`LCC.Debug.DebugInformationAdapter` supplies `Information` directly from the
persistent collector state. Target-specific configuration and the final
printer remain explicit services.

Verification:

- strict warning-as-error compilation;
- standalone build and forbidden-proof scan;
- no partial/unsafe definitions or custom axioms.
