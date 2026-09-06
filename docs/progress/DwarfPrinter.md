# DWARF printer

`LCC.Debug.DwarfPrinter` ports `debug/DwarfPrinter.ml` and its functor
interface:

- target callbacks are explicit and typed;
- abbreviation tables, DIE attributes, locations, ranges, strings, and both
  Diab and GNU entry formats are emitted;
- the pure printer returns `String`, while `printDebugIO` provides the
  explicit `IO.FS.Handle` adapter;
- mutable OCaml label/abbreviation tables are represented by explicit state;
- tree traversal is structurally terminating with explicit size-derived fuel.

Verification:

- `lake env lean -DwarningAsError=true LCC/Debug/DwarfPrinter.lean`;
- `lake build LCC.Debug.DwarfPrinter`;
- forbidden proof-escape scan clean.
