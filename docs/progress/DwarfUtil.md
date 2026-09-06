# DWARF utilities

`LCC.Debug.DwarfUtil` ports the pure helpers from `debug/DwarfUtil.ml`:
entry construction and tree traversal/folding, DWARF form/tag names and
codes, operation codes, ULEB128/SLEB128 size calculations, and location
expression sizing.

The Lean version uses structural/pure recursion for the fold and arithmetic
helpers, and an explicit finite-tree callback traversal for the source's
effectful iterator. It retains no OCaml references or mutable counters.

Verification:

- strict warning-as-error compilation;
- focused standalone build;
- no forbidden proof escapes.
