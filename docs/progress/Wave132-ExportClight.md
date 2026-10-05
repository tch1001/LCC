# Wave 132 — ExportClight temporary names

`ExportBase` now models CompCert's mutable `temp_names` table as an explicit
pure list.  It provides `_t'1`-style spelling relative to
`Camlcoq.first_unused_ident`, atom-first lookup, duplicate/source-atom
exclusion, and lexicographically sorted temporary definitions.

`ExportClight` now ports `name_expr`, `name_stmt`, `name_lblstmts`,
`name_function`, `name_globdef`, and `name_program`.  The serializer accepts an
optional `firstUnused` value; supplying it collects generated temporaries and
uses their names consistently in declarations, expressions, statements, and
program envelopes.  Omitting it preserves the existing numeric-positive
output for current callers.

Focused guards cover:

- source atoms winning over generated names;
- `_t'1`, `_t'10`, and source-compatible lexicographic definition order;
- temporary discovery from `fn_temps`, `Sset`, and `Etempvar`;
- consistent temporary uses in function declarations and bodies;
- unchanged numeric output when `firstUnused` is omitted.

Runtime wiring remains separately owned.  `Clightgen.renderClight` should pass
`firstUnused := some (Pos.ofNat 128)` in canonical mode and
`firstUnused := some (Atoms.first_unused_ident atoms)` in short mode.  This is
the same base used by `SimplExpr`; normalization may allocate later identifiers
per function, but `ExportBase.name_temporary` still computes every display
name relative to this compilation-unit base, matching OCaml.

Validation:

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Export/ExportBase.lean`
- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Export/ExportClight.lean`
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Export.ExportBase`
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Export.ExportClight`
