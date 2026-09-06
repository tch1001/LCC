# Clight normalization

`LCC.Export.Clightnorm` ports the pure rewriting boundary from
`export/Clightnorm.ml`:

- memory-reading lvalues are named with generated temporaries;
- expression, statement, labeled-statement, function, fundef, and program
  normalization are available as pure functions;
- the OCaml temporary/trail references are represented by explicit `StateM`;
- canonical temporary selection preserves the `[128, 4095]` interval.

Verification:

- `lake env lean -DwarningAsError=true LCC/Export/Clightnorm.lean`;
- `lake build LCC.Export.Clightnorm`;
- focused guards for lvalues and temporary selection;
- no forbidden proof escapes.

The filesystem-writing/debug integration remains outside this pure module.
