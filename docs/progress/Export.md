# Export serializers

The pure export stack is now available as:

- `LCC.Export.ExportBase` — Coq text combinators, numeric/value encodings,
  external-function names, global-variable definitions, and run metadata;
- `LCC.Export.ExportCtypes` — C types, attributes, bitfields, members, and
  composite definitions;
- `LCC.Export.ExportCsyntax` — Csyntax expressions, statements, functions,
  global definitions, and complete Coq program text.
- `LCC.Export.ExportClight` — Clight expressions, normalized statement forms,
  functions with temporaries, global definitions, and complete Clight program
  text.

The OCaml `Format` output channel and mutable Camlcoq atom tables are replaced
by returned `String` values and explicit `Ident → String` atom functions.
The serializers retain the source constructor names and list/option shapes,
including generated `Csyntax.program` envelopes. Recursive type and AST
printers use explicit structural-size fuel; no `partial` recursion is needed.
The Csyntax envelope now also emits the final `Logic.I` proof argument to
`mkprogram`, matching `ExportCsyntax.ml` and making the generated Coq term
well-formed rather than stopping one constructor argument early.

Verification:

- `lake build LCC.Export.ExportBase LCC.Export.ExportCtypes LCC.Export.ExportCsyntax LCC.Export.ExportClight`
- strict `warningAsError` compilation of all three modules;
- focused kernel-evaluated guards for operators, values, and empty syntax
  lists;
- no changes to the active frontend/backend files or shared `LCC.lean`.

The filesystem-writing export driver remains a separate boundary because it
depends on the active C2C/Clight pipeline and IO; the pure Clight serializer is
now included above.
