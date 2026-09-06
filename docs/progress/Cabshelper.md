# Cabshelper port

`LCC.Cparser.Cabshelper` ports `cparser/Cabshelper.ml`.

Completed:

- specifier predicates `isStatic`, `isExtern`, `isInline`, and `isTypedef`;
- location extraction for every `Cabs.definition` and `Cabs.statement` form;
- `string_of_loc` with the same `file:line` representation.

The OCaml `format_loc` callback writes to a `Format.formatter`. Lean keeps
the glue pure and exposes the formatted fragment as `String`; this preserves
the observable text while avoiding formatter state in the parser AST.

No proof obligations or axioms are introduced; this module is unverified
driver glue just like its CompCert OCaml counterpart.
