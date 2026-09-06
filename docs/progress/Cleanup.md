# Unused C-declaration cleanup port

`LCC.Cparser.Cleanup` ports `cparser/Cleanup.ml` and its `program` entry
point.

Completed:

- recursive reference collection through C types, expressions, initializers,
  declarations, statements, assembly operands, functions, fields, and enums;
- externally visible global seeding, repeated reachability saturation, and
  removal of unreferenced functions, variables, composites, typedefs, and
  enum definitions;
- source-compatible storage/inline visibility rules and accumulator order;
- pure identifier-set threading in place of OCaml mutable `IdentSet` and
  explicit bounded fuel for all mutually recursive AST traversals.

The OCaml debug-table cleanup side effect is intentionally omitted from the
pure result; declaration reachability and the resulting program are retained.
This is unverified frontend glue, matching the status of CompCert's OCaml
module, and uses no `partial`, `unsafe`, axioms, or evaluator escapes.
