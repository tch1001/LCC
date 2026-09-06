# C intermediate-AST printer port

`LCC.Cparser.Cprint` ports `cparser/Cprint.ml` and its public `Cprint.mli`
surface as pure Lean functions over `LCC.C`.

Completed:

- source/debug identifier modes, locations, C constants, attributes, and
  integer/floating type names;
- C declarator parenthesization for pointers, arrays, and function types;
- expression precedence/associativity, calls, builtins, compound initializers,
  statements, declarations, functions, composites, enums, pragmas, and
  complete programs;
- source-compatible printer aliases (`ident`, `typ`, `exp`, `stmt`,
  `program`, and related functions) alongside explicit configuration APIs.

The OCaml `Format` formatter and mutable flags are represented by `Config` and
deterministic `String` output. Recursive diagnostic printers use a large,
structurally decreasing fuel parameter, so they remain total and do not use
`partial`, `unsafe`, or axioms. As in CompCert, this is unverified glue rather
than part of the semantic proof chain.
