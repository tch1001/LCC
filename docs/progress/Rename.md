# Cparser.Rename

`LCC.Cparser.Rename` ports `cparser/Rename.ml`/`.mli`, the alpha-renaming
pass over CompCert's elaborated C intermediate representation.

## Covered surface

- public-global and builtin-name reservation;
- collision-free renaming of static/local identifiers and anonymous names;
- identifier rewriting in types, constants, expressions, initializers,
  declarations, statements, function definitions, enums, and global
  declarations;
- block-local declaration threading and parameter/local scope handling.

## Lean adaptations

The OCaml persistent identifier maps and string sets are represented by the
existing pure `Cutil.IdentMap` and explicit `Std.TreeMap`/list state. Since
Lean does not use OCaml's global builtin-environment refs, the source-shaped
`program` entry point uses an empty `Env.Initial`; `programWithInitial` accepts
the explicit builtin environment needed by the eventual driver. Malformed
unbound references are left unchanged rather than raising the OCaml fatal
error. Recursive AST traversals use structural fuel and preserve the normal
source-order behavior.

Focused compilation and smoke tests cover public-name reservation, collision
suffixes, builtin reservation, parameter/local scope threading, and rewritten
variable references.

The module remains outside `LCC.lean` to avoid competing with the parallel
agent's shared integration work.
