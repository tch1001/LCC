# Cparser.Checks

`LCC.Cparser.Checks` ports `cparser/Checks.ml`/`.mli`.

## Covered surface

- source-ordered folds and iterators over statements and initializers;
- program traversal with the evolving C typing environment;
- unknown-attribute diagnostics;
- unused local-variable and parameter diagnostics;
- non-stack-local analysis used by branchless conditional checking;
- safe-expression/cast analysis and non-linear conditional diagnostics.

## Lean adaptations

OCaml's global `Diagnostics` state is an explicit `Diagnostics.Diag`
computation. `CheckConfig.initialEnv` replaces `Env.Init.initial ()`, and
`CheckConfig.option_Obranchless` replaces the corresponding command-line
flag. Recursive expression, initializer, statement, and program traversals
use explicit structural fuel; this makes malformed or adversarial ASTs total
without changing ordinary source-order behavior.

Warning output is rendered by `Diagnostics.Diag.renderedMessages`, so checks
can be tested without writing to stderr.

