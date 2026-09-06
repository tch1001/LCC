# Cparser.Unblock

`LCC.Cparser.Unblock` ports `cparser/Unblock.ml`, the C-front-end pass that
removes block declarations and expands compound literals into explicit
assignments and generated declarations.

## Covered surface

- scalar, array, struct, and union initializer lowering;
- local compound literals with explicit initialization statements;
- global compound literals with generated static declarations;
- expression expansion across calls, casts, conditionals, and sequence-point
  operators;
- block declaration removal, scope numbering, function-local collection, and
  global declaration traversal;
- optional `-g`-style `__builtin_debug` line/scope annotations.

## Lean adaptations

The OCaml mutable refs are represented by `PassState`, including the fresh-name
generator, local/global declaration accumulators, scope counter, current
function, and debug bookkeeping. `Config` supplies the initial environment,
fresh-name state, and `option_g`; `programWithDebug` additionally exposes the
otherwise side-effect-only debug scope events. Recursive transformations use
explicit fuel and total fallbacks for malformed hand-built ASTs; elaborated C
trees satisfy the valid-initializer cases used by CompCert.

Focused smoke tests cover local declaration lowering, global compound-literal
ordering, generated debug declarations/annotations, and debug scope events.

The module remains outside `LCC.lean` to avoid competing with the parallel
agent's shared integration work.
