# Cparser.StructPassing

`LCC.Cparser.StructPassing` ports `cparser/StructPassing.ml`, the ABI pass that
eliminates composite values returned from functions and passed as parameters.

## Covered surface

- scalar, reference, and small-integer aggregate return classification;
- callee-reference, caller-reference, and flattened integer-argument passing;
- function-type, parameter, call, assignment, initializer, declaration, and
  statement rewriting;
- generated result/argument temporaries and aggregate loads/stores;
- x86-64 byte order, alignment, unaligned-access handling, and struct-return
  attributes;
- source-shaped program traversal for declarations, definitions, composites,
  typedefs, enums, and pragmas.

## Lean adaptations

The OCaml global ABI flags, gensym counter, and temporary accumulator are
represented by `Config` and an explicit `PassState`/`StateM` computation.
`Config` also provides the initial environment and interpreter override, so
the default `program` API follows the configured x86-64 machine while
`programWithConfig` exposes the other CompCert ABI modes for callers and
focused tests.

Recursive traversals use explicit fuel and total fallbacks for malformed
hand-built ASTs; valid elaborated C follows the source transformation. Focused
smoke tests cover reference returns, caller-side references, flattened
arguments, generated temporaries, and rewritten function signatures.

The module remains outside `LCC.lean` to avoid competing with the parallel
agent's shared integration work.
