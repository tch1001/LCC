# Cparser.Ceval

`LCC.Cparser.Ceval` ports `cparser/Ceval.ml`/`.mli`, the compile-time
evaluator and ISO C constant-expression recognizer.

## Covered surface

- signed and unsigned 64-bit integer normalization, division, remainder,
  shifts, and bitwise operators;
- integer, pointer, array, string, wide-string, enum, and boolean casts;
- constant evaluation for unary/binary/conditional/sizeof/alignof/cast
  expressions;
- `integer_expr`, `constant_expr`, and recursive constant-initializer and
  lvalue recognition.

## Lean adaptations

OCaml `int64` values are represented as `Int` with explicit signed 64-bit
normalization. Expression evaluation and constant-recognition recursion use
bounded fuel, keeping malformed ASTs total while preserving ordinary
source-order semantics. The environment and machine configuration remain
explicit through `Env.t`, `Cutil`, and `Machine.config`.

Focused compilation and semantic smoke tests cover wrapping (`-1` to
`unsigned char`), signed and unsigned division, string-to-pointer constants,
and static versus automatic lvalue recognition.

The module remains outside `LCC.lean` until the shared OC-1 import integration
is safe to update alongside the parallel agent's work.
