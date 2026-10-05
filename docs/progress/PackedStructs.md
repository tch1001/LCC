# Cparser.PackedStructs

`LCC.Cparser.PackedStructs` ports `cparser/PackedStructs.ml`, the experimental
packed-struct and byte-swapped-field pass.

## Covered surface

- `packed`/`__packed__` attribute parsing and alignment rewriting;
- byte-swapped-field tracking for packed structs;
- transformed l-value reads and writes through the appropriate swap builtins;
- pre/post increment and compound-assignment expansion through the existing
  temporary transformation layer;
- constant byte-swapping in aggregate initializers;
- declaration, function, composite, typedef, enum, and pragma traversal.

## Lean adaptations

The OCaml global hash table and reversed-builtin flag are represented by an
explicit persistent `SwapSet` and `Config`. `Config.initial` supplies the
front-end environment, including builtin declarations. The x86-64 default uses
the same generic and target builtin environment as `C2C.builtins`, so the
ordinary `program` entry point can resolve `__builtin_bswapNN` just as
`Env.initial()` does upstream; `useReversed` preserves the source's
PowerPC-style path for callers targeting that convention. Malformed input
that would trigger an OCaml diagnostic/fatal error is left unchanged, while
valid elaborated C follows the source transformation.

Focused smoke tests cover packed alignment, byte-swapped reads through
`__builtin_bswap32`, and constant initializer conversion (`1` to `0x01000000`
for a 32-bit field).

The module remains outside `LCC.lean` to avoid competing with the parallel
agent's shared integration work.
