# Cutil

LCC.Cparser.Cutil is a pure Lean port of the core utilities in
cparser/Cutil.ml, kept outside the shared LCC.lean import list while the
front-end ports are being integrated.

Implemented surface:

- identifier set/map helpers and bounded typedef unrolling;
- attribute union, subtraction, inclusion, classification, alignment, packing,
  and type-attribute transformations;
- type compatibility/equality checks, machine-dependent sizes and alignments,
  incomplete-type detection, composite layout metadata, offsets, and array-size
  checks;
- C type classification and usual conversions;
- l-value, cast, assignment, bit-field, volatile, and flexible-array
  predicates;
- expression/statement constructors and pure expression/initializer/statement
  substitution;
- default initializers for scalar, pointer, array, struct, and union types.

The port makes three deliberate Lean adaptations:

- Env lookup failures are totalized as conservative Option/fallback results
  rather than OCaml exceptions;
- sizes and offsets use Nat/Option Nat, while source-level C constants and
  array bounds remain Int;
- mutable custom-attribute registration and diagnostic output are not global
  effects; canonical attribute classification and formatloc are pure.

All recursive traversals use explicit fuel. The module contains no sorry,
unsafe, partial, native_decide, or bv_decide. Focused semantic smoke tests
cover typedef unrolling, x86-64 integer sizing, usual integer conversion,
casts, l-values, null-pointer assignment, struct size/offset, and default
initialization.

