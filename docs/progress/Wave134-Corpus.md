# Wave 134 — focused differential corpus

Label: `Corpus`

Date: 2026-10-08 (Asia/Singapore)

## Scope

Added only the assigned `tests/c/73_*.c` through `tests/c/84_*.c` sources and
this worker-owned receipt. No Lean module, harness, root import, build file, or
parent-owned status file was changed.

The twelve deterministic, self-checking programs cover:

- `73_abi_mixed_args.c`: interleaved integer/floating arguments beyond both
  register budgets, plus signed and unsigned narrow fixed arguments;
- `74_abi_scalar_returns.c`: signed/unsigned narrow returns, ordinary and wide
  integer returns, and single/double floating returns;
- `75_varargs_promotions.c`: the default promotions for signed and unsigned
  character and short types, enum and float, followed by exact wider types;
- `76_varargs_register_spill.c`: ten alternating `long long`/`double` pairs,
  forcing both variadic argument classes beyond their register save areas;
- `77_struct_roundtrip.c`: small, mixed scalar-class, and large hidden-result
  aggregate arguments and results under `-fstruct-passing`;
- `78_struct_indirect_return.c`: exactly typed indirect calls accepting and
  returning structures by value under `-fstruct-passing`;
- `79_float_conversion_edges.c`: in-range truncation at signed/unsigned integer
  boundaries and exactly representable float/double/integer round trips;
- `80_volatile_accesses.c`: volatile globals, arrays, qualified pointers,
  aggregate members, compound assignment, and increments;
- `81_indirect_mixed_calls.c`: exactly typed indirect calls with mixed scalar
  argument classes and enough arguments to exercise spill paths;
- `82_builtin_boundaries.c`: nonzero endpoint inputs to count-leading/trailing
  zero builtins, byte swaps, generic select, expect, memory barrier, a zero-byte
  aligned copy, and small/large non-overlapping aligned copies;
- `83_preprocessor_rescan.c`: argument prescan, two-stage token pasting and
  stringification, recursive rescanning, X macros, line splicing, and a C99
  variadic macro;
- `84_preprocessor_conditionals.c`: command-line definitions, `defined`,
  arithmetic conditional expressions, `#undef`, line splicing, excluded
  branches, and macro stringification under `-std=c11`.

The tests avoid unsequenced side effects, overlapping copies, mismatched
function-pointer or `va_arg` types, out-of-range floating-to-integer
conversions, and zero inputs to `clz`/`ctz`.

## Validation

All work used the isolated source directory
`/tmp/lcc-wave134/corpus-new`. Its twelve C sources were byte-identical to the
repository sources at validation time.

Reference compiler and LCC baseline:

```text
b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382  /home/degen2/lcc/ccomp
9088c7238ba7cbf00e492643348aa3ff297495d6b7af20ced8f33909846972b3  .lake/build/bin/lcc
```

Both hashes and the size, modification time, and inode of each executable were
unchanged across the differential run.

Each final source compiled and linked with upstream `ccomp -Wall -Werror`,
using its declared `// FLAGS:` where present, and its executable returned zero.
The focused differential command was:

```text
TEST_DIR=/tmp/lcc-wave134/corpus-new TIMEOUT=180 RUNTIMEOUT=20 \
  bash tests/run.sh \
  73_abi_mixed_args 74_abi_scalar_returns 75_varargs_promotions \
  76_varargs_register_spill 77_struct_roundtrip \
  78_struct_indirect_return 79_float_conversion_edges \
  80_volatile_accesses 81_indirect_mixed_calls \
  82_builtin_boundaries 83_preprocessor_rescan \
  84_preprocessor_conditionals
```

All twelve full-stem filters selected exactly one source. All twelve programs
matched CompCert in exit status and stdout, and all returned zero. Eight
assemblies were byte-identical. The other four differences were accepted by
the existing ordering classifier; no unexplained assembly difference remained.

```text
73_abi_mixed_args            identical  identical  ok exit=0
74_abi_scalar_returns        identical  identical  ok exit=0
75_varargs_promotions        identical  identical  ok exit=0
76_varargs_register_spill    identical  identical  ok exit=0
77_struct_roundtrip          identical  identical  ok exit=0
78_struct_indirect_return    identical  identical  ok exit=0
79_float_conversion_edges    DIFF(12)   ordering   ok exit=0
80_volatile_accesses         identical  identical  ok exit=0
81_indirect_mixed_calls      identical  identical  ok exit=0
82_builtin_boundaries        DIFF(12)   ordering   ok exit=0
83_preprocessor_rescan       DIFF(42)   ordering   ok exit=0
84_preprocessor_conditionals DIFF(8)    ordering   ok exit=0
```

`git diff --check` passed for all added paths. No Lake build applies to this
C-and-documentation-only change.

Raw validation artifacts are retained under `/tmp/lcc-wave134/corpus-new`,
with executable hash and stat receipts directly under `/tmp/lcc-wave134`.

## Limits

- Validation is the configured x86-64 CompCert target and does not establish
  cross-target ABI coverage.
- Internal aggregate calls exercise CompCert's structure-passing lowering in
  one translation unit; this does not replace a separately compiled foreign
  ABI interoperability suite.
- The volatile program checks generated behavior and assembly parity, but no
  external device mutates the objects between accesses, so runtime output alone
  cannot prove the exact number of volatile loads and stores.
- The preprocessing cases cover the listed ISO and driver paths, not every
  supported GNU preprocessing extension.
- This focused addition does not change or make a production-readiness claim
  about the known wider corpus or compiler.
