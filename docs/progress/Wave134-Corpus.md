# Wave 134 — focused differential corpus

Label: `Corpus`

Date: 2026-10-08 (Asia/Singapore)

## Scope

Added the assigned `tests/c/73_*.c` through `tests/c/84_*.c` sources, the
separately assigned `tests/upstream-smoke.sh` and `tests/abi-smoke.sh` runners,
and this worker-owned receipt. No Lean module, existing harness, root import,
build file, or parent-owned status file was changed.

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

## Upstream smoke runner

`tests/upstream-smoke.sh` is a separate behavior differential over the pinned
`CompCert-small-tests` submodule revision
`3cee71da48df9585167d151076371ef3835bb82c`. It does not call or modify
`tests/run.sh`.

The runner preflights every selected source and checked-in expected-output
file, requires the suite checkout to match the superproject's gitlink, and
fails when the suite, a source, expected output, compiler, runtime directory,
or required knucleotide input is unavailable. Every compile/link and runtime
invocation has an independent timeout. A timeout is recorded as `timeout`, not
accepted as an ordinary matching exit status.

For each compiler and case, compile stdout, compile stderr, compile status,
runtime stdout, runtime stderr, and runtime status are separate files. The
reference executable must exit zero and its stdout must first match the
upstream checked-in result; only then can matching LCC status and stdout pass.
This prevents equal reference/LCC failures from being accepted. Inputs,
suitability notes, compiler hashes and metadata, a TSV summary, and the
binary-stability gate are preserved in the artifact directory.

The default twelve cases are:

- ABI and calling convention: `regression/varargs2.c` exercises exact
  `va_arg` types, `va_copy`, libc `va_list` compatibility, register overflow,
  and structures through ellipses; `regression/telescopes.c` exercises mixed
  `int`, `long long`, and `double` calls and results;
- structures: `regression/struct8.c`, `struct11.c`, and `struct12.c` exercise
  small/mixed aggregates, nested bitfield aggregates, and a 256-byte aggregate
  result respectively, under upstream's `-fall` configuration;
- floating point: `regression/floats-basics.c` checks target IEEE literal
  rounding/representation, while `c/fftw.c`, `c/perlin.c`, and `c/almabench.c`
  provide generated-kernel and libm-heavy workloads;
- larger programs: `c/siphash24.c`, `c/lists.c`, and `c/knucleotide.c` add
  checked vectors, recursion/allocation/pointer mutation, and file/string/hash
  processing. Lists uses arguments `300 1` to retain both checks with bounded
  allocation and iteration counts; its stdout remains the checked-in result.

Suitability was assessed from the sources, their upstream Makefiles, and their
checked-in results, not inferred merely because `ccomp` produced output.
Known or plausible undefined-behavior candidates were not selected:
`regression/funptr2.c` labels its function-pointer arithmetic as undefined,
`singlefloats.c` reads an uninitialized value, `varargs3.c` retrieves the NULL
sentinel as `int *` without guaranteeing its variadic argument type,
`int64.c` contains a negative left shift and aliasing-based bit inspection,
and `c/sha3.c` forms some 32-bit words with promoted signed left shifts.
`floats-basics.c` does use CompCert's target-specific union representation
behavior; it is retained as an explicit same-target representation test, not
claimed as target-independent ISO behavior.

The exhaustive generated ABI suite was also inspected. A deterministic
25-random-function fixed-signature instance compiled and ran with `ccomp`, but
the first LCC translation unit exceeded 180 seconds. It was not put in this
bounded smoke set; this timeout is not treated as acceptable reference
behavior or as a passing differential.

The baseline command used a read-only clone of the pinned, locally
uninitialized submodule:

```text
UPSTREAM_TEST_DIR=/tmp/lcc-wave134/upstream-small-tests \
UPSTREAM_SMOKE_WORK=/tmp/lcc-wave134/upstream-smoke-baseline \
TIMEOUT=180 RUNTIMEOUT=90 tests/upstream-smoke.sh
```

All twelve cases compiled, linked, exited zero, matched their upstream expected
stdout, and matched between CompCert and LCC in stdout and exit status. The
runner nevertheless exited nonzero, correctly, because LCC changed during the
shared run:

```text
before  9088c7238ba7cbf00e492643348aa3ff297495d6b7af20ced8f33909846972b3
after   c3e7a0d6b80ba954ba6ef0180fdfdfc2dfeaa7b672c99f6e4e69fbe70433e7f9
```

The reference `ccomp` hash remained
`b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382`.
Therefore the twelve behavioral passes are a useful preliminary result but not
an authoritative final-binary receipt. The parent must rerun the command after
the final LCC binary is stable. No Lake build was run for this task.

## Mixed-object ABI smoke runner

`tests/abi-smoke.sh` builds independently compiled provider and consumer
objects with GCC, upstream CompCert, and LCC, links them with GCC and the
CompCert runtime, then runs each ABI feature separately. It is intentionally
separate from `tests/run.sh`. Missing compilers/runtime, compile or link
failures, binary changes during the run, and every timeout are hard failures.
Compile stdout, stderr, and status and runtime stdout, stderr, and status are
preserved independently, together with compiler hashes/stats, target settings,
suitability notes, expected stdout, and a TSV result matrix.

The generated C has matching declarations and definitions, exact `va_arg`
types, initialized objects, and in-range scalar conversions. GCC/GCC and
CompCert/CompCert are required controls for all features, including both
aggregate cases, so the expected source behavior is established independently
of the mixed-object probes. The exercised boundaries are:

- a fixed call with eight integer and ten floating arguments, exceeding both
  register budgets;
- a 16-byte mixed integer/SSE structure argument/result and a 48-byte hidden
  result structure;
- ten exact alternating `long`/`double` variadic pairs, overflowing both
  register classes;
- a scalar function-pointer callback crossing each compiler boundary; and
- an x86-64 assembly caller that verifies ten integer arguments, a nested call,
  the return value, and preservation of `%rbx` and `%r12` through `%r15`.

The candidate2 command was:

```text
ABI_SMOKE_WORK=/tmp/lcc-wave134/abi-smoke-candidate2-final.01CRED \
LCC=/tmp/lcc-wave134/candidate2/lcc TIMEOUT=180 RUNTIMEOUT=20 \
  tests/abi-smoke.sh
```

Compiler hashes remained stable:

```text
821af3c74506283c179ca413bb33e6b528805a4dd8a5c09df125e5ad560a9e89  /usr/bin/gcc
b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382  /home/degen2/lcc/ccomp
d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8  /tmp/lcc-wave134/candidate2/lcc
```

All 28 required mixed-object feature runs passed: GCC/LCC and GCC/CompCert
passed fixed scalar calls, varargs, callbacks, and callee-saved-register checks
in both directions; LCC/CompCert passed those plus both aggregate cases in both
directions. All 12 same-compiler controls also passed. The runner summary was
40 passes, zero required failures, and eight retained GCC aggregate diagnostic
failures.

After the timeout gate was tightened so that even a diagnostic aggregate probe
cannot time out successfully, the complete matrix was rerun at
`/tmp/lcc-wave134/abi-smoke-candidate2-recheck.Bjw7qB` with the same 40/0/8
result. `bash -n` passed for both new runners, both files are executable, and
the receipt and runner whitespace checks passed. `shellcheck` was unavailable.

The aggregate diagnostics are an upstream ABI limitation, not accepted C
undefined behavior and not isolated to this port. With `-fstruct-passing`,
CompCert x86-64 uses its private by-reference composite argument/result
convention rather than the platform GCC convention. Consequently:

- GCC callers with either LCC or ccomp providers exited 139 in `mix_small` and
  `rotate_large`; independent GDB backtraces identify those exact provider
  functions;
- LCC and ccomp callers with GCC providers reached the output checks but exited
  1 with incorrect aggregate values;
- the LCC and ccomp provider objects were byte-identical, with SHA-256
  `fed20b8a743109f81918d240c717c6cbf3aa7e475693996218f288f80875aa65`;
- LCC-to-ccomp and ccomp-to-LCC aggregate calls both passed, proving agreement
  with the upstream private aggregate convention.

The earlier parent candidate2 artifact `/tmp/lcc-abi-smoke.Ae2Aip` and log
`/tmp/lcc-wave134/abi-smoke-candidate2.log` reported the same
GCC-caller/LCC-provider status 139. The independent final artifacts retain
every failing probe rather than dropping it. GCC aggregate interoperability is
therefore explicitly excluded for both ccomp and LCC under this flag; the
scalar, variadic, callback, and callee-saved paths remain real GCC mixed-object
gates. This result does not claim general or production ABI readiness, and the
parent must rerun against the final binary.

## Limits

- Validation is the configured x86-64 CompCert target and does not establish
  cross-target ABI coverage.
- CompCert's `-fstruct-passing` aggregate convention is tested across separate
  LCC and ccomp objects, but is deliberately not GCC-compatible. GCC aggregate
  interoperability remains unsupported for both compilers on this target.
- The volatile program checks generated behavior and assembly parity, but no
  external device mutates the objects between accesses, so runtime output alone
  cannot prove the exact number of volatile loads and stores.
- The preprocessing cases cover the listed ISO and driver paths, not every
  supported GNU preprocessing extension.
- The upstream smoke set is representative rather than exhaustive. In
  particular, it does not replace the generated cross-object ABI suite, which
  exceeded the bounded baseline compile timeout.
- The upstream smoke baseline is intentionally not certified against one
  stable LCC executable because the binary changed during execution; a stable
  parent rerun remains required.
- The ABI smoke validates one candidate2 executable and a focused x86-64
  matrix, not every argument shape, optimization level, target, or final
  compiler binary.
- This focused addition does not change or make a production-readiness claim
  about the known wider corpus or compiler.
