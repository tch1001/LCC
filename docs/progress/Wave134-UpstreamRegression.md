# Wave 134 — complete upstream regression runner

Date: 2026-10-08 (Asia/Singapore)

## Owned changes

- `tests/upstream-regression.sh`
- `docs/progress/Wave134-UpstreamRegression.md`

No Lean changes or Lake builds are part of this assignment.

## Coverage and oracle

The runner reads the actual pinned regression Makefile with GNU make, expanding
the architecture-dependent names for `ARCH=x86`, `MODEL=64`, `BITSIZE=64`.
Revision: `3cee71da48df9585167d151076371ef3835bb82c`.

| Upstream variable | Cases | Execution |
| --- | ---: | --- |
| `TESTS` | 44 | Compile, run, upstream `Runtest`, differential |
| `TESTS_COMP` | 25 | Compile, run, upstream `Runtest`, differential |
| `TESTS_DIFF` | 1 | `NaNs`: compile/run differential, no fixture |
| `EXTRAS` | 24 | Compile to nonempty assembly only |
| `FAILURES` | 1 | `funct1`: excluded and recorded |

Total selected: 94. There are no hand-selected cases, case filters, additional
exclusions, expected-failure waivers, or matching-reference-crash acceptance.
The flags reproduce upstream's `-stdlib`, `-dparse`, `-dc`, `-dclight`, `-dasm`,
`-fall`, `-DARCH_x86`, and `-DMODEL_64`; link libraries come from `LIBS` in the
expanded Makefile. `EXTRAS` use `-S` and are never linked or executed.

The actual `regression/Runtest` was read and is used on captured stdout/status.
It selects fixtures in this order: `Results/name-x86-64`, `Results/name-x86`,
`Results/name-64`, `Results/name`. It uses `cmp -s`, with no numeric, floating,
whitespace, or NaN tolerance. Both compiler outputs must pass that oracle and
match each other byte for byte; runtime statuses are separate and must be zero.
The runner preserves `.cond` evaluation in compiled mode with `INTERP` unset.
Both conditions present in this revision (`funptr2`, `packedstruct1`) select
normal execution on this target. Unexpected condition skips/failures are
reported as failures rather than silently reducing the manifest.

`varargs3` has no upstream fixture, despite its `TESTS_COMP` membership.
Consistent with `Runtest`, it must execute successfully and match the reference
compiler. `NaNs` always uses only successful differential execution, with no
fixture and no output canonicalization.

This is a complete upstream compatibility suite. It retains target-specific
representation checks and upstream probes explicitly described as ill-defined
(`funptr2`, `alias`), as requested; it does not establish defined ISO C behavior
for all 94 sources. Such membership does not waive any observed failure.

## Isolation and reproducibility

Defaults point at the current `.lake/build/bin/lcc`, upstream `ccomp`, runtime,
and `test` checkout; the corresponding environment variables are documented
by `--help`. The source checkout must be clean and match the superproject's
gitlink. The runner archives that revision into independent reference and LCC
artifact copies and never compiles in the source checkout.

Artifacts retain the expanded manifest, fixture choices, exclusions, source
copies, commands, per-compiler compile/run stdout, stderr and status, upstream
`Runtest` diagnostics, differential output, and summaries. Missing inputs,
failed compiles/runs/oracles, all timeouts, changed binaries/runtime/config,
changed source hashes/status, or a changed source revision cause failure.
The loop continues after a case failure to inventory the complete manifest.
`artifacts.sha256` hashes every retained regular file or file symlink except
itself, including an initial copy of the runner. Both manifest creation and
`sha256sum --check --strict --quiet` must succeed; unreadable artifacts or a
verification failure fail the run.

## Exploratory validation

The initial run uses an immutable copy of the then-current built LCC:

```text
394868d21f58e144350d16439c823a4b72ab4740b52b79fa1624651887635e5d
/tmp/lcc-wave134/upstream-regression-explore.iGfi3s/lcc
```

The live executable's hash and stat were checked before and after copying;
the snapshot hash matches and its mode is read-only executable. This avoids
concurrent rebuilds changing the exploratory compiler. Source checkout:
`/tmp/lcc-wave134/upstream-small-tests`; artifacts and live log:
`/tmp/lcc-wave134/upstream-regression-explore.iGfi3s/run` and `run.log` in its
parent directory.

```sh
UPSTREAM_TEST_DIR=/tmp/lcc-wave134/upstream-small-tests \
LCC=/tmp/lcc-wave134/upstream-regression-explore.iGfi3s/lcc \
UPSTREAM_REGRESSION_WORK=/tmp/lcc-wave134/upstream-regression-explore.iGfi3s/run \
TIMEOUT=180 RUNTIMEOUT=30 tests/upstream-regression.sh
```

The complete exploratory run exited **1**, with **93 passed, 1 failed, 94
selected, 1 upstream exclusion**, and all stability checks passing:

| Group | Passed | Failed |
| --- | ---: | ---: |
| `TESTS` | 43 | 1 |
| `TESTS_COMP` | 25 | 0 |
| `TESTS_DIFF` | 1 | 0 |
| `EXTRAS` | 24 | 0 |

The sole failure was `floats`: upstream ccomp compiled and ran the 7,937-line
source and passed its `0 error(s) detected.` fixture, while LCC compilation hit
the unchanged 180-second timeout. The runner recorded `timeout` in
`run/cases/floats/lcc.compile.status`, left LCC execution as `not-run`, reported
the failure immediately, and continued through every remaining case. Both
compile stdout and stderr were empty. No observed failure was waived.

All 69 other executable cases matched reference stdout and zero status; all 24
extras produced nonempty assembly with both compilers. `NaNs` matched all
17,574 bytes with SHA-256
`33e8598e97017f8fb1ebdd5efd72d18a1136ed87dbe93129a72a455b4bddcf32`.
Platform fixture selection used `initializers-64`, `sizeof1-64`, and
`packedstruct1-64`; `builtins-x86` came from Makefile architecture expansion.

Stable before/after hashes:

```text
b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382  ccomp
394868d21f58e144350d16439c823a4b72ab4740b52b79fa1624651887635e5d  LCC snapshot
f527b74c7e9f0cc66878941d90af631423986052b0af01e649446fc3e223cbd5  libcompcert.a
1e083adc836bd969ef895e1a1537aa9fbdfc3623403073eebef3fd490a585822  Makefile.config
```

The source checkout remained clean, its tracked file hashes were unchanged,
and its revision stayed at the pinned gitlink. Syntax and whitespace checks
passed. Negative preflight checks for a missing suite, missing LCC, and an
attempted case filter all failed as required; their logs are in
`/tmp/lcc-wave134/upstream-regression-preflight.gduQ8O`.

The initial run predates the aggregate-manifest addition. Its exact executed
script was retained as `run/runner.sh` before the addition, and the completed
artifacts were sealed afterward without rerunning any test. The artifact note
records this distinction. `run/artifacts.sha256` covers all runner artifacts;
the parent directory's `artifacts.sha256` additionally covers the immutable
compiler snapshot, source-copy provenance, outer log, and runner exit status.
Both manifests verified successfully: 3,885 entries under `run` and 3,894
entries in the parent directory. Read-error negative controls confirmed that
manifest verification fails when a listed input is unavailable and that the
creation pipeline fails on an unreadable file symlink. Those controls and exit
statuses are retained at
`/tmp/lcc-wave134/upstream-regression-manifest-negative.Z3118E`.

## Cursor snapshot rerun — 94/94 pass

The parent supplied `/tmp/lcc-wave134/cursor-candidate.G4MTYt/lcc` after the
Lexer, Preparser, and parser-buffer performance fixes. This worker reran the
complete manifest with the existing runner and the unchanged 180-second
compilation limit. No runner changes, compiler source edits, or builds were
needed for this rerun.

```sh
UPSTREAM_TEST_DIR=/tmp/lcc-wave134/upstream-small-tests \
LCC=/tmp/lcc-wave134/cursor-candidate.G4MTYt/lcc \
UPSTREAM_REGRESSION_WORK=/tmp/lcc-wave134/upstream-regression-cursor.CdEvtB/run \
TIMEOUT=180 RUNTIMEOUT=30 tests/upstream-regression.sh
```

Result: **94 passed, 0 failed, 94 selected, 1 upstream exclusion;
stability=PASS; runner exit status 0**. The retained run started at
`2026-10-08T02:40:23Z` and finished at `2026-10-08T02:41:01Z`.

| Group | Passed | Failed |
| --- | ---: | ---: |
| `TESTS` | 44 | 0 |
| `TESTS_COMP` | 25 | 0 |
| `TESTS_DIFF` | 1 | 0 |
| `EXTRAS` | 24 | 0 |

All 188 compiler invocations succeeded. All 70 executable cases returned zero
for both compilers and matched exact differential stdout; upstream `Runtest`
also passed for every `TESTS` and `TESTS_COMP` execution. `floats` passed both
the checked-in fixture and exact differential checks. NaNs remained a
fixture-free differential. All 24 extras produced nonempty assembly without
execution. `funct1` remained the sole upstream-declared exclusion.

The snapshot's `inputs.sha256` was copied into the receipt directory and
verified before and after execution; it covers the supplied LCC, clightgen,
and floats source. LCC's stable hash was:

```text
7c3a1d70aa460976380d917439884a12cd17f1e566c3b2b4507213cb8f182632
```

Reference ccomp, runtime, and configuration hashes remained the values recorded
for the initial run. The pinned source clone remained clean with identical
tracked-file hashes and revision. All compiler/stat/source stability receipts
passed, and the runner copy matched the repository script at validation time.

Retained artifacts:

- `/tmp/lcc-wave134/upstream-regression-cursor.CdEvtB/run/summary.tsv`: all
  94 case results and separate compile/run statuses;
- `run/failures.tsv`: header only, with no failure entries;
- `run/cases/floats/`: successful reference/LCC compile, runtime, and upstream
  oracle artifacts;
- `run/artifacts.sha256`: 3,894 verified files, including the executed script;
- `artifacts.sha256` in the parent receipt directory: 3,902 verified files,
  additionally covering the candidate input receipt, outer log, timestamps,
  and runner status.

Aggregate manifest SHA-256 values:

```text
ebbe7a88230ba2c271405e329031686fa4a2899d920fbe9a5fb118cb80dd1d31  run/artifacts.sha256
4579bac2606d0a17a6579084663232a5adfc5f05e0e3f588a9216e45704bac15  artifacts.sha256
```

Both manifests passed strict verification during execution and again in an
independent verification command. That command also checked all 94 result
rows, all 188 compile statuses, every executable status, the empty failure
ledger, the candidate inputs, and the source checkout. The outer tool session
unexpectedly reported status 1 despite the retained runner status being 0;
the independent verification exited 0 and found no test or integrity failure.

## Blocker disposition and limits

Recommend closing the observed `floats` timeout blocker for this supplied
cursor snapshot. The earlier 93/94 failure receipt and its verified artifacts
remain intact. This complete pinned regression suite passes at the original
timeout, without new exclusions or failure waivers.

This receipt covers the configured x86-64 compiled regression suite, including
its target-specific and ill-defined compatibility probes. It does not replace
the parent's parser-scaling checks, proof validation, final checkpoint, or
final release gates, and makes no production-readiness claim.
