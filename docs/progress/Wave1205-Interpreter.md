# Wave 2026-12-05 — upstream interpreter regression

## Scope and upstream rules

Owned: `LCC/Driver/Interp.lean`, `LCC/Driver/InterpRuntime.lean`,
`tests/interpreter-regression.sh`, this receipt. No changes to shared status
files or other owners' files.

Read `driver/Interp.ml`, `test/regression/{Makefile,Runtest,funptr2.cond}` and
all test Makefiles. Only regression runs interpreter-mode tests: 44 `TESTS`
and one `TESTS_DIFF` (`NaNs`). `TESTS_COMP`, `EXTRAS`, and `FAILURES` are not
members of the upstream interpreter loops. `funptr2` is run, with its upstream
`INTERP=1` condition expecting undefined behavior; both interpreters must exit
126 and stdout must still match byte for byte. No test is skipped or waived.

The existing `/home/degen2/lcc/test` is now a clean initialized checkout at
`3cee71da48df9585167d151076371ef3835bb82c`, verified against the parent gitlink.
The runner archives that revision into independent artifact copies, expands
`TESTS` and `TESTS_DIFF` with make, runs both interpreters with upstream flags,
and replays captured results through upstream `Runtest` with `INTERP=1`.
Missing fixtures/sources, missing/empty groups, skips, signals, timeouts,
wrong exit codes, differing stdout, and unstable inputs fail closed. It
preserves per-case status, stdout/stderr, commands, diffs and SHA-256 receipts.
LCC has explicit positive fuel and string limits (defaults 10000000/1048576).

## Baseline checkpoint

Commands:

- `flock /tmp/lcc-wave134-build.lock lake build lcc`: PASS (660 jobs, replayed
  existing warnings; no parser recompilation).
- `bash -n tests/interpreter-regression.sh`: PASS.
- Copied the built executable to the read-only snapshot
  `/tmp/lcc-interpreter-1205.I6Amky/lcc-baseline`.
- `LCC=/tmp/lcc-interpreter-1205.I6Amky/lcc-baseline INTERPRETER_REGRESSION_WORK=/tmp/lcc-interpreter-1205.I6Amky/baseline bash tests/interpreter-regression.sh`:
  **exit 1; 44 passed, 1 failed, 45 selected; stability=PASS**.

| Group | Pass | Fail |
| --- | ---: | ---: |
| TESTS | 43 | 1 |
| TESTS_DIFF | 1 | 0 |

All exit statuses match, including `funptr2` (126). The only stdout mismatch
is `funptr2`: LCC emits the first two printf lines but suppresses the fatal
stuck-state/subexpression/undefined-behavior diagnostics. OCaml `do_step`
prints these regardless of `trace`; Lean's pure presentation renderer already
supports them at trace 0, but `InterpRuntime.finishSingle`/`finishAll` bypass
presentation entirely in quiet mode. Upstream's diagnostic line wrapping also
accounts for the formatter column advanced by preceding callback bytes.

Next: fix the owned runtime/presentation boundary, rerun this full manifest,
run the existing CLI tests without weakening them, and complete the required
locked executable build plus 84-case compiled differential suite. The existing
`tests/interpreter-cli.sh` expects quiet undefined behavior to have empty
stdout; that assertion conflicts with upstream. It is outside this task's
ownership, so any required correction will be reported rather than edited.
No proof statements were changed; no new theorems or omitted proofs.

## Diagnostic fix and final verification

`InterpRuntime.lean` now routes quiet execution through the existing ordered
presentation, for both single-path and all-path modes. Fatal semantic
undefined-behavior diagnostics remain visible; configured string-limit errors
still suppress the misleading stuck diagnostic. Empty presentation items do
not perform stdout IO.

`Interp.lean` tracks the OCaml formatter column across callback output and
flushes. Literal newlines passed to `Format.print_string` advance its logical
column by their byte count; they are not layout commands. The outer diagnostic
break now uses the 78-column margin and 68-column indentation cap. In
`funptr2`, the preceding 24 callback bytes therefore give a 26-space indent.
The comparison remains byte-for-byte, with no output normalization. Guards
cover margin boundaries, callback newline accounting, and suppressed/visible
presentation events. No theorem statement was changed or proof omitted.

Focused build after the final source edits:

```sh
flock /tmp/lcc-wave134-build.lock lake build LCC.Driver.Interp LCC.Driver.InterpRuntime lcc
```

PASS, 662 jobs. Log: `interpreter-build-final.log` under the receipt root
`/tmp/lcc-interpreter-1205.I6Amky`. The intermediate diagnostic build and
regression are retained too (`interpreter-build.log`, `diagnostics/`).

Final commands and results:

```sh
flock /tmp/lcc-wave134-build.lock lake build lcc clightgen
bash tests/run.sh
LCC=/tmp/lcc-interpreter-1205.I6Amky/lcc-final \
  INTERPRETER_REGRESSION_WORK=/tmp/lcc-interpreter-1205.I6Amky/final \
  bash tests/interpreter-regression.sh
bash tools/check-proof-boundary.sh --scan-only
flock /tmp/lcc-wave134-build.lock lake build LCC.Driver.Compiler LCC.Driver.Complements LCC.Driver.CompilerTrace
flock /tmp/lcc-wave134-build.lock lake env lean -DwarningAsError=true tests/ProofBoundary.lean
bash -n tests/interpreter-regression.sh
git diff --check -- LCC/Driver/Interp.lean LCC/Driver/InterpRuntime.lean tests/interpreter-regression.sh docs/progress/Wave1205-Interpreter.md
```

| Check | Result |
| --- | --- |
| Explicit Interp / InterpRuntime / lcc build | PASS, 662 jobs |
| Required lcc / clightgen build | PASS, 685 jobs |
| Upstream TESTS (including expected-UB funptr2) | **44/44 PASS** |
| Upstream TESTS_DIFF (NaNs) | **1/1 PASS** |
| Interpreter input stability and artifact hashes | PASS |
| Compiled corpus stdout + status | **84/84 PASS**, no new DIFF |
| Compiled corpus assembly | 84 byte-identical, 0 differing |
| Proof source scan | PASS, 157 modules |
| Principal theorem build | PASS, 158 jobs |
| Five principal theorem axiom queries | Each exactly `[propext, Classical.choice, Quot.sound]` |
| Shell syntax / owned diff whitespace | PASS |
| Existing interpreter CLI suite | **FAIL**, stale quiet-stuck stdout expectation below |

The compiled corpus reflects the shared tree, including the other owner's
string-order work (`451dcb6`), not an interpreter-only assembly improvement.
The final executable was copied after the required executable build to the
read-only `lcc-final` snapshot. Its SHA-256 is
`891c95fc4011e200ff795d94698ed0fd892a59f86a4eeb8123389199084a09d1`.
The original snapshot is
`442a4a4d7d84faa4cff50503eccc5d7aed00b361a0af70e3b0a4e3294110fb93`.

All 45 final per-case outcomes are in `final/summary.tsv`; `final/failures.tsv`
is header-only. `final/artifacts.sha256` was generated and strictly verified
by the runner. The exact run logs are `final.log`, `compiled-corpus.log`,
`executables-build.log`, `proof-scan.log`, `proof-build.log`, and
`proof-axioms.log`. Two extra `printf("before\\n"); return 1 / 0;` probes
matched ccomp stdout and status 126 in both default and `-all` quiet modes
(`quiet-probes/`), with LCC fuel 10000 and string limit 256.

## Fail-closed controls

Temporary controls are under the same receipt root's `negative-controls/`.
They use copies of captured upstream stdout/status as fake compiler responses;
these are harness controls, not additional interpreter correctness results.
The no-fault replay passes all 45 cases, establishing that the controls can
reach a green run. Each fault then fails the runner:

| Fault | Runner status / observation |
| --- | --- |
| Missing suite or LCC | 1, preflight rejection |
| INTERP_FUEL=0 or INTERP_STRING_LIMIT=0 | 1, positive-integer rejection |
| INTERP_TIMEOUT=0 | 1, positive-timeout rejection |
| `int32` positional case filter | 1, filters unsupported |
| `make` shim emits empty TESTS | 1, `zero cases in TESTS` |
| `sh` shim makes funptr2.cond return SKIP | 1, 44 pass / 1 fail; skipped Runtest rejected |
| Both fake compilers receive SIGTERM on int32 | 1, 44 pass / 1 fail; `signal:15` recorded |
| Both fake compilers time out on int32 | 1, 44 pass / 1 fail; `timeout` recorded |
| Both fake compilers exit normally with 124 | 1, 44 pass / 1 fail; `124`, not timeout, recorded |
| LCC adds bytes to NaNs stdout | 1, 44 pass / 1 fail; exact differential rejects it |

Invocation for the replay/fault controls (MODE = positive-replay, signal,
timeout, status124, stdout; timeout additionally sets INTERP_TIMEOUT=1):

```sh
w=/tmp/lcc-interpreter-1205.I6Amky
CONTROL_BASELINE="$w/baseline" CONTROL_MODE="$MODE" \
  CCOMP="$w/negative-controls/fake-ccomp" LCC="$w/negative-controls/fake-lcc" \
  INTERPRETER_REGRESSION_WORK="$w/negative-controls/$MODE" \
  bash tests/interpreter-regression.sh
```

The skip variant uses MODE=skip and prepends
`$w/negative-controls/skip-bin` to PATH. Direct preflight controls set the
respective variables or argument above; the zero-manifest variant prepends
`$w/negative-controls/bin` to PATH. Logs and complete retained per-case
receipts identify each failure. Existing artifact directories must not be
reused for a rerun: choose fresh destinations, as the runner requires.

## Outstanding failure, limits, and exact handoff

`bash tests/interpreter-cli.sh` exits **1** at the existing `run_lcc stuck`
case. Its expected stdout is empty, whereas both the corrected LCC and
upstream emit:

```text
Stuck state: in function main, expression 1 / 0
Stuck subexpression: 1 / 0
ERROR: Undefined behavior
```

The status remains 126. The complete failure diff is in
`interpreter-cli.log`. The CLI assertions before that case passed; assertions
after it were not reached by that script. It was not edited or weakened.
The orchestrator/test owner must replace that empty stdout expectation with
these exact three lines (retaining status 126), then rerun the full CLI suite.
That is the next required integration action; the global regression gates
must not be called green while this conflict remains.

The upstream manifest exercises default single-path interpretation, not a
complete `-random`/`-all` campaign. The outer diagnostic layout is fixed for
these tested cases; `PrintCsyntax` still renders nested expressions/statements
compactly, so full arbitrary OCaml pretty-printer parity is not claimed.
No full root build, parser axiom rerun, or release validator was run for this
task; no parser module was regenerated or rebuilt. The scope remains the
pinned x86-64 upstream interpreter manifest with the recorded limits.
