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
