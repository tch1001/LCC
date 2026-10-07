# Wave 134 — differential harness

Date: 2026-10-08 (Asia/Singapore)

## Scope

This worker changed only the assigned harness files and this receipt:

- `tests/run.sh`
- `tests/harness-selftest.sh`
- `docs/progress/Wave134-Harness.md`

No Lean module, corpus source, root import, build file, shared progress file, or
timeout value changed.

## Changes

Positional test selectors now match an exact source basename or stem.  For
example, both `01_return42` and `01_return42.c` select only that source; a
short substring no longer silently expands to multiple cases.  Intentional
patterns remain available through the documented `--glob PATTERN` option,
which matches basenames or stems.  Exact, repeated, and overlapping pattern
selections are deduplicated, while every unmatched selector is an error.

Timed commands now run through one Python subprocess wrapper that writes an
atomic, typed completion record outside the compiler working directory.  The
harness validates the record against the timeout wrapper's status and keeps
ordinary exits (including 124), child signals, real timeout termination, and
harness-launch failures distinct.  Compiler signals receive explicit
`CCOMP-SIGNAL` or `LCC-SIGNAL` classifications.  Runtime comparison retains
the signal kind as well as the signal number, so a signal is not accepted as
equal to an ordinary `128 + signal` exit status.

A follow-up shell-edge review removed a boundary ambiguity from the first
typed-wrapper version.  A completed Python wrapper now always exits zero;
the child status exists only in the validated typed record.  Consequently GNU
`timeout` has exclusive ownership of outer statuses 124 and 137.  This also
handles the narrow case where the child publishes its status at the deadline:
if the outer wrapper times out before returning, the invocation remains a
timeout rather than being accepted because the child happened to exit 124.

Each result row is checked for a duplicate source or stem before it is
printed.  Before emitting the summary, the harness verifies that row count,
loop count, all three result-counter partitions, and selected-source coverage
agree.  The summary includes an explicit `receipt rows: N complete and
unique` line; a write failure cannot produce a successful completeness claim.

The fake-compiler selftest now covers exact selection in the presence of a
substring-colliding name, exact basename selection, explicit glob selection,
overlapping-selector deduplication, unmatched exact and glob selectors,
compiler assembly/link signals, compiler exit status 124, a true compiler
timeout, equal runtime exit 124, equal runtime signals, and a runtime signal
versus ordinary exit 143.  The follow-up adds a compiler ordinary-exit-143
case and negative assertions proving that timeout, signal, and ordinary-status
labels do not overlap.

## Validation

- `bash -n tests/run.sh tests/harness-selftest.sh` — passed.
- `bash tests/harness-selftest.sh` — passed with `harness selftest: ok`.
- Five consecutive complete `bash tests/harness-selftest.sh` runs passed after
  the shell-edge review, including exit 124 versus timeout 124 and SIGTERM
  versus ordinary exit 143.
- `tests/run.sh 01_return42.c` — passed: assembly byte-identical, runtime
  `ok exit=42`, one selected test, and one complete unique receipt row.
- `git diff --check -- tests/run.sh tests/harness-selftest.sh
  docs/progress/Wave134-Harness.md` — passed.

No Lake build applies to these shell-only changes.  The full corpus was not
rerun: this worker did not alter compiler code, and the known `48_vm` compiler
timeout remains outside this harness-hardening scope.  The focused checks do
not establish whole-compiler production readiness.

A differential performance-receipt mode was considered but not added.  Before
the parent freezes the binary, such timings would not provide a stable receipt
and would add output and timing surface unrelated to status correctness.
