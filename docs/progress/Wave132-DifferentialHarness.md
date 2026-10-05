# Wave 132 — Differential harness hardening

Label: `DifferentialHarness`

## Scope

Only the differential runner and its fake-compiler selftest were changed:

- `tests/run.sh`
- `tests/harness-selftest.sh`

No Lean module, corpus C program, root import, build file, or shared progress
file was changed.

## Changes

`tests/run.sh` now fails the suite for reference or LCC assembly failures,
compile/link failures, missing requested artifacts, runtime launch failures,
signals, and compiler or runtime timeouts.  Timed commands write a completion
marker, so an executable that normally returns status 124 is not confused
with GNU `timeout`'s own status 124.  Runtime execution uses Python's
`subprocess` wait result to distinguish a signal from an ordinary high exit
status; corpus programs returning values such as 168, 208, or 248 therefore
remain valid.

Each selected source gets fresh reference and LCC directories, preventing a
compiler that exits successfully without output from reusing a previous
test's assembly or executable.  `// FLAGS:` tokens are kept in a Bash array
and passed to both assembly and full compile/link invocations.  Repeated
filters are deduplicated, every unmatched filter is an error, and an empty
corpus is an error.  `TEST_DIR` provides an isolated corpus override for the
selftest while preserving `tests/c` as the default.

`tests/harness-selftest.sh` creates temporary fake compilers and ten tiny
temporary inputs.  It checks successful differential execution, flag
forwarding on all four compiler calls, duplicate-filter deduplication,
no-match failure, reference assembly failure, reference and LCC compile/link
failure, missing assembly/executable detection, compiler timeout, equal
runtime timeouts, equal signal termination, and a legitimate equal exit 124.
It has no dependency on the Lean compiler, parser, Lexer, runtime library, or
the real C corpus.

## Validation

- `bash -n tests/run.sh tests/harness-selftest.sh` — pass.
- `git diff --check -- tests/run.sh tests/harness-selftest.sh
  docs/progress/Wave132-DifferentialHarness.md` — pass.
- `bash tests/harness-selftest.sh` — `harness selftest: ok`.
- `tests/run.sh 01_return42 21_compound_literal` — 2 selected, both assembly
  and behavior checks pass; this includes `-fstruct-passing` forwarding.
- `tests/run.sh 42_nsieve` — behavior passes with ordinary exit status 168,
  confirming that high non-signal statuses are accepted.

No Lake build applies to this shell-only change.  A 65-file run against the
stale native executable was intentionally stopped after the parent requested
that the authoritative run use the rebuilt executable and the newly added
`tests/c/66_layout_bounds.c`.  The parent/orchestrator should run the complete
66-file corpus after that executable build.
