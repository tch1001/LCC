# Wave 133 — Driver and pipeline regressions

Label: `DriverRegression`

## Scope

Only the assigned black-box regression scripts were changed:

- `tests/driver-cli.sh`
- `tests/pipeline-smoke.sh`

No Lean source, root import, build configuration, shared progress file, or
interpreter test was changed.

## Added coverage

`tests/driver-cli.sh` now checks GNU response-file quoting with source and
output paths containing spaces, internal propagation of `-fno-common` and
`-falign-functions`, and existing validation errors for no input, ambiguous
multi-source `-o`, and headers outside preprocessing mode.

A temporary configured toolchain records every preprocessor, assembler, and
linker argument while still using GCC for the first two phases.  The test
proves that `-std`, `-D`, and `-I` reach both source compilations as
appropriate; that `-Wa` and `-Xassembler` reach both assembler invocations;
and that two generated objects, an explicit object, `-Wl` option, and library
argument reach the linker in exact command-line order.  It also checks that
the two generated object temporaries are distinct and removed after success.

`tests/pipeline-smoke.sh` now gives dump-write failure its own `TMPDIR` and
checks that cleanup removes the preprocessed temporary while retaining the
successfully written Clight dump and removing the failed assembly output.
It also uses a configured assembler that writes its output and then exits 37.
That later-stage failure must retain the Clight and Cminor dumps, remove the
partial object and temporary assembly input, report the assembler status, and
leave the isolated temporary directory empty.

## Validation

- `bash -n tests/driver-cli.sh tests/pipeline-smoke.sh` — pass.
- `git diff --check -- tests/driver-cli.sh tests/pipeline-smoke.sh
  docs/progress/Wave133-DriverRegression.md` — pass.
- `bash tests/driver-cli.sh` — `driver CLI checks passed`.
- `bash tests/pipeline-smoke.sh` — `pipeline smoke checks passed`.

No Lake build applies to these shell-only changes.  The suites exercised the
current `.lake/build/bin/lcc`; a future pipeline implementation change should
rerun both scripts after rebuilding `lcc` under the wave build lock.

## Remaining limits

The regressions intentionally do not cover `-interp`, which is separately
owned.  They do not attempt to force a verified-pass compiler failure; the
existing typed dump-write failure and the new post-compilation assembler
failure cover the observable retained-dump and cleanup contracts without
adding production-only failure hooks.
