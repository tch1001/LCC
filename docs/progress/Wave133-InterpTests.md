# Wave 133 — Interpreter CLI regression suite

Final parent integration: the fresh executable passes this suite, including parent-added First/All multi-input cases. The printf output loss found by this suite was fixed at expression callback capture; limits and trace-2 rejection remain explicit.

Label: `InterpTests`

## Scope

Owns the new executable regression suite `tests/interpreter-cli.sh`.  No Lean
module, executable root, build configuration, shared progress file, or existing
test was edited.

## Coverage

- Requires the explicit `-interp-fuel N` and `-interp-string-limit N` options;
  neither missing limit is silently defaulted.
- Runs `First`, `Random`, and `All` on every invocation of the suite.  Random
  uses a deterministic program so entropy cannot make the regression flaky;
  All must complete with exploration status 0 rather than one terminal state's
  return value.
- Checks platform-observable exit propagation with `return 298` (shell status
  42), plus `-main alternate` selecting a status-73 entry point.
- Checks captured `printf` output exactly once and verifies that `printf`'s byte
  count becomes the interpreted process status.
- Establishes the C-string bound at the terminating NUL: six bytes admit
  `"1234\n"`, while five produce quiet undefined-behavior status 126 and no
  program stdout.
- Checks a volatile division-by-zero stuck execution in quiet and normal trace
  modes.  Quiet is status-only; normal mode must report undefined behavior or a
  stuck state.
- Checks fuel exhaustion in both the single-path and All engines.  Exhaustion
  must be a diagnosed nonzero driver failure and must not be either success or
  undefined-behavior status 126.
- Every compiler invocation has a 30-second default wall-clock guard, adjustable
  with `INTERP_TIMEOUT`.  No mode or failed case is conditionally skipped.

## Runtime coordination

The suite uses the exact driver option names agreed with the runtime and option
work: `-interp-fuel` and `-interp-string-limit`.  Its expectations match the
typed `UInt32` completion boundary in `LCC/Driver/InterpRuntime.lean`: program
status is reduced to the low byte, completed All exploration is 0, stuck and
preparation failures are 126, and execution-limit failures are 1.

## Validation

The script is mode 755.  These static checks pass:

```text
bash -n tests/interpreter-cli.sh
git diff --check -- tests/interpreter-cli.sh docs/progress/Wave133-InterpTests.md
```

Behavioral execution remains pending until the parent rebuilds
`.lake/build/bin/lcc`.  The currently installed binary has mtime
`2026-10-06 02:34:07 +0800`, predates the Wave133 driver/runtime wiring, and
does not recognize the new options.  After the rebuild, run:

```text
tests/interpreter-cli.sh
```
