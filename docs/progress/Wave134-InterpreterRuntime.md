# Wave 134 — InterpreterRuntime

Date: 2026-10-08

## Scope

Owned `LCC/Driver/InterpRuntime.lean` and `tests/interpreter-cli.sh`.  Improved
the bounded interpreter's process-level resource classification and connected
the Wave 134 pure trace renderer supplied by the `InterpreterTrace` worker.

## Runtime changes

- Added the typed `Completion.stringLimitExceeded` outcome.  It maps to process
  status 1, distinct from execution-fuel exhaustion and from semantic undefined
  behavior (status 126).
- Added a bounded C-string classifier at the IO boundary.  A `printf` format
  callback that consumes the complete configured prefix without finding NUL is
  classified as byte-limit exhaustion; an unreadable byte or invalid value
  remains an ordinary stuck callback.  Classification structurally inspects the
  already-recorded stopping state, expression values, and memory.  It neither
  reruns a semantic transition nor invokes a callback, and it does not extend
  the configured byte bound.
- Deliberately does not classify `%s` argument exhaustion as a process-level
  failure.  Upstream `driver/Interp.ml` maps any failed `%s` extraction to the
  literal `<bad string>` and continues the `printf` callback; the bounded Lean
  path preserves that behavior.  Only exhaustion of the callback's format
  pointer prevents callback semantics and receives `stringLimitExceeded`.
- Suppressed the misleading stuck/undefined-behavior presentation only for a
  positively identified string-limit stop.  Genuine stuck executions retain
  their existing diagnostics and status.
- Connected `Interp.RenderContext` and `Interp.render_presentation_event` to the
  fixed-up program and semantic global environment returned by preparation.
  Trace 2 now emits state headers and selected/All reduction arrows; trace 1
  retains callbacks, observable events, termination, and fatal diagnostics;
  trace 0 remains quiet apart from captured program stdout and explicit driver
  resource errors.
- Trace levels 0, 1, and 2 are accepted.  Higher programmatic requests retain a
  typed rejection instead of silently changing presentation behavior.

## CLI coverage

`tests/interpreter-cli.sh` now checks:

- exact quiet `printf` output and return status;
- trace-1 callback, observable event, and termination output;
- trace-2 state, reduction-arrow, observable-event, and termination output;
- explicit status-1 string-limit diagnostics in First and All modes, with no
  undefined-behavior text;
- zero-byte string limits are rejected by the driver as non-positive, while a
  bounded `%s` argument emits `<bad string>` and completes normally;
- genuine division-by-zero stuck behavior remains status 126 and is not
  mislabeled as a string limit;
- First, Random, and All mode statuses, execution-fuel errors, alternate main,
  and multi-input stopping/continuation behavior remain covered by the existing
  cases; an All-mode string-limit failure also proves that a later input is not
  interpreted.

## Validation

Completed:

```text
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/InterpRuntime.lean
bash -n tests/interpreter-cli.sh
git diff --check -- LCC/Driver/InterpRuntime.lean tests/interpreter-cli.sh
```

After `FSetAVLplus` became green, the strict runtime command passed again with
the trace renderer and the final structural, no-rerun string-limit classifier.
The earlier focused Lake failure was caused by in-progress proof work in
`LCC/Lib/FSetAVLplus.lean`; that file is outside this worker's ownership and was
not edited.

Earlier parent aggregate builds in `profile-build5.log` and
`profile-build6.log` failed in parent-owned profiling modules.  The subsequent
candidate1 native build is green and was copied immutably to
`/tmp/lcc-wave134/candidate1/lcc`, SHA-256
`c3e7a0d6b80ba954ba6ef0180fdfdfc2dfeaa7b672c99f6e4e69fbe70433e7f9`.
The owned suite passes against that exact binary:

```text
LCC=/tmp/lcc-wave134/candidate1/lcc bash tests/interpreter-cli.sh
interpreter CLI checks passed
```

Final owned-file checks after the trace and test edits pass:

```text
bash -n tests/interpreter-cli.sh
git diff --check -- LCC/Driver/InterpRuntime.lean tests/interpreter-cli.sh docs/progress/Wave134-InterpreterRuntime.md
```

No production-readiness claim is made from these focused checks.
