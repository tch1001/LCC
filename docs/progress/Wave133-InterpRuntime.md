# Wave 133 — InterpRuntime

Final parent integration: Pipeline is connected. First/Random termination ends the plan; successful All exploration continues to subsequent sources, matching Interp.ml. New multi-input tests pass. Parent added pure builtin-expression callback capture because C2C lowers interpreted printf to Ebuiltin, not only external Callstate.

Label: `InterpRuntime`

## Scope

Owns the new `LCC/Driver/InterpRuntime.lean` executable boundary.  It imports
the existing interpreter and frontend atom table directly and deliberately has
no dependency on `Pipeline`.

## Public interface

- `InterpRuntime.Config` explicitly carries `executionFuel`,
  `maxStringBytes`, `mode`, and `trace`.
- `InterpRuntime.runDetailed : Config → Csyntax.program → Atoms.Table → IO Result`
  returns the typed `Completion` and the atom table extended with `%main%`.
- `InterpRuntime.run : Config → Csyntax.program → Atoms.Table → IO UInt32`
  is the narrow process-status adapter requested by Pipeline integration.

Expected preparation failures, undefined behavior, fuel exhaustion, unsupported
trace requests, and impossible mode/selection statuses are values rather than
generic IO exceptions.  Program exit codes are reduced to their platform-visible
low eight bits; preparation failure and undefined behavior return 126; driver
limit/configuration failures return 1; completed All exploration returns 0.

## Presentation behavior

- Trace 0 emits captured program stdout exactly once.
- Trace 1 emits callback output in source order, observable events, and
  termination or undefined-behavior diagnostics.
- Trace levels above 1 are explicitly rejected before execution.  They are not
  silently treated as quiet or normal mode because full state rendering is not
  yet available.
- All mode uses the interpreter's ordered early-stop API, so the first
  source-order stuck state prevents later callbacks and states from being
  computed or presented.
- Random mode obtains one monotonic-clock seed per interpreted source and passes
  a deterministic pure `time → successorCount → index` callback into `Interp`.

## Integration

The parent can map driver state directly into `InterpRuntime.Config`, call
`InterpRuntime.run` after the frontend returns `csyntax` and `c2cState.atoms`,
and return its `UInt32` through the early-stop Pipeline plan API.  The adapter
interns `%main%` itself and does not need the declaration-atom table.

## Validation

The shared `Interp` ordered/early-stop API landed while this adapter was in
progress, so the runtime was switched to consume it directly.  Both required
checks pass:

```text
~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/InterpRuntime.lean
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Driver.InterpRuntime
```

The focused Lake build completed 60 jobs, rebuilding `LCC.Driver.Interp` and
`LCC.Driver.InterpRuntime`.  `git diff --check` and the owned Lean source scan for
`sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`, and partial
definitions are clean.

## Remaining limits

- Trace 2 remains unsupported until an exact fixed-up-program/state renderer is
  available.
- Trace 1 intentionally omits full state and transition rendering; those are
  trace-2 features and require the fixed-up-program state renderer.
