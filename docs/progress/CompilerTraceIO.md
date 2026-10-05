# Compiler trace IO adapter

Status: implemented and verified as a disjoint module. It is intentionally not
imported by `LCC.lean` and is not wired into the dirty
`LCC/Driver/Pipeline.lean`.

## Scope

`LCC/Driver/CompilerTraceIO.lean` is the explicit filesystem boundary for the
pure typed artifacts produced by `LCC/Driver/CompilerTrace.lean`. It does not
rerun compiler passes and does not use mutable destination globals.

The primary entry point is:

```lean
CompilerTraceIO.writeRun :
  CompilerTrace.RenderConfig →
  CompilerTrace.Run A →
  IO (CompilerTraceIO.RunResult A)
```

`writeRun` renders `run.events` through `CompilerTrace.Run.artifacts` and
writes those artifacts without branching on `run.outcome`. Consequently, all
hooks reached before a later compiler `Res.error` are still written. The
returned `RunResult` keeps the two observations independent:

```lean
structure RunResult (A) where
  dumps : WriteResult
  compiler : Res A
```

A dump failure therefore does not hide the compiler result, and a compiler
failure does not discard the dump receipt.

## IO and ordering contract

The adapter performs a pure preflight before touching the filesystem:

- an empty filename is rejected;
- two artifacts with the same textual filename are rejected, preventing a
  later stage from silently overwriting an earlier stage;
- successful validation preserves the original typed-event order.

Writes then run sequentially in that order. They stop at the first filesystem
failure, matching an ordinary printer-hook failure boundary. No later write is
started. Expected `IO` exceptions are caught and returned as `Error.io`; the
public write functions do not use exceptions for reported filesystem errors.

`WriteResult` is an explicit `Except`. On success it contains the destinations
in write order. Its `Failure` contains:

- `written`: the completed prefix in original order;
- `error`: the validation or filesystem error, including the typed stage and
  destination where applicable;
- `unwritten`: the failed destination followed by the unattempted suffix, or
  the complete request for a preflight failure.

`writeArtifactsWith` and `writeRunWith` accept an explicit `WriteFile`
function. This provides a deterministic test/embedding seam without process
globals. `writeArtifacts` and `writeRun` select `IO.FS.writeFile` directly.
No directory creation, stdout interpretation, cleanup, or global destination
mutation is hidden in the adapter.

## Pure checks

Focused `#guard`s cover:

- acceptance of a unique, ordered artifact plan;
- rejection of an empty destination;
- rejection of a duplicate destination with both typed RTL stages retained;
- preservation of destination order during receipt projection.

The implementation uses no proof or execution escape hatches.

## Verification

Run from the repository root:

```text
lake env lean -DwarningAsError=true LCC/Driver/CompilerTraceIO.lean
lake build LCC.Driver.CompilerTraceIO
```

Both commands pass. The first command can print inherited shell-function
import diagnostics in this environment before Lean starts; those diagnostics
are unrelated to the module, and the command exits successfully.

## Integration handoff

Executable wiring remains deliberately out of scope. A later isolated change
to `Pipeline.lean` can construct `CompilerTrace.RenderConfig` from the existing
per-unit atom and declaration tables, run `CompilerTrace.transf_c_program`,
and call `CompilerTraceIO.writeRun`. That caller must choose how a dump failure
and compiler failure map to driver diagnostics and exit status. No change to
`LCC.lean` or `lakefile.toml` is needed to build this module directly.
