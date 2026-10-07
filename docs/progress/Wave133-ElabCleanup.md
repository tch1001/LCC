# Wave 133 — Elab Cleanup handoff

## Scope

Owned implementation file: `LCC/Cparser/Elab.lean`.

This slice carries Cleanup's real ordered debug-removal stream through the
existing `StateT` result without changing `elab_file`'s legacy program result.

## API

- `ElabState.cleanupRemovalEvents : List Cleanup.RemovalEvent := []` retains
  the events returned by the Cleanup invocation that produced the elaborated
  program.
- `elaborated_program` now calls `Cleanup.programWithEvents` once, returns its
  `cleanedProgram`, stores its `removalEvents` verbatim, and clears the buffered
  declarations as before.
- `reset` clears `cleanupRemovalEvents`, preventing state reused for a later
  translation unit from leaking stale removals.

The event list is in Cleanup traversal/callback order.  Because CompCert Elab
buffers global declarations in reverse, consumers must not reorder the list or
attempt to infer it from the final cleaned program.

## Frontend handoff

The Frontend agent was notified directly of the exact field name and contract.
The intended integration is a single replay:

```lean
let debugState := Cleanup.replayRemovalEvents
  elabState.cleanupRemovalEvents elabState.debugState
```

Use that state to seed the next debug-aware frontend phase.  Do not rerun
Cleanup over the already-cleaned AST and do not reconstruct removals by
comparing declaration tables.

## Guards

- A mixed static/global declaration buffer checks that the returned program is
  still exactly `Cleanup.program`'s result, stale events are replaced, global
  and function removals retain Cleanup order, and `top_declarations` clears.
- A reset guard checks that prior cleanup events cannot survive into a new
  file.

## Validation

- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.Elab`
  passed all 33 jobs.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake env lean
  -DwarningAsError=true LCC/Cparser/Elab.lean` passed with no output.

## Remaining integration limit

This owned slice only exposes the authoritative event stream.  Replaying it
before downstream C2C/debug initialization belongs to `FrontendHook` and is
intentionally left to its assigned agent.
