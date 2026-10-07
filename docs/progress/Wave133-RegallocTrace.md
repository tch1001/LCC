# Wave 133 — RegallocTrace

Assigned scope: `LCC/Backend/Regalloc.lean`.

## Change

- Added `AllocationTraceResult` and `regalloc_with_trace`, an explicit opt-in
  pure API for the source `-dalloctrace` output and `IRC.Config` reserved-register
  input.
- Added `find_coloring_with_config` and `regalloc_with_config`; nondefault
  reserved-register lists flow into `IRC.initWithConfig` on every allocation
  round.
- Preserved `regalloc` and the `Allocation.RegallocOracle` instance unchanged.
  `regalloc_with_trace_result` proves that the new API's result field is exactly
  the legacy allocator result.
- Replayed the source trace boundaries for initial XTL, unspillable variables,
  initial and subsequent allocation rounds with allocation/liveness annotations,
  remaining spill sets, and the candidate LTL function.
- Reused `PrintXTL`, `PrintLTL`, and `PrintXTL.var` formatting rather than adding
  a second IR printer.
- Kept tracing state outside the allocator result path.  Diagnostic replay only
  runs when explicitly requested.
- Added a configured allocation guard: reserving the incoming argument register
  `DI` moves pseudoregisters to `AX`, and the resulting LTL still passes
  `Allocation.check_function`.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true
  LCC/Backend/Regalloc.lean` passed.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build
  LCC.Backend.Regalloc` passed all 66 jobs.
- `git diff --check` passed for both assigned paths.
- A focused scan found no `sorry`, custom axiom, `native_decide`, `bv_decide`,
  `unsafe`, or new partial definition in `Regalloc.lean`.
- Guards cover disabled tracing, the complete no-spill trace section sequence,
  configured register exclusion, and verified-checker acceptance.

## Integration

- The driver still needs to opt into `regalloc_with_trace` for `-dalloctrace`,
  write the returned string to its configured destination, and populate
  `IRC.Config.reserved_registers` from parser pragmas.
- Parser-pragma extraction is intentionally not implemented in this scope; the
  configuration parameter is the explicit unconnected boundary.
- No validator, oracle, pipeline, or IRC file was changed here.  Integration
  must continue to submit the configured raw allocation to the existing
  verified `Allocation.check_function` boundary.
