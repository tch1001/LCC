# Wave 134 — AllocationTrace

Assigned source: `LCC/Backend/Regalloc.lean`.

## Changes

- Replaced allocation-trace replay with one traced allocator run.  The
  colouring shown in each XTL dump is now the colouring used to decide spills
  and produce the returned LTL candidate.
- Added `spill_cost_table` and `find_coloring_with_costs`.  A traced round
  computes spill costs once, renders its unspillable-variable section from that
  table, and passes the same table into IRC.
- Added `AllocationTraceStage` and a `stage` field on
  `AllocationTraceResult`.  Early RTL-typing and liveness errors, spill-round
  liveness errors, timeout, LTL translation errors, disabled tracing, and
  successful completion are distinguishable even when the textual trace is
  empty.
- The internal traced completion record retains partial output on errors;
  `StateT _ Res` would otherwise discard it.
- Preserved the existing allocator stage interfaces (`success`, `more_rounds`,
  `first_round`, `regalloc_aux`, and configured variants).  Disabled tracing
  continues through `regalloc_with_config` and has the definitional theorem
  `regalloc_with_trace_disabled_result`.
- Added guards for disabled/completed stages, exact source-shaped section
  order, default and reserved-register traced candidates passing
  `Allocation.check_function`, concrete candidate/error agreement with the
  established configured path, and an ill-typed RTL error returning stage
  `rtlTyping` with an empty partial trace.

## Driver API

`regalloc_with_trace function true config` returns:

- `result`: the candidate produced by that same traced run;
- `trace`: `some text`, including partial text on a later failure;
- `stage`: the exact completion or failure boundary.

The candidate remains untrusted and must be submitted to
`Allocation.check_function`.  With tracing disabled, `trace = none`,
`stage = disabled`, and `result = regalloc_with_config config function` by
`regalloc_with_trace_disabled_result`.

## Validation

- Live focused elaboration of `LCC/Backend/Regalloc.lean` passed after the
  single-run implementation and all enabled-trace guards were added.
- The first serialized module build command was
  `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build
  LCC.Backend.Regalloc`.  It did not reach Regalloc: concurrent foundational
  work in `LCC/Lib/Heaps.lean` failed with unsolved `partition`/`bst` goals.
- A subsequent strict focused command could not start because that failed Lake
  build had removed `LCC.Lib.Heaps.olean`.  Per coordination, no further broad
  or baseline-artifact build was attempted.
- The final post-pass source-only changes remove two unreachable stage
  constructors and add the `rfl` disabled-result theorem; aggregate validation
  remains with the parent once live `Heaps.lean` is green.

## Remaining gap

A universal theorem equating enabled traced results with
`regalloc_with_config` was attempted but removed because the recursive
`StateT` proof blocked the shared build.  Concrete no-spill, configured, and
early-error agreement guards remain, and both enabled success guards require
the verified allocation checker to accept the returned candidate.  This is not
a substitute for the checker or for parent aggregate validation.
