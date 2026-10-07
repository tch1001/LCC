# Wave 133 — compiler profiling

Final parent integration: -timings uses process CPU clocks and prints accumulated backend times. LCC_PROFILE_PASSES=1 emits flushed boundaries. Allocation is subdivided into typing/oracle/validation without rerunning any stage. The VM stalls in the oracle for main ($71), before its validator. Timing smoke compares generated assembly with the ordinary pipeline and passes.

Label: `CompilerProfiling`

## Scope

Owned implementation: `LCC/Driver/CompilerProfile.lean`.

No root import, pipeline, executable entry point, build configuration, or
existing compiler/trace module was changed.

## Implemented

`CompilerProfile.transf_c_program` is an IO profiler for one execution of the
verified C-to-Asm compiler sequence.  It accepts the same compiler option and
oracle instances as `Compiler.transf_c_program` and
`CompilerTrace.transf_c_program`, and returns
`IO (CompilerTrace.Run Asm.program)` so Pipeline can preserve typed dump events
and the exact `Res` success or error while enabling profiling.

Every pass is surrounded by a monotonic wall-clock measurement.  The profiler
forces the outer `Res` constructor and, on success, the returned `Program`
constructor before taking the stop timestamp.  Optional passes retain the
source `total_if` / `partial_if` behavior and produce callbacks only when
enabled.  Trace events occur at the same Clight, Cminor, RTL 0–8, LTL, and Mach
boundaries as `CompilerTrace`; a failed pass retains the reached event prefix.

`CompilerProfile.Config` supplies one callback over `PassEvent.started` and
`PassEvent.finished`; finished events carry elapsed milliseconds for the
driver's existing timing state. `Config.clockMs` defaults to `IO.monoMsNow`,
but Pipeline can supply its process user-plus-system CPU clock for
source-compatible `-timings`. The provided `Config.stderr` prints start/end
lines to standard error and flushes after every line, so an external timeout
identifies the pass still running. `Config.silent` is quiet for normal timing
and remains available for callers that need timing boundaries without
diagnostics.

## Integration interface

```lean
CompilerProfile.transf_c_program CompilerProfile.Config.stderr program
  : IO (CompilerTrace.Run Asm.program)
```

The parent owns the `option_timings` selection in Pipeline.  Profiling already
returns the trace run consumed by `CompilerTraceIO.writeRun`, so integration
must select either the pure traced path or this effectful profiled path; it
must not execute both. Pipeline can tee `PassEvent` to `Config.stderr` only
when `LCC_PROFILE_PASSES` is enabled while always accumulating finished events
through `Timing.add_to_timer` for ordinary `-timings`.

## Verification

- `lake env lean -DwarningAsError=true LCC/Driver/CompilerProfile.lean` passes.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build
  LCC.Driver.CompilerProfile` passes all 158 jobs.
- The ordered pass-label extraction matches `CompilerTrace` for all 21 pass
  invocations, including both conditional Renumbering positions.
- Untracked-file-aware `git diff --no-index --check` passes for both owned
  paths.
- The owned paths contain no `sorry`, custom axiom, `native_decide`,
  `bv_decide`, `unsafe`, new partial definition, or Mathlib import.

## Remaining boundary

The parent still owns Pipeline selection, the process CPU clock callback,
`Timing.add_to_timer` accumulation, and the optional `LCC_PROFILE_PASSES`
stderr tee. No executable or corpus timing was run because this assigned slice
does not own that integration.
