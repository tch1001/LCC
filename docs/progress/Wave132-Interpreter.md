# Wave 132 — Interpreter

Date: 2026-10-06

## Scope

Reviewed the uncommitted concrete OCaml runtime comparator and bounded
`Mode.All` path in `LCC/Driver/Interp.lean` against
`/home/degen2/lcc/driver/Interp.ml` and the extracted OCaml layouts under
`/home/degen2/lcc/extraction`.

## Completed slice

- Repaired `compare_cont` for `Kswitch2`.  `Interp.ml` deliberately has no
  same-constructor `Kswitch2` case, so two `Kswitch2` values fall through to
  equal constructor ranks and their nested continuations are not compared.
- Added a direct guard for that source behavior.
- Strengthened the concrete All-mode deduplication guard: two propositionally
  different return states whose continuations differ below `Kswitch2` now
  exercise source-runtime merging while retaining the first representative's
  ID and world.

The proof-carrying `StateComparator` API remains unchanged.  The concrete
OCaml comparator is intentionally only source runtime equivalence: an `.eq`
result does not prove Lean propositional equality, and the OCaml-backed
All-mode path may therefore merge unequal Lean states.

## Validation

```text
~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/Interp.lean
flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Driver.Interp
```

Both pass.  The focused Lake build completed `58/58` jobs.

## Integration and limits

- No `LCC.lean`, lakefile, root progress, or unrelated file was edited.
- No new import is required; the repaired definitions remain in the existing
  `LCC.Driver.Interp` module.
- `Stuckstate` comparison remains the documented total Lean extension of
  source cases that use `assert false` outside the reachable `StateMap` path.
- Memory permissions and proof fields remain intentionally absent from the
  source runtime key, exactly as in `Interp.ml`; callers needing exact equality
  must continue to use `StateComparator`.

## Next-wave runtime integration plan

The current `Pipeline.runAction` arm for
`PlanAction.interpret source preprocessed` ignores the preprocessed artifact
and throws the fixed "not available" error.  The next port wave should replace
only that arm after adding the following explicit runtime boundary; it should
not choose a large private fuel constant.

1. Read the planned preprocessed artifact exactly as `compileCFile` does
   (`"-"` means stdin), then call `s.frontEnd.parse s.options source text`.
   Keep the returned `Csyntax.program` and `Atoms.Table`; the declaration-atom
   table is not needed by execution.
2. Map `s.state.interpreterMode` directly to `Interp.Mode` and
   `s.state.interpreterTrace` to `Interp.Config.trace`.  Dispatch `First` and
   `Random` to `Interp.execute_fuel`; dispatch `All` directly to
   `Interp.execute_all_fuel_ocaml`, because `execute_fuel` intentionally
   returns `unsupportedAllMode` for `All`.
3. Pass an explicit user-visible execution bound into those APIs.  A single
   option may be documented as transitions for `First`/`Random` and complete
   frontier levels for `All`, or the two bounds may be separate.  With the
   current total APIs, plain `-interp` cannot silently invent a default fuel:
   require a bound or keep `-interp` unavailable until an approved unbounded
   IO runner exists.  `fuelExhausted` must be diagnosed as a limit failure,
   never reported as successful program termination.
4. Resolve the entry point through the existing frontend flags: C2C has
   already interned `flags.main_function_name` and stored it in
   `program.prog_main`.  Obtain the wrapper atom with
   `(Atoms.intern_string atoms "%main%").1` and pass it as
   `generatedMainId`; this reproduces `Interp.ml` when a nonstandard main type
   needs a generated `int main(void)` wrapper.  Retain the updated atom table
   from `Atoms.intern_string` for presentation so `%main%` can be rendered.
   The existing wrapper behavior intentionally passes zero for both `argc`
   and `argv`.
5. Construct `Interp.sourceExecutionCallbacks maxStringBytes randomIndex`.
   `maxStringBytes` is a second totalization limit used for the format string
   and `%s`; expose it in runtime configuration rather than hiding a constant.
   `First` and `All` can use a callback that always returns zero because it is
   not consulted.  `Random` needs one IO-acquired seed per interpreted source
   and a pure deterministic `time -> successorCount -> index` projection;
   the callback result is normalized modulo the positive successor count.
   Inline assembly remains unsupported, matching `Interp.ml`.
6. Treat `printf` as captured stdout, not as an effect inside semantics.  In
   quiet mode, emit the aggregate `capturedOutput` exactly once.  Do not also
   emit `ExecutionStep.output` or `AllCallbackOutput.output`.  For traced
   execution, first add one ordered driver-event stream: the current reports
   preserve all bytes, but the single-path report does not separately label
   callback bytes produced by the final stuck step, and aggregate output
   cannot be interleaved exactly with observable-event diagnostics and
   transitions.
7. Render trace level 0 as program stdout only; level 1 additionally renders
   observable events and termination reports; level 2 additionally renders
   each pre-step state and selected/all transition.  Atom names come from
   `Atoms.extern_atom`.  Before enabling `-trace`, add the missing state
   renderer (including the fixed-up program and initial state) or extend the
   reports with enough ordered presentation data; `capturedOutput` alone is
   insufficient for source-order trace output.
8. Add typed runtime completion propagation rather than throwing a generic
   `IO.userError`, since `Pipeline.runAction : IO Unit` currently forces
   `LCCMain` to return 1.  For `First`/`Random`, `.terminated code` must stop
   the plan and become the program exit status (the platform-observable low
   eight bits); preparation failure or `.stuck` must stop with 126.  In `All`,
   terminal states do not determine process status: completed exploration is
   0, any source-order stuck state is 126, and explicit bound exhaustion is a
   driver limit error.  Multiple `-interp` inputs must stop at the first
   process-ending result, as the OCaml driver's `exit` does.

One additional All-mode prerequisite is source-order early abort on undefined
behavior.  `execute_all_fuel_ocaml` currently records a stuck state and keeps
visiting the rest of that frontier, whereas `Interp.ml` exits 126 immediately.
Either add an early-stopping runtime variant or return an ordered stop event
that prevents printing callback output computed after the first stuck state.
Until that is done, the comparator and frontier ordering are usable, but the
`All` IO behavior is not yet process-level parity.

The precise next implementation step is therefore to define the explicit
runtime-limit and typed-completion interface in the driver layer, plus an
ordered interpreter presentation stream, then wire the existing
`PlanAction.interpret` artifact through parsing and the mode-specific API.
