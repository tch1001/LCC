# Wave 133 — InterpEvents

Date: 2026-10-07

## Scope

Owned `LCC/Driver/Interp.lean` only.  Added the source-ordered presentation
boundary and a process-parity `All` runtime without changing the existing pure
execution APIs.

## Public API

- `PresentationEvent` records pre-step states, callback bytes, individual
  observable events, selected or all-mode transitions, termination, and stuck
  diagnostics in source presentation order.
- `explore_one_fuel_ordered` returns the existing `ExecutionReport` together
  with ordered presentation data.  Callback output from a final stuck step is
  now separately identifiable.
- `AllRuntimeStatus` distinguishes `completed`, `stuck`, and `fuelExhausted`.
- `explore_all_fuel_ocaml_early` uses the concrete OCaml runtime comparator and
  stops while traversing the current frontier at the first source-order stuck
  state.
- `execute_fuel_ordered` and `execute_all_fuel_ocaml_early` retain the prepared
  fixed-up program, global environment, initial state, and world for a later
  state renderer.

All pre-existing definitions, report structures, and execution functions keep
their signatures and behavior.

## Ordering and stop contract

For `All`, all trace-2 state headers for a level precede stepping, as in
`Interp.ml`.  For each visited state, callback bytes precede observable events;
all successor traces precede transition records.  A stuck state's own callback
bytes are retained because source `printf` runs before the failed semantic
result.  The traversal then returns immediately: no later state's callback is
evaluated or included in `callbackOutputs`, `capturedOutput`, or presentation
events.

At trace level 1 an IO adapter should consume callback, observable, terminated,
and stuck events.  State and transition events are the additional trace-2
data.  Process exit/status propagation remains outside this pure module.

## Guards

- A terminal single-path state produces ordered state and termination events,
  ensuring default trace level 1 has termination data.
- A two-state `All` frontier whose first state emits callback bytes and becomes
  stuck records only that first callback, returns `.stuck`, and has no residual
  frontier or transitions.

## Validation

```text
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/Interp.lean
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Driver.Interp
```

Both pass.  The focused Lake build completed 58 jobs.

## Remaining limits

- State rendering itself remains an IO-adapter concern; this module now retains
  the fixed-up context and ordered state data required to implement it.
- `All` early stop intentionally uses the source runtime comparator, whose
  `.eq` result is coarser than Lean propositional equality.  The existing
  proof-carrying comparator API remains unchanged.
- The bounded APIs still require caller-supplied transition/frontier and string
  limits; no hidden unbounded or private-fuel runner was added.
