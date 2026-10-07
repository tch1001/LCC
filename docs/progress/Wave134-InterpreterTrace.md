# Wave 134 — InterpreterTrace

Date: 2026-10-08

## Scope

Owned `LCC/Driver/Interp.lean`.  Ported the missing pure state and reduction
rendering used by `driver/Interp.ml` at full trace level 2.  No semantic step,
callback, execution bound, or frontier behavior changed.

## Public API

- `RenderContext` makes the atom printer, fixed-up source program, and semantic
  global environment explicit.
- `name_of_fundef`, `name_of_function`, `invert_local_variable`, and
  `render_pointer` provide the source state printer's name and pointer lookup.
- `render_value` and `render_state` render statement, expression, call, return,
  and stuck states without mutable formatter hooks.
- `render_presentation_event` applies the explicit trace-level policy to the
  existing source-ordered `PresentationEvent` stream: callbacks and fatal
  diagnostics at level 0; observable events and termination at level 1; states
  and selected/all reduction arrows at level 2.  Levels above 2 render like 2.
- `render_presentation` concatenates a complete recorded stream without
  re-running callbacks or semantic transitions.

Function lookup uses the same extracted-OCaml structural keys as the existing
runtime state comparator.  This is the value-based Lean counterpart of
`Interp.ml`'s physical-identity lookup and deterministically selects the first
matching program definition.

## Runtime hookup

After `prepareDetailed` succeeds, construct:

```lean
let context : Interp.RenderContext :=
  { atom := Atoms.extern_atom atoms
    program := initial.program
    ge := initial.ge }
```

Then emit each ordered event with
`Interp.render_presentation_event config.trace context event` (or emit the
whole stream with `Interp.render_presentation`).  The Wave 134
`InterpRuntime.lean` worker has already adopted this API in the shared tree and
accepts trace level 2; Pipeline remains parent-owned.

## Guards

- Expression-state rendering resolves the fixed-up function name and prefers a
  local variable when rendering a pointer with an offset.
- Single-path trace 2 renders a time/state header followed by its selected
  reduction rule.
- All-mode trace 2 renders the exact numbered source and target state labels.
- Observable events are hidden at level 0 and rendered at level 1; fatal stuck
  state diagnostics remain visible at level 0.
- Existing event guards continue to cover event/value formatting and signed
  pointer offsets.

## Validation

Attempted under the required shared build lock:

```text
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/Interp.lean
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build LCC.Driver.Interp
```

Both commands pass.  The focused target completed 58 jobs.  It replayed
warnings from the concurrently modified `LCC/Lib/FSetAVLplus.lean`; that file
is owned by another worker and was not modified here.

`git diff --check -- LCC/Driver/Interp.lean` passes.  The owned source contains
no `sorry`, custom axiom, `native_decide`, `bv_decide`, or `unsafe` escape.

## Remaining gap

No gap remains in the owned pure rendering API.  Process-level trace-2 CLI
validation and Pipeline acceptance are integration-owner work; no
production-readiness claim is made from these focused checks.
