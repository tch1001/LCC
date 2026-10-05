# Wave 132 — C2C (`C2C`)

## Scope

Owned file: `LCC/Cfrontend/C2C.lean`.

This wave continues checkpoint 130 without changing any existing conversion
signature or the recently totalized recursion.  It makes the debug boundary
explicit across declaration collection, Unblock scope discovery, C2C atom
assignment, and final composite-member layout.

## Implemented

- `C2C.State.debugState` remains the persistent collector handoff field.
- `C2C.State.debugImplementation` selects the existing
  `DebugInformation.Implem`; it defaults to
  `DebugInformation.default_debug`, so existing state literals and callers
  retain executable collection behavior.
- `runDebugCallback`, `getDebugImplementation`, and
  `setDebugImplementation` expose the paired callback/state boundary while
  respecting `flags.option_g`.  With `-g0`, callbacks and collector state are
  left untouched.
- All C2C-owned callbacks now dispatch through that selected implementation:
  global, parameter and local atoms; composite sizes; member atoms; plain
  member offsets; and bitfield offsets.
- `C2C.DebugCallbacks` exposes source-named declaration/scope callbacks for
  `insert_global_declaration`, `insert_local_declaration`,
  `enter_function_scope`, `enter_scope`, and `add_lvar_scope`.
- `DebugCallbacks.replayUnblockEvent(s)` consumes the existing ordered
  `Cparser.Unblock.DebugEvent` stream.  No duplicate event type was added.
- `convertProgramWithDebugEvents` is a companion entry point that first
  replays Unblock scope events and then delegates to the unchanged
  `convertProgram` API.

## Parent integration API

The frontend owner should preserve the collector returned by Elab and the
events returned by `Unblock.programWithDebug`, then run:

```lean
let initialC2CState : Cfrontend.C2C.State :=
  { flags := flags, debugState := elabDebugState }
let action := Cfrontend.C2C.convertProgramWithDebugEvents
  initialEnvironment Cfrontend.C2C.process_pragma unblockEvents unblockedProgram
let result := StateT.run action initialC2CState
```

The final collector is `finalC2CState.debugState`, or can be projected inside
the monad with `Cfrontend.C2C.getDebugState`.  A custom collector callback
record can be selected with `Cfrontend.C2C.setDebugImplementation`; normal
integration should use the default.

## Guards

The new boundary guard delegates through a custom tracing implementation and
checks the exact callback order:

1. global declaration;
2. local declaration;
3. function scope;
4. nested scope;
5. local-to-scope attachment;
6. final function atom from C2C.

It also checks the resulting function/parameter atoms and the root-scope →
nested-scope → local-variable tree.  A second guard checks that the complete
sequence is a no-op under `option_g = false`.  Existing guards continue to
cover composite sizes, member atoms/offsets, bitfield positions, global/local
atoms, malformed layout, total recursion, and diagnostics.

The composite guards were reconciled with the completed faithful Cutil layout:
the adjacent 3- and 5-bit `int` fields share one 32-bit storage unit, making
the inner struct 8 bytes and the containing struct 12 bytes.  For the
deliberately malformed 40-bit `int` field, source `Cutil.sizeof_layout_struct`
advances to the next storage unit and computes a 12-byte source size, while
verified `Ctypes.layout_field` rejects the over-wide field; the guard therefore
expects size 12 but no member offsets.  This split matches the two upstream
implementations rather than assigning a valid layout to malformed input.

## Validation

- `git diff --check -- LCC/Cfrontend/C2C.lean` passes.
- forbidden-construct scan for `sorry`, custom axioms, `native_decide`,
  `bv_decide`, `unsafe`, and `partial def` is clean.
- `lake env lean -DwarningAsError=true LCC/Cfrontend/C2C.lean` passes with the
  final callback, scope, and layout guards.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cfrontend.C2C`
  passes all 59 focused jobs.  Replayed dependencies emit only their existing
  non-fatal linter warnings; the owned module builds cleanly.

## Remaining integration boundary

Pipeline/Runtime must retain Elab's `DebugInformation.State` instead of
discarding it, retain `Unblock.programWithDebug`'s events, initialize
`C2C.State.debugState`, call `convertProgramWithDebugEvents`, and forward the
returned final state to later debug-aware backend stages.  Those modules have
separate owners and were not edited here.
