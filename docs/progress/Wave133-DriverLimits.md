# Wave 133 — Driver interpreter limits

Label: `DriverLimits`

## Scope

Owned `LCC/Driver/Driver.lean` only.  Runtime consumption remains with the
parent integration task.

## API

`LCC.Driver.State` now exposes two additive fields:

- `interpreterFuel : Option Nat := none`
- `interpreterStringLimit : Option Nat := none`

`PlanAction.interpret` is unchanged.  The runtime can read both limits from
the validated driver state without changing the existing compilation-plan
action shape.

## Behavior

- `-interp-fuel N` bounds single-path transitions and `-all` frontier levels.
- `-interp-string-limit N` bounds interpreted C-string reads in bytes.
- Both limits are mandatory with `-interp`; neither has a hidden default.
- Both limits are rejected without `-interp`.
- Malformed values use the existing option-specific integer diagnostic.
- Zero and negative values are normalized to the rejected zero state and
  receive an explicit positive-integer diagnostic during validation.
- Existing source planning and all unrelated options remain unchanged.
- Usage output documents both limits, their units, and the positive-value
  requirement.

## Validation

The owned module contains `#guard` checks for successful parsing, zero,
malformed input, a missing required limit, use outside interpreter mode, and
usage visibility.

```text
flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Driver.Driver
flock /tmp/lcc-wave133-build.lock bash -lc \
  '~/.elan/bin/lake build LCC.Driver.Driver && \
   ~/.elan/bin/lake env lean -DwarningAsError=true LCC/Driver/Driver.lean'
```

Both passed; the focused build completed all 26 jobs.  The build replayed
unrelated existing unused-variable warnings from `LCC/Cparser/Cutil.lean`;
the strict direct elaboration of `LCC.Driver.Driver` was clean.

## Remaining integration

The parent still needs to pass `State.interpreterFuel` to the selected bounded
execution function and `State.interpreterStringLimit` to
`Interp.sourceExecutionCallbacks`.  Limit exhaustion must remain a driver
failure rather than successful interpreted termination.
