# Wave 133 — Clightgen runtime

Scope: `LCC/Export/Runtime.lean` and `ClightgenMain.lean`.

## Implemented

- Restored the source driver's immediate-exit semantics for `-help`, `--help`,
  `-version`, and `--version`.  Once one of these options is reached during
  left-to-right parsing, later malformed options are ignored, just as
  `ExportDriver.ml` exits from the option action itself.
- Kept response-file expansion and configuration discovery ahead of option
  parsing.  Errors in either boundary therefore remain visible even when an
  expanded argument list later contains help or version.
- Added kernel-evaluated guards for help/version before an invalid option, an
  invalid option before help, and `-o -help` consuming `-help` as the output
  argument rather than treating it as an exit request.

## Audit result

- Wave 132's output cleanup, preprocessor temporary cleanup, timing-on-error,
  and `-dprepro` persistence behavior remain intact; no safe additional gap
  was found in `LCC/Export/Runtime.lean`, so it was not changed.
- No shared `Driver` or `CommonOptions` API changed.  The source reference in
  this checkout is `export/ExportDriver.ml`; there is no
  `export/Clightgen.ml` file.

## Validation

- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build
  LCC.Export.Runtime ClightgenMain` passed all 166 focused jobs.  Replayed
  dependencies emitted only their pre-existing linter warnings.
- Warning-as-error direct elaboration passed for `ClightgenMain.lean` and
  `LCC/Export/Runtime.lean` after the focused build materialized dependencies.
- `git diff --check` passed for the owned paths and this receipt.

## Remaining limits

- Unexpected internal Lean exceptions still pass through the executable's
  generic error boundary rather than OCaml's `crash` formatter/backtrace path.
  This does not affect ordinary option, diagnostic-abort, preprocessing, or
  filesystem errors.
