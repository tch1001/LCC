# Wave 134 — Driver options

Label: `DriverOptions`

## Scope

Changed only the assigned driver option implementation and CLI regression
suite:

- `LCC/Driver/Driver.lean`
- `tests/driver-cli.sh`

`LCC/Driver/CommonOptions.lean` and `LCC/Driver/Clflags.lean` were reviewed
against upstream but did not require source changes. No main, diagnostics,
pipeline, root import, or shared progress file was modified.

## Implemented

- Added `ImmediateAction` and `immediateAction`, then changed `Driver.parse` to
  consume arguments left-to-right and stop after `-help`, `--help`, `-version`,
  or `--version`. This matches upstream's option actions, which call `exit 0`
  during parsing. Earlier errors still win, later errors are unobserved, and
  option arguments such as `-o -help` are consumed rather than treated as
  immediate actions.
- Made `parseAndValidate` return immediate requests without applying normal
  no-input or compilation validation.
- Replaced the broad, silently accepting diagnostic handling for
  `-fmax-errors=` with an integer parser that reports `CmdError.integerArgument`.
  Non-positive source integers map to Lean's documented `0 = unlimited`
  representation, preserving upstream behavior for values such as `-1`.
- Restricted `-fdiagnostics-format=` to the upstream `ccomp`, `msvc`, and `vi`
  pattern. Invalid values that do not match fall through to the driver's
  unknown-option action; suffixes beginning with a valid format are rejected
  by the format action, matching the source parser's observable distinction.
- Restored upstream's unknown-warning diagnostic for unknown
  `-Werror=<warning>` arguments and for bare `-W`, while keeping unknown
  `-Wno-*` forms silent.
- Added kernel-evaluated guards and black-box CLI cases for immediate ordering,
  later-error suppression, earlier-error precedence, option-argument
  consumption, malformed diagnostic arguments, diagnostics-format suffixes,
  negative max-error parity, and unknown `-Werror=` warning names both with
  and without global `-Werror`.

## Validation

- `flock /tmp/lcc-wave134-build.lock lake build LCC.Driver.Driver` — passed
  (26 jobs; only pre-existing replayed linter warnings).
- `flock /tmp/lcc-wave134-build.lock lake env lean -DwarningAsError=true
  LCC/Driver/Driver.lean` — passed with no output.
- The generated current `Driver.c` was compiled under the build lock and linked
  to `/tmp/lcc-wave134-driveroptions` using Lake's existing `lcc.rsp` response
  file. Focused direct CLI probes passed with statuses `2` for unknown option,
  malformed `-fmax-errors`, and malformed diagnostics format.
- `LCC=/tmp/lcc-wave134-driveroptions bash tests/driver-cli.sh` — `driver CLI
  checks passed`.
- `bash -n tests/driver-cli.sh` and `git diff --check` for the owned paths —
  passed.

## Remaining gaps

The canonical `lake build lcc` aggregate rebuild was attempted twice but was
blocked by concurrent, out-of-scope Wave134 edits. The first attempt failed in
`LCC/Lib/FSetAVLplus.lean` and `LCC/Cparser/Lexer.lean`; the retry failed in
`LCC/Lib/FSetAVLplus.lean` and a `LCC/Cparser/Parse.lean` guard. The focused
driver module, generated native driver object, temporary executable, and full
assigned CLI suite all passed. Parent integration should rerun the serialized
`lake build lcc` after those owners finish; no production-readiness claim is
made from the temporary-link validation.
