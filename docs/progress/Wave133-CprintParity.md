# Wave 133 — Cprint literal parity

## Scope

- Assigned module: `LCC/Cparser/Cprint.lean`.
- Source oracle: `/home/degen2/lcc/cparser/Cprint.ml`.
- Kept the known width-sensitive `Format` boundary unchanged.

## Completed

- Fixed GCC attribute string arguments to use the same C byte-string escaping
  as ordinary `CStr` constants.  The previous private path inserted the raw
  payload between quotes, so embedded quotes, backslashes, newlines, and
  nonprintable bytes could produce invalid or source-divergent C.
- Matched the source printer's `", "` separator between multiple attribute
  arguments while consolidating both paths on the existing `attrArg` helper.
- Added a focused guard covering a mixed identifier/string attribute argument
  list with a newline, quotes, a backslash, and byte `0x01`.

## API and proof impact

- No public API changes.
- No proof declarations or contracts changed.
- No imports, axioms, unsafe code, or partial definitions added.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Cprint.lean`
  — passed.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.Cprint`
  — passed, 3 jobs.
- `git diff --check -- LCC/Cparser/Cprint.lean` — passed.
- Focused forbidden-feature scan of `LCC/Cparser/Cprint.lean` — clean.

## Remaining limits

- OCaml `Format` soft breaks are still flattened to deterministic spaces;
  width-sensitive wrapping remains intentionally out of scope.
- Wide-character literal rendering was not changed in this bounded pass.
