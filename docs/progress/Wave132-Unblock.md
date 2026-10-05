# Wave 132 — Unblock

## Scope

Continued `LCC.Cparser.Unblock` parity against `cparser/Unblock.ml` without
changing the public entry points or integrating the module elsewhere.

## Completed

- Replaced the pass-entry fixed 256-step limits with computable work measures
  derived from the input expression, initializer, statement, and global list.
  Large blocks and translation units no longer silently retain or drop an
  unprocessed suffix solely because it occurs after the old cutoff.
- Added an initializer-lowering budget that accounts for the declared capacity
  of arrays, including assignments generated for omitted elements through
  `default_init`.  A 300-element local array initialized with one explicit
  element now lowers to all 300 assignments, matching `local_initializer` in
  the OCaml source.
- Preserved the pre-existing dirty traversal-order repair for OCaml's
  right-to-left argument evaluation.  New guards pin source-ordered hoisted
  locals and the corresponding actual debug-effect order across nested block
  scopes.
- Added focused guards for a declaration after 300 block statements and for a
  300-element partially initialized local array, both beyond the former limit.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Unblock.lean`
  — pass.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cparser.Unblock`
  — pass.
- `git diff --check -- LCC/Cparser/Unblock.lean docs/progress/Wave132-Unblock.md`
  — pass.
- Escape scan for `sorry`, custom axioms, `unsafe`, `partial def`,
  `native_decide`, and `bv_decide` in the assigned module — no hits.

## Boundaries

- Existing imports already expose the pass through `LCC.lean`, `Parse`, and
  `C2C`; no integration edit is needed.  None of those files, nor the
  elaborator or debug modules, was edited.
- Malformed hand-built ASTs retain the existing total fallbacks.  Default
  aggregate synthesis still inherits `Cutil.default_init`'s own bounded type
  traversal; elaborated C initializers remain the intended source domain.
