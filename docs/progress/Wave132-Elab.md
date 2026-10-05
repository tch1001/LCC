# Wave 132 — Elab

## Scope

Owned file: `LCC/Cparser/Elab.lean`.

This slice repairs the unfinished totalization present at wave start and
restores the two declaration callbacks from `cparser/Elab.ml` using the
existing persistent `LCC.Debug.DebugInformation.State`.

## Changes

- Replaced the timing-out mutually recursive source-size proof with executable
  source-representation bounds and completed the missing termination hints for
  anonymous-member, initializer, switch-case, statement, block, and function
  elaboration recursion.
- Preserved every public OCaml-shaped elaborator API; private fuel workers now
  report an explicit fatal diagnostic if their source-derived bound is ever
  exhausted.
- Added `ElabState.debugEnabled` and `ElabState.debugState`.  Defaults retain
  the prior no-op / `-g0` behavior and existing structure literals remain
  compatible through field defaults.
- `emit_elab` now applies `DebugInformation.insert_global_declaration` in
  source order when enabled and continues to honor `debuginfo := false` for the
  synthetic `__func__` declaration.
- `elab_block_body` now applies
  `DebugInformation.insert_local_declaration` to each emitted block-local
  declaration, matching `Elab.ml`.
- `getDebugState`, `setDebugState`, and `setDebugEnabled` expose the explicit
  boundary.  Focused guards pin enabled and disabled behavior, hidden global
  declarations, local declarations, and preservation of a pre-seeded scope.

## Integration handoff

`Pipeline.frontEnd` currently discards the `ElabState` returned by
`StateT.run`.  The required wiring is:

1. initialize Elab with `debugEnabled := flags.option_g`;
2. retain the returned `elabState`;
3. after applying the intervening C-to-C scope effects, initialize C2C with
   `debugState := elabState.debugState` (or the state obtained by replaying
   those scope effects over it).

In concrete terms, the current ignored result
`let (p, _) ← StateT.run (Elab.elab_file ast) ...` must become
`let (p, elabState) ← ...`, and the C2C initial state must include
`debugState := elabState.debugState`.  This wave does not edit Pipeline, C2C,
Unblock, or DebugInformation.

## Validation

- Initial aggregate failure log inspected:
  `/tmp/lcc-wave132/baseline-build.log`.
- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cparser/Elab.lean`
  passes with no output.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build
  LCC.Cparser.Elab` passes all 33 jobs; the owned target has no warnings.
- Forbidden construct and whitespace checks pass for the owned Lean file.
