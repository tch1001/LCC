# Wave 133 — Frontend Cleanup Debug Handoff

Final parent integration: the initialized collector includes C2C builtin typedef dependencies, and its final state is consumed by debug-aware assembly expansion and GNU DWARF emission.

## Scope

Owned implementation file: `LCC/Driver/FrontendHook.lean`.

This slice connects the ordered declaration-removal stream produced while
`Elab.elaborated_program` runs `Cleanup` to the persistent debug collector
before the existing Unblock-event replay and C2C conversion.

## Integration contract

- Elab retains `Cleanup.RemovalEvent`s in its returned `ElabState`, in the
  order produced by `Cleanup.programWithEvents`.
- `FrontendHook.translate` replays that retained stream exactly once with
  `Cleanup.replayRemovalEvents` against Elab's existing `debugState`.
- The replayed state seeds `C2C.State.debugState`; Unblock's ordered scope
  events continue to be replayed by `C2C.convertProgramWithDebugEvents`.
- The adapter does not reconstruct discarded declarations and does not invoke
  `Cleanup.program`, `Cleanup.programWithEvents`, or `Cleanup.programWithDebug`
  a second time.
- Existing parse callback result shapes remain unchanged.

## Completed

- `FrontendHook.translate` initializes the collector with
  `DebugInformation.init sourcename initial_state` when `option_g` is enabled.
  The `-g0` path retains the untouched initial state.
- The returned Elab state is updated by replaying its retained
  `cleanupRemovalEvents` exactly once before `transformWithDebug` and before
  that state seeds C2C.
- The replayed state remains available as `Translation.elabState`; the final
  state, after Unblock and C2C callbacks, remains in `Translation.c2cState`.
- No public parse callback or result type changed.

## Guards

A focused `-g` translation includes an unused static global together with a
live global and `main`.  The guard checks that the unused global is absent
from the retained Elab collector and final C2C collector, while the live
definitions remain.  It also pins the real ordered stream: the synthetic
`__func__` removal precedes the unused static's removal; replaying the former
is a no-op because Elab intentionally excluded `__func__` from debug insertion.

The existing local-declaration case continues to check the ordered Unblock
handoff.  It now also checks that Elab and C2C retain the initialized source
filename and file list.  The `-g0` projection guard checks that no debug
initialization occurs.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true
  LCC/Driver/FrontendHook.lean` — passes with no output.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build
  LCC.Driver.FrontendHook` — passes all 129 focused jobs after the concurrent
  parser dependency settled.  Replayed dependency linter warnings and
  informational output are pre-existing; the owned module builds cleanly.
- `git diff --check` and the forbidden-construct scan pass for the owned Lean
  file and this receipt.
