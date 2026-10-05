# Wave 132 — executable pipeline integration

Final integration: the parent fixed a missing `do` in assembly cleanup and
made the static-object regression actually reference its static declaration
(unused static declarations are correctly removed by Cleanup). Strict checks
for both modules pass. The combined library/executable build passes 2,119
jobs. `tests/pipeline-smoke.sh` verifies every typed dump, successful assembly
execution, debug assembly, and retained-prefix dump-write failure receipts.

Label: `Pipeline`

## Scope

Owned files:

- `LCC/Driver/Pipeline.lean`
- `LCC/Driver/FrontendHook.lean`

No root import, executable entry point, build configuration, or compiler-trace
adapter file was edited.

## Implemented

`FrontendHook` is now independent of `Pipeline`, removing the import cycle
that prevented the executable pipeline from consuming it.  Its existing
`translate`/`run`/`parseWith` split remains, with a narrow standalone
`Options` and `FrontEnd` interface.  `parseTranslationWith` adds the complete
result path used by Pipeline while `parseWith` preserves the original tuple
callback.  `Translation` retains `Elab.ElabState`, ordered Unblock debug
events, and the final `C2C.State`.

`Pipeline.parse_c_file` delegates diagnostics and translation to that hook and
supplies the existing `-dparse` / `-dc` callback.  One successful invocation
therefore parses, elaborates, transforms, and converts exactly once, while the
frontend dumps use the same materialized C and Csyntax values and exact C2C
atom/declaration tables.  `Pipeline.FrontEnd.parse` now returns the full
translation, keeping all three debug handoff values alive through backend
compilation.

The frontend enables Elab's collector from `flags.option_g`, runs the same
mandatory Unblock, switch normalization, optional packed-structure and
structure-passing, and final Rename sequence as `Parse.transform_program`,
and retains `Unblock.programWithDebug`'s ordered events.  It initializes C2C
with `elabState.debugState`, calls `convertProgramWithDebugEvents`, and retains
the completed `c2cState.debugState`; no debug pass is rerun.

The verified backend now has two explicit pure phases:

- `compile_csyntaxTrace` runs `CompilerTrace.transf_c_program` once with the
  same per-unit compiler options and oracles formerly installed by
  `compile_csyntax`;
- `finish_csyntax` projects the retained compiler result through the existing
  one-time `Asmexpand.expand_program` and assembly renderer.

The compatibility entry point `compile_csyntax` composes those two phases and
keeps its previous signature.

`compileCFile` writes the trace through `CompilerTraceIO.writeRun` before
running assembly expansion.  Thus every enabled Clight, Cminor, RTL 0–8, LTL,
and Mach artifact whose hook was reached remains on disk if a later verified
pass or assembly expansion fails.  A dump-write failure stops before assembly
expansion and reports the adapter's complete receipt: the written prefix, the
typed failure, and the failed/unattempted suffix.  If the verified compiler
also failed, its rendered error is included instead of being hidden by the
write error.  Failed assembly output is removed; previously written dump files
are deliberately retained.

The obsolete Pipeline comment claiming the typed backend hooks require a new
IO printer class is removed.  `-dalloctrace` remains a separate unsupported
boundary because it is not part of `CompilerTrace`.

## Focused checks

The owned files contain existing frontend guards plus new guards covering the
Elab → Unblock → C2C debug-state handoff, registered/generated Clight temporary
spelling, and a receipt with a successful Clight prefix, failed Cminor write,
and unwritten Cminor and RTL suffix.  `git diff --check` passes, and the owned
files contain no `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`,
or new partial definition.

Attempted commands:

```text
lake env lean -DwarningAsError=true LCC/Driver/FrontendHook.lean
lake env lean -DwarningAsError=true LCC/Driver/Pipeline.lean
flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Driver.FrontendHook
```

The direct checks could not start because dependency oleans were absent.  The
first serialized focused build rebuilt dependencies but stopped in concurrent,
externally owned work before reaching either owned module:

- `LCC/Cparser/Cprint.lean`: string-slice append type error and parse error;
- `LCC/Cparser/Unblock.lean`: noncomputable/LCNF failures in the active
  totalization/debug changes;
- `LCC/Cparser/Lexer.lean`: deterministic heartbeat timeout.

No external file was changed to work around those failures.

The Elab, C2C, Cprint, Cutil, and Unblock workers subsequently reported their
owned repairs and debug APIs complete.  Final strict/focused validation of this
slice still waits for the active Lexer worker: `LCC/Cparser/Lexer.olean` is
absent, and the parent explicitly requested that dependent builds remain
stopped while its memory blow-up is investigated.

## Integration notes

- The current `PrintClight.PrintConfig` exposes one literal mode for the whole
  program, unlike C2C's per-atom literal table.  Pipeline conservatively uses
  `.No_literal` for `-dclight`; fixing per-global literal spelling belongs in
  the printer/trace API, not this integration.
- The final C2C debug collector is retained by Pipeline but is not yet consumed
  by a later debug-aware backend/assembly adapter in this owned slice.
- Elab currently calls `Cleanup.program` internally and clears its buffered
  declarations before returning.  Therefore `Cleanup.programWithEvents`'s
  removal stream is no longer recoverable in `FrontendHook`; replaying those
  removals requires a small Elab-owned result/API extension.  This slice does
  not rerun Cleanup over the already-cleaned AST or reconstruct removals from
  debug tables, either of which would give a misleading receipt.
- `LCCMain` and root imports already select `Pipeline.defaultFrontEnd`; no
  changes to those files are required for this wiring.
