# Wave 132 — DebugAdapter

## Scope

Audited the explicit collector → DWARF → assembly adapters against
`debug/DebugInformation.ml`, `debug/Dwarfgen.ml`, and `backend/PrintAsm.ml`.

## Change

`DebugInformationAdapter.runDiab` now derives Diab source-file numbers from
the supplied `DebugInformation.State`. This matches CompCert, where
`Dwarfgen.diab_file_loc` calls `DebugInformation.diab_file_loc` directly, and
prevents a caller-provided `Dwarfgen.Target.diab_file_number` callback from
silently observing a different file-number table than the definitions,
scopes, and label translations in the collector snapshot.

The public runner signature remains unchanged. `targetWithState` exposes the
state binding for callers that need the adapted target separately. Focused
guards cover successful and missing Diab file-number lookups, override of a
conflicting target callback, and preservation of scope-range/source-label
address mappings through `information`.

`PrintAsmAdapter.target` now evaluates `TargetPrinter`'s selected label,
section-name, symbol, and comment callbacks under `Config.asm`. DWARF emitted
for macOS and Cygwin therefore uses the same spelling as the surrounding
assembly instead of the build-default/ELF spelling. Guards pin all four
callbacks for ELF, macOS, and Cygwin.

## Validation

- `lake env lean -DwarningAsError=true LCC/Debug/DebugInformationAdapter.lean`
  passed.
- `lake env lean -DwarningAsError=true LCC/Debug/PrintAsmAdapter.lean` passed.
- `lake env lean -DwarningAsError=true LCC/Debug/DebugToAsm.lean` passed.
- `flock /tmp/lcc-wave132-build.lock lake build
  LCC.Debug.DebugInformationAdapter` passed (28 jobs; replayed pre-existing
  `Cutil` linter warnings).
- `flock /tmp/lcc-wave132-build.lock lake build
  LCC.Debug.PrintAsmAdapter` passed (58 jobs).
- `flock /tmp/lcc-wave132-build.lock lake build LCC.Debug.DebugToAsm` passed
  (67 jobs; replayed pre-existing `Cutil` linter warnings).

## Boundary

The adapter consumes the Diab file-number table after the target epilogue has
populated it, as in CompCert. Creating Diab target-specific line/debug/start/end
labels remains the target printer's responsibility and is not fabricated by
the x86 assembly adapter.
