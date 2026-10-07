# Wave 134 — GNU debug metadata

## Scope

Owned files:

- `LCC/Debug/Runtime.lean`
- `LCC/Debug/DebugInformationAdapter.lean`
- `LCC/Debug/PrintAsmAdapter.lean`
- `LCC/Debug/DebugToAsm.lean`
- `tests/debug-info-smoke.sh`

No driver, root import, shared progress, or Diab implementation was changed.

## Implemented

- Added source-aware GNU render entry points at each pure adapter boundary:
  `PrintAsmAdapter.renderProgramWithDebugFilesAndSources`,
  `DebugToAsm.renderGnuProgramWithSources`,
  `Runtime.renderExpandedProgramWithSources`, and
  `Runtime.expandAndRenderWithSources`.
- Preserved every existing entry point as a compatibility wrapper passing an
  empty source binding list.
- Added `DebugInformationAdapter.sourceFileNames` and
  `Runtime.sourceFilesToLoad`. The latter returns the collector's stable file
  enumeration only when `-S` or `-dasm` requests source comments. Filesystem
  loading remains an IO-layer responsibility for parent Pipeline integration;
  missing bindings continue to suppress comments without changing `.file`,
  `.loc`, or DWARF generation.
- Added executable guards for nested scope structure, optimized live ranges,
  translated labels, multiple collector source files, source-load selection,
  and source-comment rendering through the DWARF-aware assembly adapter.
- Strengthened `tests/debug-info-smoke.sh` with an optimized preprocessed unit
  containing two nested lexical blocks, eight one-character names, two virtual
  source files, parameters, and register-tracked locals. The test verifies
  first-use `.file` numbering, `-g0` exclusion, GNU assembly acceptance,
  `.debug_info`/`.debug_line`, nested DIEs, both declaration-file numbers,
  short inline DWARF strings, decoded lines for both files, and register
  expressions in `.debug_loc`.
- After parent Pipeline integration, made those two virtual names resolve to
  real source files and required `-g -S` to copy marked lines from both files;
  `-g0 -S` must copy neither line. When GDB is available, the smoke also links
  a non-PIE executable, stops at `unit-main.c:5`, and requires parameter `x`
  plus optimized nested locals `y` and `n` to have their expected values.

## Validation

- `bash -n tests/debug-info-smoke.sh` — passed.
- The earlier metadata-only `bash tests/debug-info-smoke.sh` run passed against
  LCC with GCC, GNU `readelf`, and GNU `objdump`: two lexical-block DIEs, at
  least five location attributes, both virtual files, and all short names.
- Final candidate validation passed with
  `LCC=/tmp/lcc-wave134/candidate2/lcc bash tests/debug-info-smoke.sh`; the
  complete receipt is `/tmp/lcc-wave134/debug-info-smoke-candidate2.log`.
  It confirms both real source files are copied under `-g -S`, neither source
  locations nor source text appear under `-g0 -S`, GCC accepts both assembly
  outputs, and GNU `readelf`/`objdump` decode the nested scopes, short names,
  two source files, and optimized locations.
- The same candidate run passed the focused GNU GDB assertions: breakpoint
  `unit-main.c:5` resolved function `f`, parameter `x = 4`, local `y = 5`, and
  nested local `n = 10`. The success line in the receipt is emitted only after
  all four exact checks pass.
- The extended assertions also passed against upstream `ccomp` as a control.
- `git diff --check` for all owned paths — passed before this note was added.
- Forbidden-construct scan over the four Lean modules found no `sorry`, custom
  axiom, `native_decide`, `bv_decide`, or `unsafe` use.
- Focused Lake build passed (92 jobs):
  `flock /tmp/lcc-wave134-build.lock lake build
  LCC.Debug.DebugInformationAdapter LCC.Debug.PrintAsmAdapter
  LCC.Debug.DebugToAsm LCC.Debug.Runtime`.
  The owned modules built cleanly; the command replayed existing non-fatal
  `Cutil`, `FSetAVLplus`, and `AisAnnot` warnings/informational output.

## Remaining boundaries

- Parent Pipeline now performs best-effort reads for
  `Runtime.sourceFilesToLoad frontend` and passes successful bindings to
  `Runtime.expandAndRenderWithSources`; the smoke covers that live path.
- The checks cover GNU x86-64 assembly and structural DWARF acceptance, not
  interactive debugger behavior or full debugger parity.
- Diab target-epilogue scope/file metadata remains outside this fixed Linux
  target task and is not claimed complete.
