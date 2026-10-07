# Wave 134 — GNU debug metadata

## Scope

Owned files:

- `LCC/Debug/Runtime.lean`
- `LCC/Debug/Dwarfgen.lean`
- `LCC/Debug/DebugInformationAdapter.lean`
- `LCC/Debug/PrintAsmAdapter.lean`
- `LCC/Debug/DebugToAsm.lean`
- `tests/debug-info-smoke.sh`
- `tests/debug-corpus.sh`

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
- Added `tests/debug-corpus.sh`, a non-destructive all-corpus debug runner. It
  requires exactly 84 current `tests/c/*.c` files, applies each source's
  `// FLAGS:`, gives every compile/link/object/readelf action 180 seconds and
  each executable 120 seconds, compares reference/LCC stdout plus typed exit or
  signal status, and rejects LCC objects that readelf cannot parse or diagnoses
  as malformed. Every case retains source/flags, command outputs, typed status
  metadata, executables/object, readelf dump, a TSV receipt, and an artifact
  hash manifest. Compiler hashes and stat identities are recorded before and
  after the run.
- Fixed the two corpus local-scope failures without an arbitrary fuel constant.
  `DebugInformationAdapter.localEntryFuelBound` now derives the default bound
  as twice the local-variable table size plus one: the mutual walk can consume
  one step in `collect_local_entries` and another in `local_to_entry` per table
  entry. Explicit nonzero `Naming.localEntryFuel` overrides remain unchanged.
- Matched upstream `debug/Dwarfgen.ml` for incomplete lexical-scope ranges.
  Missing endpoints or label translations now produce `dw_range.Empty`
  instead of aborting debug generation. DWARF 2 multi-ranges use exactly the
  upstream outer endpoints (last start and first end), while DWARF 3+ still
  emits a range list only when every pair translates.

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
- Immutable candidate2 debug corpus run:
  `LCC=/tmp/lcc-wave134/candidate2/lcc CCOMP=/home/degen2/lcc/ccomp
  ARTIFACTS=/tmp/lcc-wave134/debug-corpus-candidate2-final
  TIMEOUT=180 RUNTIMEOUT=120 tests/debug-corpus.sh`.
  Final result: 81 passed, 3 failed, 84 total, with candidate hash
  `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8`
  unchanged across the run. All 84 reference compile/links succeeded. For all
  81 LCC successes, runtime stdout/status matched and readelf accepted the
  object's `.debug_info`/`.debug_line` and decoded compile unit without a
  malformed-data diagnostic. There are exactly 84 per-case receipts and 84
  per-case artifact hash manifests.
- Exact candidate2 failures:
  - `28_queens.c`: `Dwarfgen: local-scope recursion bound exhausted`.
  - `40_mandelbrot.c`: `Dwarfgen: local-scope recursion bound exhausted`.
  - `44_sorts.c`: `Dwarfgen: missing scope range end`.
  Both full compile/link and separate object compilation fail with exit 2 for
  each case, so no runtime or readelf result exists for those three objects.
  Reference compile/link succeeds for all three.
- Final receipts are under
  `/tmp/lcc-wave134/debug-corpus-candidate2-final`; the console log is
  `/tmp/lcc-wave134/debug-corpus-candidate2-final.log`. The similarly named
  `/tmp/lcc-wave134/debug-corpus-candidate2` directory is an aborted invalid
  harness attempt that misclassified successful command receipts before the
  explicit exit/signal parser fix; it is not candidate evidence.
- Root-fix targeted rerun against the rebuilt executable passed all three prior
  failures: `28_queens.c`, `40_mandelbrot.c`, and `44_sorts.c`. Each compiled
  and linked under `-g`, matched upstream stdout and typed status at runtime,
  and produced an object accepted by GNU readelf. Receipts are under
  `/tmp/lcc-wave134-debug-rootfix-targeted.zh3p9I`; the console log is
  `/tmp/lcc-wave134-debug-rootfix-targeted.zh3p9I.log`.
- Frozen root-fix candidate
  `/tmp/lcc-wave134-debug-rootfix-candidate.5MbyC1/lcc` has SHA-256
  `443b14b7a92f53f170d1ae805d459416749138fca555744632a5bb13493394a6`.
  The complete 84-case rerun passed 84/84 with the compiler unchanged across
  the run. Every case compiled and linked with both compilers, matched runtime
  stdout plus typed exit/signal status, and had LCC object DWARF accepted by
  readelf. Receipts are under `/tmp/lcc-wave134-debug-rootfix-full.i9qy8Y` and
  the log is `/tmp/lcc-wave134-debug-rootfix-full.i9qy8Y.log`.
- The focused source/scope/location smoke also passed on that frozen candidate,
  including real source comments under `-g -S`, no source copy under `-g0`,
  GCC assembly acceptance, readelf/objdump decoding, and the available GDB
  breakpoint check for parameter `x` and nested locals `y`/`n`. Log:
  `/tmp/lcc-wave134-debug-info-rootfix.log`.
- `git diff --check` for all owned paths — passed after the final receipt update.
- Forbidden-construct scan over the five owned Lean modules found no `sorry`, custom
  axiom, `native_decide`, `bv_decide`, or `unsafe` use.
- Focused Lake build passed (92 jobs):
  `flock /tmp/lcc-wave134-build.lock lake build
  LCC.Debug.DebugInformationAdapter LCC.Debug.PrintAsmAdapter
  LCC.Debug.DebugToAsm LCC.Debug.Runtime`.
  The owned modules built cleanly; the command replayed existing non-fatal
  `Cutil`, `FSetAVLplus`, and `AisAnnot` warnings/informational output.
- After the root fixes, the focused locked build of `LCC.Debug.Dwarfgen` and
  `LCC.Debug.DebugInformationAdapter` passed, including the new executable
  guards. The first requested locked root build encountered concurrent
  Pipeline references before their Diagnostics definitions had landed; after
  that worker completed the interface, `flock /tmp/lcc-wave134-build.lock lake
  build` passed (1839 jobs), followed by a passing locked `lake build lcc`
  (562 jobs). No shared artifact was replaced with baseline source.

## Remaining boundaries

- Parent Pipeline now performs best-effort reads for
  `Runtime.sourceFilesToLoad frontend` and passes successful bindings to
  `Runtime.expandAndRenderWithSources`; the smoke covers that live path.
- The checks cover GNU x86-64 assembly and structural DWARF acceptance, not
  interactive debugger behavior or full debugger parity.
- The 84/84 corpus and focused GDB sample close the three observed `-g`
  failures, but they do not establish full debugger parity or production-debug
  readiness across other targets, optimizers, assemblers, and debuggers.
- Diab target-epilogue scope/file metadata remains outside this fixed Linux
  target task and is not claimed complete.
