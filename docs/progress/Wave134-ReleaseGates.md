# Wave 134 — Release gates

Topic: `ReleaseGates`

## Scope and result

Added a fail-closed engineering-readiness contract for an x86-64 Linux LCC
candidate, with separate opt-in distribution authorization. This work does
**not** claim that LCC is production-ready. One current code/coverage blocker
remains. The independent readiness audit and final clean all-gate run are
separate pending validation statuses, not self-referential machine-read
blockers.

Owned paths changed:

- `.github/workflows/lean_action_ci.yml`
- `.github/workflows/release-gates.yml`
- `tools/validate-release.sh`
- `docs/production-readiness.md`
- `docs/progress/Wave134-ReleaseGates.md`

No Lean source, test source, root import, or parent-owned status document was
edited by this worker.

## Gate design

- Default engineering mode validates a clean technical candidate without a
  tag, signature, legal decision, or human authorization file.
- Explicit `--distribution` mode runs the same technical gates and then adds a
  signed annotated tag plus commit-bound distribution records.
- Missing tools, Coq/Rocq libraries, corpus entries, comparators, runtime
  inputs, installation artifacts, external upstream tests, or discovered
  regressions fail closed. There is no reduced technical mode.
- Baseline CI syntax-checks the validator and exercises an intentionally
  incomplete engineering preflight, asserting dynamic discovery, blocked later
  gates, default-mode separation from distribution authorization, and a valid
  receipt hash manifest.
- Builds and the canonical proof-boundary tool serialize on
  `/tmp/lcc-wave134-build.lock`. This worker did not start a Lake build.
- A separate run-wide lock rejects concurrent candidate validators. The final
  integrity gate rejects changed HEAD, index/worktree, tracked source hashes,
  upstream-test state, major external-input hashes, or `lcc`/`clightgen` hashes
  relative to their immediate post-build values.
- The corpus is unfiltered, cannot shrink below 84 cases, and must retain
  contiguous numeric prefixes. Assembly differences require reviewed
  classification and evidence; raw text inequality is not itself wrong-code
  evidence.
- The newly discovered `export-corpus.sh` requires default canonical Clight and
  Csyntax emission for every corpus source with its declared flags, producing
  at least 168 timeout-bounded, hash-receipted results. `export-smoke.sh`
  separately performs 12 real Coq checks. The corpus emission gate is broad
  serializer coverage, not a semantic proof or 168-file Coq validation claim.
- The newly discovered `upstream-regression.sh` derives `TESTS`, `TESTS_COMP`,
  `TESTS_DIFF`, `EXTRAS`, and `FAILURES` from the pinned upstream Makefile,
  preserves Runtest comparison behavior, excludes only upstream `FAILURES`,
  and retains per-case commands, statuses, output, inventory, and hashes.
- Every top-level `tests/*.sh` except separately gated `tests/run.sh` is
  discovered dynamically during preflight, frozen into
  `metadata/regression-inventory.txt`, and run from that inventory. There is no
  hardcoded suite allowlist, so concurrent additions such as
  `input-robustness.sh` are included automatically.
- Each regression gets its own combined log. Artifact paths printed by the
  suite remain in that log. `TMPDIR` and `ARTIFACT_ROOT` point inside the
  per-suite receipt work area, `RUNTIME` is explicit, and diagnostics PTY
  checks are forced on with `DIAGNOSTICS_RUNTIME_CHECK=1`.
- `UPSTREAM_TEST_DIR` is accepted as an external clean checkout, passed
  unchanged to every discovered regression, and recorded by resolved path,
  commit, and tracked-file hashes. The outer checkout's uninitialized `test`
  submodule need not be changed.
- Major external inputs are hashed: upstream `ccomp`, `clightgen`,
  `compcert.ini`, `libcompcert.a`, `Clight.vo`, the tracked upstream test tree,
  staged installation artifacts, and any distribution records.
- Provisional performance gates cover `01_return42`, `44_sorts`, and `48_vm`.
  These are engineering criteria introduced here, not user-supplied policy and
  not blanket readiness evidence.

## Current evidence incorporated

- Candidate 2's source-aligned aggregate build passed 2,135 jobs. The later
  `full-build3.log` also passed 2,135 jobs with integrated debug, large-input,
  driver, and diagnostics changes.
- `full-build4.log` passed 2,135 jobs and the canonical five axiom gate before
  the lexer fix prompted by complete upstream coverage; it is not post-fix
  final acceptance evidence.
- `proof-boundary-candidate2.log` passed the canonical five theorem queries,
  each with exactly `[propext, Classical.choice, Quot.sound]`. The validator
  calls `tools/check-proof-boundary.sh`; it does not duplicate the theorem list
  or substitute the removed allocator result.
- The complete corpus passed all 84 programs: 46 assemblies were byte-identical
  and 38 had classified string-label/layout differences. All four formerly
  unexplained cases passed canonical and object-text review.
- The thirteen focused Candidate 2 suites passed, including the corrected
  printer probe, negative corpus, upstream comparison, and allocation tracing.
  The pinned external upstream suite passed all 12 selected cases.
- The generated-C suite passed 48 cross-GCC/ccomp functions. The latest mixed
  ABI receipt has 40 passes—12 controls and 28 required mixed-object checks—with
  zero required failures and eight retained GCC aggregate diagnostics that
  reproduce upstream's private aggregate ABI boundary.
- Focused installation validation passed relocation, reproducibility, conflict,
  safe-uninstall, and outside-tree execution checks. The later hardened receipt
  also passed after symlink and manifest fixes.
- VM compilation measured 0.58 seconds normally, 0.59 seconds profiled, and
  0.61 seconds traced after root graph materialization; all three assemblies
  matched after banner removal.
- The bounded input fix passed exact executable validation. The original
  256 KiB pointer literal improved from over 10 seconds to 2.32 seconds. The
  `static const unsigned char[]` fixture improved from over 30 seconds to 2.60
  seconds versus 1.86 seconds upstream after narrow/wide character-array input
  was materialized once. Both executables check all bytes, including NUL,
  quote, backslash, byte 255, and the final terminator; strict invalid UTF-8
  rejection remains tested. Parent reported a 585-job build including both
  binaries before the focused executable evidence.
- The debug root fix derives a structure bound and restores upstream empty
  range behavior. Its frozen full corpus passed 84/84; all 84 objects passed
  readelf validation, and the focused GDB source/scope/location checks passed.
- The immutable canonical root-fix exporter passed all 168 corpus emissions
  (84 sources in Clight and Csyntax modes). The focused exporter passed 12 real
  Coq checks and upstream-fragment comparisons. A later control-flow-only CLI
  fix closed early `-Werror` handling for `.c`, `.i`, and `.p`, including a
  real preprocessor error. The bounded emission receipt remains coverage and
  serializer evidence, not semantic validation of every generated module.

These are separate parent-retained runs, not one release receipt. They update
the blocker ledger honestly but do not authorize a readiness claim.

## Validation by this worker

No Lake build was run. Static and fail-closed checks completed:

- `bash -n tools/validate-release.sh` — passed.
- PyYAML loading of both workflow files — passed.
- `tools/check-proof-boundary.sh --scan-only` — passed over 157 local modules;
  the build and theorem query were intentionally not rerun.
- Engineering-mode preflight with deliberately missing external inputs failed
  closed, recorded `mode=engineering`, marked later gates blocked, and did not
  require `RELEASE_APPROVAL_DIR`.
- Successive receipts dynamically inventoried 20, then 21 top-level regression
  scripts as new coverage landed. After `tests/upstream-regression.sh` landed,
  a fresh fail-closed preflight automatically inventoried all 22 scripts,
  including upstream regression, export corpus, and input robustness, and its
  final SHA-256 receipt manifest verified successfully without a validator
  allowlist change.
- An isolated successful fake gate with a `tee` returning status 73 was recorded
  as `FAIL`, proving `run_gate` now checks every pipeline status rather than only
  the gate command.
- An unwritable-metadata fixture converted an initial zero status into a hashed
  `result=FAIL` receipt and nonzero exit. A separate forced manifest-generation
  failure rewrote `release-result.txt` to `FAIL` and exited nonzero instead of
  preserving a provisional green.
- `git diff --check` on all five owned paths — passed.

The aggregate build, theorem query, all regressions, installation probe, full
corpus, and provisional performance gates were not rerun by this worker in the
shared live tree. Parent integration must execute them together after all
blockers are fixed.

## Remaining engineering blockers

- Complete fixed-target upstream coverage for every upstream `TESTS`,
  `TESTS_COMP`, `TESTS_DIFF`, and `EXTRAS` entry is not yet green with
  Makefile/Runtests semantics. The completed immutable baseline selected 94
  cases: 93 passed, `floats.c` exceeded 180 seconds, and the sole explicit
  exclusion was upstream `FAILURES` member `funct1`. Runtime controls, NaN
  differential cases, every other `EXTRAS` case, and all source/compiler
  stability checks passed. GDB localized the failure to `Lexer.tokenizeLoop`
  recomputing the entire remaining-list length per token; the root fix and
  complete stable rerun remain required. The earlier 12-case sample is
  supporting evidence, not the production gate.

After that blocker closes, the independent readiness audit must close and a
final clean-commit validator invocation must pass every gate in one retained
receipt. Those requirements are enforced by the acceptance rule rather than an
`ENGINEERING-BLOCKER` line, allowing the first otherwise-green run to succeed.

The documented non-blocking scope boundaries remain explicit: GCC aggregate
interoperability under `-fstruct-passing` is incompatible in upstream too;
standalone input is strict UTF-8; response-file expansion has no global
resource budget; and input/output aliases can overwrite source data.

Active `pic_supported=false` handling and the omitted help sections are no
longer blockers: the focused driver build and CLI suite passed the loaded-config
behavior, warnings, non-PIC/PIC code generation, and restored help sections.
Diagnostics color is also closed at focused scope: the integrated suite passed
real pseudo-TTY color capability, `TERM=dumb`, pipe output, and
`-fno-diagnostics-color` suppression checks. The validator requires `script`
and forces `DIAGNOSTICS_RUNTIME_CHECK=1`, so this runtime coverage cannot become
an optional green.
