# Wave 134 — Release gates

Topic: `ReleaseGates`

## Final parent acceptance

The corrected validator passes all 11 engineering gates at clean commit
`7b3f15a5c94d213274b18f6a2fb82dd273d2074b`, with explicit process status 0.
The parent checks exact completion of all 28 discovered regression suites and
all 10,160 artifact hashes. The accepted receipt is
`/home/degen2/.local/share/lcc/receipts/wave134-7b3f15a-engineering`.
Its runner self-test passes 50/50; source-discovery, sort, missing-file,
stripper, and search failures are rejected by the proof-scanner self-test.
The earlier `9400e0b` skipped-suite receipt remains invalid. The sections below
are historical worker checkpoints, not the final acceptance status. Scope and
trust exclusions in `docs/production-readiness.md` still apply; no distribution
authorization is claimed.

## Scope and result

Added a fail-closed engineering-readiness contract for an x86-64 Linux LCC
candidate, with separate opt-in distribution authorization. This work does
**not** claim that LCC is production-ready. Code, coverage, and build-resource
blockers remain subject to the parent's current integration ledger. The
independent readiness audit and final clean all-gate run are
separate pending validation statuses, not self-referential machine-read
blockers.

Owned paths changed:

- `.github/workflows/lean_action_ci.yml`
- `.github/workflows/release-gates.yml`
- `tools/validate-release.sh`
- `tools/build.sh`
- `tests/build-selftest.sh`
- `tests/release-validator-selftest.sh`
- `tests/release-validator-selftest.py`
- `docs/production-readiness.md`
- `docs/progress/Wave134-ReleaseGates.md`

No Lean source, root import, or parent-owned status document was edited by this
worker. The resumed resource/fault-test phase adds the three test files above;
`docs/production-readiness.md` is now parent-owned and was not changed in that
phase.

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

## Bounded final-gate audit after checkpoint 814dbbdb

Resumed ownership for this audit was limited to `tools/validate-release.sh` and
this receipt. Repository edits began only after the parent confirmed checkpoint
`814dbbdb621a57c8c39d05c872c0fe79b49cc97a`. The parent's resolved-tool inventory,
runtime/installed-header inventory, configuration executable hashes, and checked
`hash_external_input` digest assignment are preserved.

Concrete fixes:

- `corpus_gate` records the complete pipeline status under `pipefail`, so a
  failing inner `tee` cannot pass merely because it already wrote the selected
  count to `metadata/corpus.log`.
- External manifest collection checks every Git query, fixed-file hash, header
  traversal/hash pipeline, tracked-file pipeline, and output write explicitly.
  Errors propagate even when the function is called as an `if` condition or an
  `||` operand, where Bash suppresses implicit `errexit` behavior.
- Tool inventory collection checks configuration reads and canonical path
  resolution before printing their results. Preflight checks each version
  command/pipeline, timestamp, path/Git query, corpus inventory, and regression
  discovery result. Discovery writes its checked inventory before `mapfile`,
  replacing process substitution that discarded the producer's failure.
- Version-output truncation uses consuming `sed` selections, preserving command
  failures without introducing `head`-induced SIGPIPE failures.
- Failed `gates.tsv` writes set the overall and last-gate statuses to failure.
  Result generation collects the timestamp and commit before writing a status;
  finalization retries a failed result write with the overall status set to
  failure.

Validation used only extracted shell functions and isolated fake inputs, tools,
and receipts under `/tmp/lcc-wave134-release-audit.NFxy0B`. No Lake build, compiler
corpus, theorem query, or full candidate validation was run by this worker.
The initial 22-case fault suite reproduced 18 false-green cases against the
checkpoint script. The final expanded suite passes **25/25** cases, including:

- successful corpus, manifest, preflight, and complete receipt controls;
- corpus command failure and a `tee` that writes the valid selection line before
  failing;
- conditional-call Git/hash/header traversal failures;
- failed version commands, partial regression discovery, corpus traversal,
  upstream Git metadata, tool path resolution, and configuration reads;
- `/dev/full` gate-summary writes and failed timestamp collection;
- corpus `tee` and summary-write failures carried through `run_gate` and
  `finalize`, producing nonzero exits and `result=FAIL` receipts whose artifact
  manifests verify successfully.

Reproduction command for the retained isolated regression harness:

```sh
python3 /tmp/lcc-wave134-release-audit.NFxy0B/fault-regressions.py \
  tools/validate-release.sh \
  /tmp/lcc-wave134-release-audit.NFxy0B/final-fixed
```

The harness, checkpoint script, per-case logs, JSON results, and receipt manifest
verification logs are retained in that scratch directory. `bash -n` and
`git diff --check` passed for the changed validator. These are fault-handling
regressions only. Parent-reported build 5 passed 2,135 jobs; parser performance
work and the final clean candidate receipt remain parent-owned pending work.

## Resource wrapper and persistent fault regressions

The parent expanded ownership to the build wrapper, its fake-Lake tests, the
baseline workflow, and persistent validator regressions. Changed paths in this
resumed phase are exactly:

- `tools/build.sh`
- `tools/validate-release.sh`
- `tests/build-selftest.sh`
- `tests/release-validator-selftest.sh`
- `tests/release-validator-selftest.py`
- `.github/workflows/lean_action_ci.yml`
- `docs/progress/Wave134-ReleaseGates.md`

`tools/build.sh` discovers the generated `LCC/Cparser/Parser_v_*.lean` import
graph, rejects missing dependencies, cycles, and unsupported generated headers,
and primes only dependency leaves, one synchronous Lake invocation at a time.
Nested and line comments and multi-line qualified imports are handled. There is
no filename-based aggregate exception: the current 77 files yield **73 leaves**
and exclude all four aggregators, including the three new safety aggregators.
After priming it builds `LCC lcc clightgen`, or forwards supplied Lake build
arguments without changing argument boundaries. Failed discovery or any failed
Lake invocation stops the build.

The wrapper owns `/tmp/lcc-wave134-build.lock` for discovery, all priming, and
the final build. `LCC_RELEASE_BUILD_LOCK` can select the shared lock and `LAKE`
selects the executable; callers must not add an outer flock on that same lock.
`LEAN_NUM_THREADS` defaults to **2** and must be a positive decimal integer.
`LCC_BUILD_MEMORY_KIB` defaults to **41943040 (40 GiB)**, also a positive decimal
integer. It sets an inherited per-process **virtual-address-space** soft limit,
never raises a stricter inherited limit, and is not an RSS or aggregate host
memory cap. No kernel/proof settings, dependency artifacts, or cache validation
rules are bypassed. The validator records the leaf inventory immediately in
`metadata/parser-validator-inventory.txt`; its build log records effective
threads and virtual-memory limit, and its provenance inventory records the
configured values. Baseline CI now uses the same wrapper after isolated tests.
Automatic push/PR jobs retain the existing hosted runner: insufficient memory
must not be addressed by routing untrusted pull requests onto a self-hosted
machine. The explicitly dispatched release gate already uses its dedicated
release host. Hosted source-build capacity is not claimed sufficient.

Parent-reported resource evidence supersedes the earlier small-probe figures:
the monolithic `goto_past_state` failed the 40 GiB AS cap after **449 seconds**,
with approximately **26.5 GiB peak RSS**. All **16** new `goto_past_state`
chunks subsequently passed, with a maximum **3,307,204 KiB RSS**. However,
existing `is_non_terminal_closed_0` took **89.41 seconds** and reached
**15,779,564 KiB RSS** (approximately **15.05 GiB**). Source builds therefore
already require more than 15 GiB for one Lean process, plus host and supporting
process overhead; these observations do not establish 16 GiB host support or
an upper bound for the remaining validators. The parent is running this build
on the 62 GiB host, with NTC chunk 1 and the remaining work still pending at
this update. The 73-leaf serial kernel build and subsequent full root build,
logged in
`/tmp/lcc-wave134/parser-validators-chunked-build.log`, remain the relevant
pending aggregate validation. This worker ran no actual Lake build.

`tests/build-selftest.sh` copies the actual generated sources into an isolated
fixture, invokes only fake Lake under private lock paths, and checks exact
73-leaf coverage and order, excluded aggregators, default/forwarded arguments,
thread settings, default/explicit/stricter-inherited memory limits, stop-on-first
failure, new chunk/aggregate discovery, malformed/missing/cyclic dependencies,
lock ownership, contention, and release. The latest passing artifacts are
`/tmp/lcc-build-selftest.tLDCAA`.

The earlier 25 isolated receipt faults are now reproducible repository tests,
not just scratch scripts. `tests/release-validator-selftest.sh` invokes the
Python helper against the current validator and wrapper, retains every log and
receipt under `ARTIFACT_ROOT` (falling back to `TMPDIR`), hashes its inputs and
artifacts, and checks input stability. It neither invokes the real compiler nor
the real Lake executable. The expanded suite passes **42/42** checks, including
wrapper integration, invalid resource limits, final receipt/hash failures,
provenance/integrity query failures, and hostile suite-environment overrides.
The latest receipt is `/tmp/lcc-release-validator-selftest.KXG1EL`.

Four further false-green paths were reproduced and fixed: failed Git status
queries in provenance and final integrity, failed gate-clock collection, and
failed distribution-record traversal during final receipt collection. Receipt
tests also check outer and inner tee failures, actual `/dev/full` summary-write
failure, failed source collection, and a failed first artifact-manifest rename;
the recovered failure receipts must say `FAIL`, exit nonzero, and have a valid
artifact manifest. These are fault-injection checks, not compiler correctness
or production-readiness evidence.

The suite environment is now part of the acceptance policy rather than an
ambient waiver mechanism. Corpus and smoke pin `TEST_DIR` to this checkout's
`tests/c`, `EXPECTED_CASES` to its actual count, compile timeout to 180 seconds,
kill grace to 5 seconds, and both runtime-directory variables to the selected
runtime. Smoke clears inherited `RUNTIMEOUT`, preserving suite defaults (30
seconds for upstream regression/ABI, 90 for upstream smoke, 120 for debug
corpus); the separately gated corpus uses 120 seconds. Negative checks use
15s/2s, interpreter checks 30s, and generated C checks 180s/20s/5s with fixed
seed `0x134056c0decafe` and the suite's fixed 48 cases. Generated compiler-hash
checks use the immediate post-build candidate manifest. Optional artifact
directory overrides are cleared so retained outputs stay beneath the per-suite
`TMPDIR`/`ARTIFACT_ROOT` receipt paths.

Smoke/corpus clear optional `CC`, `GCC`, `GDB`, `READELF`, and `OBJDUMP`
overrides; resolved default executables are required and hashed along with the
existing tool inventory. The documented optional `COQC` executable selector is
resolved and hashed at preflight and in external integrity snapshots; an invalid
selector fails closed. Upstream export configuration is pinned to the selected
configuration. The adversarial regressions verify that caller-supplied corpus,
timeout, seed, runtime, tool, artifact, and diagnostics-disable values do not
replace these criteria.

## Parent follow-up: stdin isolation and exact completion

The first integrated `9400e0b` receipt is invalid: only 8/28 smoke suites ran
although the gate reported PASS. The diagnostics PTY subprocess inherited and
consumed the runner's inventory stdin. The inventory is now read completely
into an array before execution; each child reads `/dev/null`, not the list.
Only successful suites with nonempty logs enter `regression-completed.txt`,
which must exactly match `regression-inventory.txt` before the gate passes.
Empty, blank, and missing inventories fail closed.

The reproducible runner self-test passes 50/50, including the stdin-draining
child and an independently checked subsequent suite, empty/blank/missing
inventories, a silent child, a failing child, completion-ledger mutation, and
a Coq-selector control that must not hide an unrelated preflight failure.
The old validator fails these new controls. Positive artifacts are retained at
`/tmp/lcc-release-validator-selftest.5xToof`; the original combined receipt is
preserved with a sibling invalidation notice. A fresh clean-commit complete
run, not the invalid printed PASS, is required for engineering acceptance.

Reproduce the isolated checks without building Lean:

```sh
bash tests/build-selftest.sh
bash tests/release-validator-selftest.sh
```

Both commands passed, as did Bash syntax checks on all four changed shell
scripts, Python syntax compilation, YAML parsing plus workflow wiring checks,
and `git diff --check`. The final clean-commit all-gate receipt, supported-host
resource envelope, and broader compiler acceptance remain parent-owned pending
work. No production-readiness claim or public-release authorization is made.
