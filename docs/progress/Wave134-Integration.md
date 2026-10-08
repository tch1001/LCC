# Wave 134 — Integration and release-readiness receipt

Date: 2026-10-08 (Asia/Singapore).

Status: scoped x86-64 Linux engineering acceptance complete. The historical
checkpoints below retain their original pending states; this receipt supersedes
them, except the first combined run remains explicitly invalid.

## Accepted engineering candidate

Commit: `7b3f15a5c94d213274b18f6a2fb82dd273d2074b` (clean throughout validation).
Completed: `2026-10-08T03:08:09Z`. Validator process exit status: **0**.

Receipt directory:
`/home/degen2/.local/share/lcc/receipts/wave134-7b3f15a-engineering`.
The adjacent `.exit-status.txt` and `.verification.txt` files retain the
parent's independently captured process status and acceptance checks.
`artifacts.sha256` contains **10,160** entries, all independently verified;
its digest is
`f062beaf68939c5ba0b75ac5d86e0178ec2f00e1e1d820ccf25fd4e1e70cb864`.

All **11/11** engineering gates pass. Exact discovered/completed inventories
match for **28/28** regression scripts, each with a nonempty retained log.
The same invocation establishes:

- the 73-leaf certificate schedule and **2,233-job** full build;
- **157** scanned local proof modules and all five principal axiom sets exactly
  `[propext, Classical.choice, Quot.sound]`;
- **84/84** corpus runs, with 46 identical assemblies and 38 reviewed
  string-label differences, zero unexplained differences;
- **94/94** pinned upstream cases, 70 executable and 24 assembly-only, with
  only upstream-declared `funct1` excluded, plus twelve upstream smoke programs;
- **84/84** debug cases, **168/168** canonical exports, **12** real Coq checks,
  and **48** deterministic generated-C functions across GCC, ccomp, and LCC;
- **40** ABI passes, zero required failures, and eight retained GCC aggregate
  diagnostic failures that reproduce upstream's unsupported convention;
- parser scaling in **4.444 s**, near-EOF rejection in **0.760 s**, and
  provisional return/sort/VM compilation timings of **0.18/0.26/0.36 s**;
- installation, relocation, package, negative-allocation, CLI, interpreter,
  diagnostics, lexer, printer, input-robustness, generator, and fault tests;
- unchanged HEAD, worktree, tracked source, external inputs, and candidate
  binaries from their frozen snapshots through final integrity checking.

The independent installation is
`/home/degen2/.local/share/lcc/candidates/wave134-9400e0b`.
Its name reflects the staging checkpoint; byte identity with the accepted
candidate is explicitly checked by the installation gate. `bin/lcc` and
`bin/clightgen` work outside both source trees, with configuration/runtime
auto-discovery. Compiler hashes are the cursor hashes recorded below.

Exactly nineteen unique workers used explicit `gpt-5.6-sol`; all are closed.
Only original workers were resumed for follow-ups. No source timeout was
relaxed, proof checker bypassed, cached certificate substituted, or custom axiom
introduced. Distribution mode, signing, and public release were not requested
or performed. Acceptance is limited to the recorded x86-64 Linux standard-ABI
environment and the exclusions in `docs/production-readiness.md`.

Documentation-only successor commits record this immutable accepted candidate;
they are not silently substituted for its source commit. Re-run every gate
for a changed candidate or environment. The ordinary regression inventory must
continue to be discovered rather than frozen at this receipt's count of 28.

## Rejected first combined receipt

The `9400e0b` engineering run printed PASS for all 11 gates, but independent
post-run verification found only 8 of the 28 discovered regression logs.
`diagnostics-smoke.sh` uses a PTY subprocess that drained the shared stdin
holding the runner's remaining inventory. The old while-read loop therefore
ended without executing later suites. This is a harness false green, not
evidence that the missing suites passed. The original receipt is preserved at
`/home/degen2/.local/share/lcc/receipts/wave134-9400e0b-engineering`, with a
sibling `.INVALID.txt` notice. It is not an accepted engineering candidate.

The runner now loads the complete inventory before launching children, gives
each child `/dev/null` stdin, and appends a completion record only after a
successful process and nonempty log. Exact inventory/completion comparison is
mandatory. The expanded self-test passes 50/50 controls, including a draining
child followed by an independently checked second suite, empty/blank/missing
inventory, quiet/failed children, and a tampered completion ledger. The old
validator fails the new tests. No compiler or theorem change is involved.
Next: commit the fix and rerun all gates with an explicitly captured shell
status, then independently verify all 28 logs and the receipt manifest.

The original ReleaseGates Sol worker's follow-up review also found an unchecked
process-substitution producer in proof import discovery. A failing `sed`
reproduces an old false PASS after scanning only two roots. The scanner now
explicitly checks discovery and inventory-sorting status and rejects missing
local sources. Five negative controls plus the successful full scan pass at
`/tmp/lcc-proof-boundary-selftest.JTY2ep`; the repeated five canonical theorem
axiom sets remain exactly standard. The selector-success self-test no longer
masks a failed preflight with a later successful grep, and has a negative
control for that path. The latest runner receipt is
`/tmp/lcc-release-validator-selftest.5xToof`; the 2,233-job root rebuild passes
in `validator-stdin-checkpoint-build.log`. All original workers are closed.

## Validated cursor candidate

`parser-validators-chunked-build.log` now passes all 73 individual generated
certificate checks, the three reconstructed safety-validator theorems, every
explicitly changed module, and the full **2,233-job** root/executable build.
The peak observed leaf RSS is 23,269,052 KiB for `is_terminal_shift`. The parent
retains the 40 GiB per-process virtual-memory cap and two Lean threads; no
cached certificates were substituted. The repeated principal axiom gate and
parser-error/lexer smoke suites pass.

Immutable binaries at `/tmp/lcc-wave134/cursor-candidate.G4MTYt/`:

```text
lcc        7c3a1d70aa460976380d917439884a12cd17f1e566c3b2b4507213cb8f182632
clightgen  4add4472b886be47dd4eb65d440053bc9e17c9bce6d84fe013c2a38ca91548b5
```

The unchanged upstream `floats.c`, previously exceeding 180 seconds, now
compiles/links with all upstream dumps and `-fall` in **5.29 seconds**, using
154,680 KiB peak RSS. Its executable stdout and status match the reference.
The generated 100,132-token/1,000-function fixture compiles in **4.571 seconds**,
matches the independent unsigned-arithmetic oracle and status 88, and rejects
the mapped near-EOF malformed initializer in **0.757 seconds**. Both checks
preserve compiler/source provenance. The complete upstream rerun then passes
**94/94** with 188 successful compiler invocations, 70 exact executable cases,
and 24 assembly-only cases. `funct1` is the sole upstream-declared exclusion.
The parent independently checks all result rows and the 3,902-file aggregate
manifest at `/tmp/lcc-wave134/upstream-regression-cursor.CdEvtB/`.
Only the final clean-commit candidate validator remains pending.

## Cursor integration and rebuild resources

The original ProofAudit worker replaces nested stream-tail functions with a
computable quotient of `(source, offset)` cursors, identified by their exposed
token stream. `Buffer.ext`, the cons/tail laws, and the function-stream bridge
are proved; the parser's step and parsing loop remain unchanged. Parent adapts
array-backed input construction and prevents closure chains in diagnostic
replay too. This is not yet an executable-validation receipt.

The unrestricted dependency rebuild in `buffer-cursor-lcc-build.log` launched
many large generated validator proofs together, exhausted the 62 GiB host and
swap, and produced exit-137 failures. Parent stopped that exact owned build
tree; the host recovered. No cached artifacts were replaced and no proof
checking was bypassed. The isolated retry of `Parser_v_is_goto_head_symbs`
passes in 36 seconds (44.57 seconds including Lake), peak RSS 10,647,000 KiB,
with `LEAN_NUM_THREADS=2`. `parser-validators-serial-build.log` records the
subsequent one-module-at-a-time rebuild followed by the full root build.
The build wrapper and CI/release gates are being adapted to use this resource
bound rather than relying on an already-warm generated-proof cache.

The serial retry then found an individual proof-size blocker:
`Parser_v_is_goto_past_state` failed after 449.97 seconds with `std::bad_alloc`
under the parent's 40 GiB virtual-memory cap, peak RSS 26,545,132 KiB. The host
remained responsive. Parent now changes the generator to split each of the
three large safety predicates (`goto_past_state`, `shift_past_state`,
`reduce_ok`) into 16 state-range certificates. The resumed original ProofAudit
worker supplies a generic proved coverage bridge in `Validator_safe_split`.
The original validator predicates and aggregate theorem statements remain the
acceptance condition. Regeneration confirms every other existing parser
output is byte-identical; no automaton table or semantic action changes.
These new certificates have not yet completed their source-aligned build.

The first revised safety family now passes all 16 goto-past-state certificates;
the largest observed chunk uses 3,307,204 KiB RSS. The first existing
nonterminal-closure chunk also passes, in 89.41 seconds at 15,779,564 KiB RSS.
Those measurements justify serial scheduling; they do not yet establish the
complete proof rebuild or an executable candidate. The generator round-trip
test regenerates all 87 modules from the pinned upstream parser and compares
them byte-for-byte, including the 48 new safety chunks.

## Frontend and readiness checkpoint

`full-build5.log` passes all 2,135 jobs, including explicit Lexer, Preparser,
Parse, and PipelineTest targets. The repeated canonical proof gate
(`proof-boundary-build5-retry.log`) retains exactly the standard three axioms
for all five principal results. An initial parent command accidentally nested
the script's own build lock and was stopped; the retry uses the script's lock
correctly and is the completed receipt.

The scanner self-test and invalid-allocation-oracle regression pass. Lexer
smoke covers a 12,000-line invalid-input replay with bounded controlled failure.
No blanket large-translation-unit claim is made: the upstream floating case
still exceeds 180 seconds. After the lexer, pre-parser, and array-lookup fixes,
`gdb-array-compressed.log` finds 13,871 nested stream applications above
`Interpreter.step` at eight seconds. Eliminating that chain while preserving
the verified parser's result is the immediate remaining implementation task.

The default fail-closed engineering validator, complete upstream runner,
negative allocation test, and source-scanner failure self-test are now checked
in. Its complete clean-commit acceptance run has not yet passed. The optional
distribution authorization mode has not been requested or exercised.

## Integrated candidate 2

### Later focused fixes, not yet a release candidate

The next integration root build passes 2,135 jobs (`full-build3.log`). Both
large-input quadratic paths are fixed: the 256 KiB array and pointer literal
compile/run with exact byte checks in 2.45/2.35 seconds. Loaded PIC settings
and help coverage pass custom-configuration regressions. Diagnostics color
passes real PTY and redirected-stderr tests, including explicit disabling.
Debug scope traversal uses a structural bound and missing ranges follow the
upstream empty-range behavior; the complete debug corpus is now 84/84, with
readelf accepting all objects and focused GDB checks passing.

Export canonical replay fixes and the complete upstream regression runner
are implemented. The nineteen-worker pool reuses the original Corpus and
ProofAudit workers for expanded regression and proof-preserving parser work;
no additional unique workers or alternate models are introduced. Final
clean-source gate validation has not yet run. Later focused receipts do not
retroactively change the immutable candidate2 hashes or historical failures.

### Candidate 2 baseline receipt

The later full build also passes after canonical export integration:
`full-build4.log` reports 2,135 jobs and `proof-boundary-final-source.log`
reports the same five standard axiom sets. The export replay now preserves
canonicalized unit-local literal caches and metadata through a shared C2C
conversion body, retaining strict canonical validation. All 168 canonical
corpus emissions pass; twelve representative modules pass Coq checking.
The final focused CLI fix rejects accumulated command-line errors before
clearing diagnostic messages for `.c`, `.i`, and `.p` inputs. Its clightgen
SHA-256 is `0c16d59d9bc7b7e8c358b56384fbf03501d53c8345e2b391ea0f7daa0c12c55d`.

The complete pinned upstream regression run selects all 94 fixed-target
`TESTS`, `TESTS_COMP`, `TESTS_DIFF`, and `EXTRAS` cases, excluding only upstream's
explicit `funct1` known failure. The immutable exploratory run passes 93/94;
only `floats.c` compilation times out at 180 seconds. The lexer suffix scans
are now fixed: the standalone 118,914-token scan takes 2.175 seconds. Parent
also fixed `Preparser.next` retaining the old output array across every push:
computing its old size before the push removes prefix copying, confirmed in
generated C. The combined snapshot still times out; deeper GDB traces now show
over 2,000 nested `lean_apply_1` calls in the parser stream path. Array-backed
token lookup has a semantic equality proof, while the original ProofAudit
worker is implementing an equivalent cursor-based verified parsing loop.
The runner preserves exact
upstream fixture selection and `Runtest` comparisons; it neither normalizes
floating output nor silently omits failures. Artifacts are under
`/tmp/lcc-wave134/upstream-regression-explore.iGfi3s/`.

The proof-source scanner now explicitly requires `perl` and `rg`; missing or
failing scan tools cannot look like a clean scan. The new self-test checks
failed stripping and search errors as well as successful scanning. Independent
review found no allocation-checker bypass; a deliberately invalid allocation
oracle is rejected in both pure and effectful/profiled routes. Executable
`#guard` checks are explicitly distinguished from kernel proof witnesses.

The source-aligned full build passes **2,135 jobs**. The five principal
theorem queries in `tests/ProofBoundary.lean` report exactly
`[propext, Classical.choice, Quot.sound]`. No proof escapes were introduced.
The new profiler is root-imported; changed modules are built explicitly.

Immutable tested binaries are preserved in `/tmp/lcc-wave134/candidate2/`:

```text
lcc        d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8
clightgen  3b4f219afd0c0684f1e4a5a8db8c7b7d3f164c11b70a0f73fe7fae2653a3205d
```

The complete **84-case** corpus now matches upstream stdout and exit status,
including `48_vm`. There are 46 byte-identical assemblies and 38 constrained
string-label differences. The full harness is now green. Independent
string-block review passes for the four previously unexplained cases,
preserving instruction order and checking object text. Whole-file sorting
is removed: arbitrary instruction reordering is not accepted as equivalence.

All **12 additional pinned upstream regressions/benchmarks** pass against
both CompCert and their checked-in expected stdout. The upstream test revision
is `3cee71da48df9585167d151076371ef3835bb82c`, cloned under
`/tmp/lcc-wave134/upstream-small-tests/` because the outer checkout's `test`
submodule is uninitialized. The first attempt without `UPSTREAM_TEST_DIR`
failed closed; the subsequent complete run used that explicit path.

All thirteen focused candidate suites pass: allocator tracing and
reservations, timings, interpreter, driver, pipeline, debug, export, lexer,
parser errors, diagnostics, negative C, installation, and printers. The printer
smoke failure was an invalid namespace in the test probe; correcting the
probe makes both exact output and actual C syntax checks pass.
The expanded GNU debug check actually stops GDB at a source line and reads
the expected named parameter and optimized nested locals. Four export modes
pass real Coq typechecking. Installation tests exercise relocation,
reproducible archives, conflicts and safe uninstall.

Broader follow-up coverage finds real remaining blockers: the full `-g`
corpus passes 81/84, with local-scope traversal/range failures in queens,
mandelbrot and sorts; default canonical clightgen replay rejects several
representative inputs; loaded `pic_supported=false` is ignored; and a
256 KiB string literal reveals quadratic assembly rendering. These fixes
are in progress, not waived. The diagnostics color gap and final clean
engineering gate run remain pending too.

The deterministic generated-C suite compares 48 functions across two
translation units against GCC, CompCert and a Python semantic oracle.
Mixed-object tests pass scalar/variadic GCC interoperability and aggregate
LCC/CompCert interoperability. GCC aggregate interoperability under
`-fstruct-passing` fails in upstream CompCert too; retained diagnostic cases
make this inherited ABI boundary explicit, not a claimed supported feature.
The standalone driver deliberately rejects non-UTF-8 input with status 2;
upstream byte-preserving acceptance is not claimed.

### Allocator root cause and measured fix

Generated native C exposed repeated computation hidden by a function-valued
return: `find_coloring*` was uncurried through the final variable argument.
The allocation rounds captured a partial application, so every location
lookup reconstructed and recolored the interference graph. Spill-cost
materialization and explicit `coloring_graph_with_costs`/`coloring_graph`
data results now force that work once per round. Lookup closures capture
the completed graph. The same change applies to configured and traced paths.
The verified allocation checker remains mandatory and unchanged.

The pre-wave VM compiler exceeded 180 seconds. Candidate 1, with the first
integration and spill-cost table changes, took 9.33 seconds normally and
3.4 seconds inside the subdivided profiled allocator. Candidate 2 takes
**0.58 seconds normally, 0.59 seconds profiled, and 0.61 seconds traced**;
all three assemblies agree after removing only the command-line banner.
The profile attributes main's costs/interference/coloring/LTL phases to
1/2/2/1 milliseconds, with spill detection below one millisecond.
Heap splay insertion/deletion and interval pruning have separate proofs and
tests; these static improvements are not misrepresented as the measured
function-valued allocation root cause.

Other integrated handoffs include per-unit pragma reservations in both
compiler paths, single-run `.alloctrace` output, explicit custom-attribute
registries through elaboration/checking/C2C, full interpreter trace level 2,
distinct bounded-format-read exhaustion, debug source-copy inputs, CLI error
parity, and frontend/assembly/whole-plan CPU timers. Enabled allocation trace
and the IO timed pipeline do not have universal pure-pipeline equivalence
theorems; their returned candidates still pass the verified checker.

Logs: `full-build2.log`, `proof-boundary-candidate2.log`,
`corpus-candidate2.log`, `upstream-candidate2-validated.log`,
`*-candidate2.log`, `vm-*-candidate2.err`, and
`assembly-review-candidate2/` under `/tmp/lcc-wave134/`.

The user requested nineteen additional GPT-5.6 agents and continuation until
a production-ready CompCert replacement exists. Nineteen managed workers were
launched explicitly as GPT-5.6 Sol, with high reasoning. No Astra worker was
launched. Starting checkpoint: `1be3c00be5ede79afb86b04bc338f11b2e6db475`;
the nested Lean repository was clean.

## Worker receipt

| Assignment | Agent ID | Model |
|---|---|---|
| Heap | `01a117d2-2972-7d50-a87c-9203d4ac7787` | `gpt-5.6-sol` |
| IntervalSets | `01a117d2-2a05-70d3-9cdc-6c4a3b8990d4` | `gpt-5.6-sol` |
| Pragmas | `01a117d2-2a90-7db0-a841-ed3845ebf30b` | `gpt-5.6-sol` |
| Attributes | `01a117d2-2af7-7de1-ac63-52712b3ab6ef` | `gpt-5.6-sol` |
| DriverOptions | `01a117d2-2b61-7db0-a0a2-502650db5bb0` | `gpt-5.6-sol` |
| InterpreterTrace | `01a117d2-2bd1-7501-931f-c6e4254e8639` | `gpt-5.6-sol` |
| InterpreterRuntime | `01a117d2-2c55-78c0-ab98-1547ec89c9e1` | `gpt-5.6-sol` |
| Debug | `01a117d2-2cef-74b1-85a0-582045bbcedf` | `gpt-5.6-sol` |
| Export | `01a117d2-2df0-7131-bbfa-1ee640341408` | `gpt-5.6-sol` |
| Harness | `01a117d2-2eea-7190-bdc9-14751ae1fc37` | `gpt-5.6-sol` |
| Corpus | `01a117d2-3043-7402-b5fb-c8ad3631e3fc` | `gpt-5.6-sol` |
| Packaging | `01a117d2-3100-7a43-b42f-470057236d8b` | `gpt-5.6-sol` |
| ReleaseGates | `01a117d2-3145-7f90-80c9-350a91e15500` | `gpt-5.6-sol` |
| AllocationTrace | `01a117d2-318b-75d2-ae81-cda94a9b9607` | `gpt-5.6-sol` |
| Diagnostics | `01a117d2-31cc-72b1-81cc-4545b681b88b` | `gpt-5.6-sol` |
| Printers | `01a117d2-3210-76a2-83ca-7fe0521992d5` | `gpt-5.6-sol` |
| Lexer | `01a117d2-325a-71f1-8358-0f31396d9abb` | `gpt-5.6-sol` |
| ParserErrors | `01a117d2-3340-7bf3-bd38-2fedbdcd9247` | `gpt-5.6-sol` |
| ProofAudit | `01a117d2-33de-7e13-996f-51b83c1789c5` | `gpt-5.6-sol` |

## Scope and acceptance

The immediate release target is little-endian x86-64 Linux, standard ABI.
Other CompCert architectures are not implemented by this fixed-target build.
The production acceptance matrix and fail-closed release script are being
developed separately; neither a successful build nor a small passing corpus
alone is sufficient evidence of production readiness.

The verified core ends at pre-expansion Asm. Preprocessing, elaboration,
executable glue, assembly expansion/text emission and host assembler/linker
remain explicit trust boundaries, as described in prior receipts.

## Critical path

The Wave133 VM timeout was localized to the allocation oracle for inlined
`main`, before its validator. Parent adds explicit IO profiling around
splitting, typing, XTL conversion, liveness, dead-code removal, interference
construction, coloring and spill rounds. The returned allocation still
passes the existing verified `Allocation.check_function`; there is no
checker bypass or increased acceptance timeout.

Builds are serialized using `/tmp/lcc-wave134-build.lock`. Logs and probes
are under `/tmp/lcc-wave134/`. Initial aggregate profiling build encountered
the heap worker's in-progress proof failures; this is not a green checkpoint.
