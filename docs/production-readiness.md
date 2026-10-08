# Production readiness and distribution authorization

This document defines engineering acceptance for using LCC as an x86-64 Linux
replacement for the matching CompCert compiler. It separately defines an
optional public-distribution authorization layer. A build or selected smoke
tests are not production-readiness evidence.

Candidate **`7b3f15a5c94d213274b18f6a2fb82dd273d2074b` passes engineering
acceptance for the bounded x86-64 Linux standard-ABI scope below**. All 11
gates pass in one clean-commit `tools/validate-release.sh` invocation, with
process status 0 and exact completion of all 28 discovered regression suites.
The accepted receipt is
`/home/degen2/.local/share/lcc/receipts/wave134-7b3f15a-engineering`, completed
at `2026-10-08T03:08:09Z`. Parent verification checks all 10,160 artifact hashes;
the manifest digest is
`f062beaf68939c5ba0b75ac5d86e0178ec2f00e1e1d820ccf25fd4e1e70cb864`.
This is not blanket platform/ABI compatibility, a wholly verified native
toolchain, or public-distribution authorization. Documentation-only successor
commits record, rather than change, the validated candidate's identity.

The first integrated receipt at `9400e0b` is rejected: its printed PASS covered
only 8 of 28 smoke suites because a terminal test consumed the runner's shared
inventory stdin. The original receipt remains unmodified with an adjacent
invalidation notice. The corrected runner freezes the list in memory, gives
children closed input, and requires a byte-exact successful-completion ledger.
All 50 runner fault/control tests and the fresh combined acceptance run pass.
Proof-source import discovery, sorting, and missing-local-file errors also
fail closed, with reproducible fault tests and a repeated canonical axiom run.

## Engineering acceptance rule

A technical candidate is accepted only when one default invocation of
`tools/validate-release.sh` reports `PASS` for every engineering gate against
one clean commit. Engineering gates cannot be skipped or waived. The receipt,
input hashes, source hashes, logs, installed artifacts, and upstream comparator
must all identify that commit. A tag, signature, legal decision, or public
authorization is not required for ordinary local candidate validation.

The ordinary `Build and baseline checks` workflow is a development signal. The
manual `Candidate acceptance gates` workflow runs the complete validator on a
dedicated `lcc-release` x86-64 Linux runner and uploads its receipt even when a
gate fails. It defaults to engineering mode.

The candidate runner must be exclusive to the validation job. It must not share
a live `.lake` output tree with concurrent development builds or replace cached
dependency artifacts with files from another source snapshot. Snapshot checks,
if ever needed, use a wholly separate checkout and output tree and are labelled
as snapshot evidence rather than candidate validation.

## Acceptance matrix

The last column records evidence from the single accepted receipt above.
Historical separate runs are supporting evidence, not substitutes for this
combined validation.

| Gate | Mandatory acceptance criterion | Automated evidence | Current verified evidence |
|---|---|---|---|
| Provenance | Clean index/worktree at a concrete commit; all tracked source bytes hashed. | `provenance`, `source-files.sha256` | PASS at `7b3f15a`; HEAD, index/worktree and tracked bytes remain unchanged through final integrity. |
| Build | Pinned toolchain builds `LCC`, `lcc`, and `clightgen` from the candidate commit. | `tools/build.sh` serializes generated leaf certificates before the root build. | PASS: all 73 leaf certificate targets and the 2,233-job root/executable build, with two threads and a 40 GiB per-process virtual-memory limit. The source-aligned cold proof rebuild is retained separately. |
| Proof-source hygiene | The local Lean import closure discovered from `LCC.Driver.Complements` and `LCC.Driver.CompilerTrace` contains none of the forbidden tokens scanned by the canonical tool: proof placeholders, custom axiom/opaque declarations, unsafe or partial declarations, native decision escapes, `implemented_by`, or `extern`. The tool also rejects its explicit list of runtime/executable modules if imported into that closure. | `tools/check-proof-boundary.sh` source scan | PASS: 157 local modules. Discovery/sorting/missing-file/stripper/search fault checks also pass. This does not cover unscanned dependencies or every toolchain code-generation override. |
| Principal theorem axioms | The canonical five results—compiler correctness, separate compilation, behavior preservation, behavior refinement, and `CompilerTrace` outcome equivalence—depend on exactly `propext`, `Classical.choice`, and `Quot.sound`. | `tools/check-proof-boundary.sh` running `tests/ProofBoundary.lean` | PASS: all five canonical results have exactly the standard three axioms. Parser cursor and state-range bridges additionally have separate kernel-checked receipts. No allocator-trace theorem is substituted. |
| Complete corpus | Every checked-in corpus source is selected without filters; the corpus never shrinks below 84 cases and numeric prefixes remain contiguous; both compilers finish within the limits; LCC matches exit status and stdout; every assembly difference has a reviewed classification and evidence. | Full `tests/run.sh` log, inventory, and assembly-review regression | PASS: 84/84 unique complete cases; 46 byte-identical assemblies and 38 constrained string-label/layout differences, zero unexplained. The assembly-review suite also passes. |
| Export corpus | Default canonical `clightgen` emits both Clight and Csyntax for every corpus source with its declared flags, within 90 seconds per emission, without source or compiler mutation. Focused generated modules receive real Coq checking. | `export-corpus.sh` inventory/results/hashes plus `export-smoke.sh` Coq logs | PASS: 168 canonical emissions, 84 sources in both modes; twelve real Coq checks and upstream-fragment comparisons. This is serializer/coverage evidence, not a semantic proof or Coq typecheck of all 168 files. |
| Smoke and regressions | Every dynamically discovered top-level `tests/*.sh` regression except separately gated `tests/run.sh` passes. Missing tools and required external inputs fail closed; no suite is omitted by a fixed allowlist. Production upstream coverage includes every fixed-target case named by upstream `TESTS`, `TESTS_COMP`, `TESTS_DIFF`, and `EXTRAS`, preserving Makefile/Runtests semantics and excluding only upstream `FAILURES`. | Frozen inventory, exact completion ledger, and one nonempty log per suite | PASS: all 28 discovered suites; 94/94 upstream cases (70 executable, 24 assembly-only, only `funct1` excluded), twelve additional upstream smoke programs, 84/84 debug cases, 48 deterministic generated-C functions, and the 100,132-token scaling test. All 188 upstream compiler invocations and stability checks pass. |
| Installation | An independently staged prefix contains byte-identical candidate binaries, auto-discovered configuration at `share/compcert.ini`, runtime library, and headers; `lcc` compiles/links/runs outside both source trees and `clightgen` emits nonempty output. | `installation` log and installed-input hashes | PASS at `~/.local/share/lcc/candidates/wave134-9400e0b`; byte identity is checked despite the staging-checkpoint directory name. Relocation, reproducibility, conflicts, safe uninstall and outside-tree probes pass. |
| Platform and ABI | Runner and output are little-endian ELF64 x86-64 Linux with 64-bit pointers and the standard/System V ABI; incompatible target configuration is rejected; supported mixed-object directions pass. | Host/config assertions, driver and ABI regressions, `readelf` | PASS: 40 ABI passes (12 same-compiler controls plus 28 required mixed-object checks), zero required failures. Eight retained GCC aggregate diagnostics reproduce upstream's incompatible private aggregate convention and are an explicit exclusion, not passes. |
| Unsupported features | No engineering blocker remains. Supported and excluded behavior is explicit and tested; advertised supported options are effective or fail clearly rather than being silently ignored. | Blocker ledger and regression suites | PASS: the ledger is empty within the explicit scope. Floating/scaling, PIC/help, diagnostics-color, debug, large-input and `clightgen` CLI regressions all pass in the combined run. |
| Performance | Under the provisional engineering criteria, `01_return42`, `44_sorts`, and `48_vm` each compile to assembly in at most 30 seconds and at no more than 20x upstream time, using a 0.1-second reference floor and 180-second hard timeout. | Raw GNU `time` files and `performance.tsv` | PASS: 0.18/0.26/0.36 seconds, normalized ratios 1.8/2.6/3.6. Separate scaling evidence in the same run is 4.444 seconds for 100,132 tokens and 0.760 seconds for near-EOF rejection. |
| Trust boundary | Candidate documentation accurately states what is kernel-checked and what remains unverified. | Theorem/axiom receipt and this document | The boundary is documented; timed/profiled/trace-rendered executable paths remain outside the whole-pipeline theorem. |
| Receipt integrity | One validator owns the run-wide lock. HEAD, index/worktree, tracked source hashes, major external input hashes, upstream-test checkout, and the immediately post-build `lcc`/`clightgen` hashes remain unchanged through the final gate. Logs and manifests are retained on success and failure. | `integrity` gate, `gates.tsv`, per-suite logs, before/after SHA-256 manifests | PASS: frozen snapshots match; parent independently checks all 11 gate rows, exact 28-suite coverage, upstream result rows, process status 0, and all 10,160 manifest entries. |

The performance thresholds are **provisional engineering criteria introduced
by this readiness work**, not user-supplied release policy and not a claim that
a three-program sample characterizes compiler speed. Before production use,
the runner should retain a broader benchmark history and maintainers should
review or replace these values using measured requirements. Passing these
thresholds is necessary but not blanket readiness; the complete corpus,
regressions, and all other gates must pass in the same receipt.

The separate bounded input-robustness evidence is also narrow: after replacing
quadratic string rendering and list-indexed narrow/wide character-array
initialization, the original 256 KiB pointer literal completes in 2.32 seconds
and the exact `static const unsigned char[]` fixture completes in 2.60 seconds
versus 1.86 seconds upstream. Executing both outputs verifies every payload byte,
including NUL, quote, backslash, byte 255, and the final terminator. This closes
the audited bound only; it is not a general large-input or resource-safety claim.

## Supported Engineering Scope

The accepted candidate's production engineering scope is:

- Linux on `x86_64`, emitting little-endian ELF64 for the standard/System V
  x86-64 ABI;
- the CompCert C language and options that pass the complete candidate corpus
  and regression suites;
- the matching upstream CompCert configuration, runtime library, standard
  headers, GCC preprocessor/assembler/linker, and GNU binutils used by the
  candidate runner;
- an external `UPSTREAM_TEST_DIR` clone at the exact pinned
  CompCert-small-tests revision; the parent checkout's `test` submodule need
  not be initialized or modified;
- `lcc` and `clightgen` installed in a prefix with configuration discoverable
  at `share/compcert.ini` and runtime material under `lib/compcert`.

Debug acceptance is scoped to successful `-g` compilation across the supported
corpus, structurally valid GNU DWARF, and selected GDB behavior in the
regressions. Exhaustive GCC debug-output parity is neither required nor a
credible acceptance criterion for this selected CompCert-compatible target.

Windows/Win64, macOS, Cygwin, ARM, AArch64, PowerPC, RISC-V, x86-32, big-endian
targets, Diab syntax, and nonstandard ABIs are outside this engineering scope.
The driver must reject their configurations before source processing.
Cross-host or cross-target behavior is not implied by an x86-64 Linux receipt.

An unsupported CompCert-compatible option is not automatically harmless. It
must either be implemented and tested, or rejected with a stable diagnostic and
listed in the supported-scope record. Silently accepting an ineffective or
partially effective option is an engineering acceptance failure.

### Explicit exclusions and operational hazards

- CompCert's `-fstruct-passing` aggregate convention interoperates between LCC
  and upstream `ccomp` but is not GCC's aggregate ABI. The retained GCC/LCC and
  GCC/ccomp cases fail in the same directions as upstream; GCC aggregate
  interoperability is unsupported rather than emulated.
- Standalone source input is required to be valid UTF-8. Invalid UTF-8 is
  rejected with status 2 and no output; upstream's byte-preserving behavior is
  not claimed.
- Response-file cycle errors are controlled, but expansion has no global file,
  depth, argument-count, or byte budget. Untrusted response files therefore
  remain a resource-exhaustion hazard outside the supported operational profile.
- A named output that aliases an input can overwrite that input, including via
  path or filesystem aliases. This matches upstream behavior but remains a data
  integrity hazard; callers must use distinct trusted paths.

These exclusions are not formal safety guarantees. In particular, the final
validator does not establish hostile-input resource isolation or filesystem
race safety.

## Current engineering blockers

The lines between the markers are machine-read by the candidate validator. A
line is removed only after the issue is fixed, covered by a test, and revalidated
by the parent integration task.

<!-- engineering-blockers:start -->
<!-- engineering-blockers:end -->

Validation status: the known scoped blockers and independent readiness audit
are closed. Every gate passes in the retained clean-commit receipt above.
Acceptance does not extend to excluded platforms, ABIs, hostile-input
isolation, or different source/environment snapshots. A changed candidate must
repeat the entire validator; the current empty ledger is not a waiver.

## Trust and Engineering Boundaries

The strongest current compiler theorem is conditional semantic preservation
from a successfully compiled `Csyntax.program` to a pre-expansion
`Asm.program`. Its production-readiness meaning has these limits:

1. The theorem is parameterized by external-call semantics and laws, strategy
   decisions, compiler options/printers, and executable oracle or heuristic
   interfaces. `#print axioms` does not list theorem parameters.
2. Parsing source text, preprocessing, lexer/preparser behavior, elaboration,
   C-to-C conversion, command-line planning, files, processes, and diagnostics
   are outside that top theorem.
3. Pseudo-instruction expansion, assembly rendering, the host assembler and
   linker, runtime library, OS, and processor are after the proved
   pre-expansion `Asm` boundary.
4. Separate-compilation correctness concerns logical linking, not the host
   object linker. Debug metadata correctness and compiler termination are not
   consequences of semantic preservation.
5. Backward simulation permits the usual CompCert undefined-behavior
   refinement. It is not a promise that programs with source undefined
   behavior have identical outcomes.
6. The reported Lean kernel axiom footprint for the named top results is
   exactly `propext`, `Classical.choice`, and `Quot.sound`. Any additional
   reported axiom is a hard engineering acceptance failure. The source scan is
   limited to the canonical tool's local import closure and explicit
   runtime-module exclusion list.
7. `CompilerTrace.transf_c_program_outcome` proves equality after discarding
   the pure compiler trace. It does not prove the timed/profiled runtime, trace
   rendering, dump I/O, or driver execution path equivalent to the whole
   source-to-native pipeline. Those paths remain outside the top theorem and
   are covered empirically by timing, allocation, pipeline, and corpus gates.
8. The closed-program C initial state requires successful memory
   initialization and an `int main(void)` signature. Like upstream CompCert,
   this theorem does not specify native OS delivery of `argc`/`argv`; programs
   without a modeled initial state can have initially-wrong source behavior.
   The mixed-object/argv tests remain useful empirical startup/ABI evidence,
   not instances of that no-argument whole-program guarantee.
9. `#guard` checks are executable regression tests, not kernel proof witnesses.
   The theorem proofs and their axiom receipts are distinct evidence. The
   bounded `PrimIter` totalization currently permits one more step than
   upstream at its nominal trillion-step limit; its invariant proof still
   constrains every accepted result. Exact bounded acceptance parity at that
   limit is not claimed.

Candidate or distribution material may say that the named compiler-core
theorems are Lean-kernel checked under their explicit assumptions. It must not
describe the entire source-to-native executable path as formally verified or
claim platform, ABI, option, debug, performance, or language coverage beyond
the evidence in the candidate receipt.

Input integrity additionally inventories resolved configured preprocessing,
assembly and linking tools, GCC subordinate tools, actual pinned Lean/Lake
binaries, all runtime/installed headers, and relevant tool/include-path and
locale environment variables before and after validation. This is not a
hermetic runner image or a hash of every system header, dynamic library, OS,
or hardware input. Acceptance qualifies the recorded host/toolchain; it does
not imply reproducibility on an unrecorded replacement environment.

## Installation contract

`RELEASE_INSTALL_ROOT` must be prepared independently of the validator and may
not live under either source checkout. At minimum it contains:

```text
bin/lcc
bin/clightgen
share/compcert.ini
lib/compcert/libcompcert.a
```

The configuration's `stdlib_path` must resolve to the installed CompCert
library/header tree. From an empty working directory and without
`COMPCERT_CONFIG`, installed `lcc` must discover its configuration, compile,
link, and run a probe returning 42. Installed binaries must be byte-identical to
those built from the candidate commit. `clightgen` must discover the same
configuration and generate a nonempty output file.

## Distribution authorization

Engineering acceptance does not require a tag, signature, legal decision, or
human authorization file. Those controls are separate from technical readiness.

When `tools/validate-release.sh --distribution` is explicitly requested, it
adds distribution controls after the same technical gates: `HEAD` must have one
signed annotated `v*` tag, and `RELEASE_APPROVAL_DIR` must contain
`license.approval`, `trust-boundary.approval`, and
`unsupported-scope.approval`. Each file contains:

```text
commit=<full candidate commit hash>
approved-by=<reviewer identity>
approved-at=<ISO-8601 timestamp>
decision=approved
```

These records do not replace code review or cryptographic provenance. Their
absence never blocks default engineering validation.

## Receipt contents

The validator writes to a new receipt directory and retains it whether the run
passes or fails. The receipt includes:

- `gates.tsv` and `release-result.txt`;
- one combined log per gate;
- exact corpus inventory and full corpus output;
- exact discovered regression inventory, an identical successful-completion
  ledger, and one nonempty log per regression, including
  any artifact directory paths printed by the suite;
- external upstream-test-suite path and commit, with the upstream smoke's own
  pinned-revision check, tracked-file hashes, and case receipt;
- theorem axiom output, platform headers, performance timings, and tool
  versions;
- SHA-256 manifests for every tracked source, major external comparator and
  runtime inputs, installed artifacts, any distribution authorization record,
  and receipt file;
- immediately post-build and final hashes for `lcc` and `clightgen`, with a
  final gate that rejects any candidate, source, external-input, checkout, or
  Git-state mutation during validation;
- dirty-tree patches and status, which must be empty in an accepted run.

Any missing technical tool, discovered regression, corpus file, comparator,
runtime input, Coq library, installation artifact, log, or hash is an
engineering failure. Distribution mode additionally fails on missing
authorization inputs. Neither mode has a reduced technical path, so a partial
run cannot be mistaken for a production-readiness green.
