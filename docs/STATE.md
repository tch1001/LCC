# LCC — current state (2026-12-29)

**Update 2026-12-29 (round 3).** Branch `round3/integration` merges the seven
lanes of round 3; [its record](progress/Round3-integration.md) has the merges,
the gates with their numbers, the comparison of the production theorem with
the base of round 2, and eight defects of LCC that are fixed. The
[audit](progress/Round3-audit.md) reads the statements of the new headline
theorems one by one and gives a verdict for each. The deployed compiler and
the five principal theorems are unchanged in their statements. What is new
is optional and sits beside them: on x86-64 a theorem from the unchanged text
of a C file to the bytes of the linked image, for 54 of the 84 programs of
`tests/c`; a compiler theorem and an executable file for AArch64; a static
executable for 32-bit ARM. Section 3a has the facts with their evidence.
Sections written earlier describe earlier checkpoints.

**Update 2026-12-14.** The [post-parity receipts](progress/PostParity-integration.md)
record the first combined build. The [round 2 record](progress/Round2-integration.md)
covers the subsequent optional source and linked checks on four of 74
default-option inputs, including structured loops. The
[AArch64 update](progress/Round2-aarch64.md) covers Linear through
unexpanded assembly on both supported ABIs. The deployed compiler and
its original core theorem remain x86-64 Linux. Historical counts and
in-flight lists below describe earlier checkpoints.

**Update 2026-12-05.** The wave listed as in flight on 2026-11-03 is complete
on branch `wave-2026-12-05` and commit `d089794` is the accepted engineering
candidate (11/11 gates, 29/29 suites; receipt
`~/.local/share/lcc/receipts/wave1205-d089794-engineering`, with sibling
`.exit-status.txt` and `.verification.txt`). Sections 3, 9 and 11 below are
updated; the other sections are as written on 2026-11-03 and where they quote
2026-11-03 counts (84-program corpus classification, 28 suites), section 3
supersedes them. Per-task receipts: `docs/progress/Wave1205-*.md`.

Read this page first. `PROGRESS.md` is the chronological handover log (waves,
checkpoints, in-flight ownership); `docs/progress/*.md` are per-task receipts;
`docs/production-readiness.md` is the acceptance contract. Every claim below
names the document it comes from; where a number was measured for this page,
the command is given.

## 1. What LCC is

LCC (Lean C Compiler) is a port of CompCert — Coq checkout `/home/degen2/lcc`,
AbsInt/CompCert master @ `a354849`, reporting version 3.17 — to Lean 4
(toolchain `leanprover/lean4:v4.32.1`, `lean-toolchain`), one Lean module per
`.v`/`.ml` file with CompCert's names kept (README "Conventions"). Since the
2026-09-06 Phase 2 decision it also contains Lean ports of CompCert's OCaml
glue, so `lake exe lcc file.c` is a working x86-64 Linux C compiler and
`lake exe clightgen` a working Clight/Csyntax exporter (PROGRESS.md "Phase 2";
docs/progress/Frontend-e2e.md). The accepted engineering scope is Linux on
x86_64, little-endian ELF64, System V ABI; every other CompCert target is
rejected by the driver before source processing (docs/production-readiness.md
"Supported Engineering Scope").

Size, measured for this page on 2026-11-03 with `wc -l`/`grep`: 343,886 lines
of Lean (50,198 of them the 86 generated `LCC/Cparser/Parser_*.lean` modules)
and 6,493 `theorem`/`lemma` declarations.

## 2. Trust boundary

**Verified core.** `LCC.Compiler.transf_c_program` (`LCC/Driver/Compiler.lean`)
runs the same pass sequence as CompCert 3.17 `driver/Compiler.v` — SimplExpr,
SimplLocals, Cshmgen, Cminorgen, Selection, RTLgen, [Tailcall], Inlining,
Renumber, [Constprop], [Renumber], [CSE], [Deadcode], Unusedglob, Allocation,
Tunneling, Linearize, CleanupLabels, [Debugvar], Stacking, Asmgen — from a
`Csyntax.program` to a **pre-expansion `Asm.program`**
(docs/progress/Wave134-ProofAudit.md "Verified theorem boundary"). The
principal theorems, all kernel-checked:

| Theorem | File | Statement |
|---|---|---|
| `LCC.Compiler.transf_c_program_correct` | `LCC/Driver/Compiler.lean:763` | `transf_c_program p = .ok tp → BackwardSimulation (Csem.semantics p) (Asm.semantics tp)` |
| `LCC.Compiler.separate_transf_c_program_correct` | `LCC/Driver/Compiler.lean:777` | separately compiled units link to assembly that backward-simulates the linked C program |
| `LCC.Complements.transf_c_program_preservation` | `LCC/Driver/Complements.lean:40` | every behaviour of the assembly improves on a behaviour of the C source |
| `LCC.Complements.transf_c_program_is_refinement` | `LCC/Driver/Complements.lean:52` | if the source cannot go wrong, the assembly's behaviour is one of the source's |
| `LCC.CompilerTrace.transf_c_program_outcome` | `LCC/Driver/CompilerTrace.lean:242` | the traced (`-d*` dump) compiler returns the same result as `transf_c_program` once the trace is discarded |

`#print axioms` of each is exactly `[propext, Classical.choice, Quot.sound]`
(`tests/ProofBoundary.lean`, checked by `tools/check-proof-boundary.sh`; last
re-verified 2026-11-03, PROGRESS.md "Wave 2026-11-03 — IN FLIGHT"). The
verified C parser has the same footprint: `LCC.Cparser.Parser.parser_safe`,
`parser_complete`, `translation_unit_file_correct`,
`translation_unit_file_complete` (`LCC/Cparser/Parser.lean`; the validator
conjuncts are closed by `decide +kernel`, docs/progress/Parser-translation.md
§4).

**Theorem parameters are not axioms.** `transf_c_program_correct` quantifies
over `[ExternalCalls]` (the external-call semantics) and the nine
oracle/option classes `[CompilerPrinters] [CompilerOptions]
[SimplExpr.FreshIdentOracle] [SelectOp.SymbolRelocationOracle]
[Selection.IfConversionHeuristic] [RTLgen.BranchPredictionOracle]
[Inlining.InliningOracle] [Linearize.EnumerationOracle]
[Allocation.RegallocOracle]`, plus `[Cstrategy.StrategyDecisions
(Csem.globalenv p)]` (`LCC/Driver/Compiler.lean:763-769`). These are
CompCert's extracted-OCaml `Parameter`s made constructive: the theorem holds
for every instance, each class gets exactly one instance in the file that ports
the OCaml heuristic (docs/progress/Backend-oracles.md), and the register
allocator's output is additionally validated by the verified
`Allocation.check_function` (docs/progress/Wave134-ReadinessAudit.md
"Conclusion"). `#print axioms` does not list these parameters
(docs/production-readiness.md "Trust and Engineering Boundaries", item 1).

**Unverified glue — exactly as in CompCert**, where the same code is OCaml
outside the Coq development (PROGRESS.md "Phase 2"; docs/progress/Pipeline.md;
docs/production-readiness.md items 2–4):

- preprocessing via `gcc -E` (`LCC/Driver/Frontend.lean`);
- lexer, pre-parser and the driver that feeds the verified parser
  (`LCC/Cparser/{Lexer,Preparser,Parse}.lean`), `Elab` (Cabs → C AST), the
  C-to-C transformations (`Unblock`, `SwitchNorm`, `PackedStructs`,
  `StructPassing`, `Rename`, `Cleanup`), `C2C` (C AST → Csyntax);
- the oracle implementations (`Regalloc`/`IRC`/`XTL`/`Splitting`,
  `Inliningaux`, `Selectionaux`, `RTLgenaux`, `Linearizeaux`);
- `Asmexpand` (pseudo-instruction expansion), `PrintAsm`/`TargetPrinter`
  (assembly text), DWARF generation (`LCC/Debug/`), the `-d*` dump printers,
  the interpreter runtime (`LCC/Driver/{Interp,InterpRuntime}.lean`);
- the driver (`LCC/Driver/{Driver,Pipeline,…}.lean`, `LCCMain.lean`), the
  host `as`/`ld` (through `gcc`), `runtime/libcompcert.a`, OS and hardware.

Further stated limits (docs/production-readiness.md items 5–9): backward
simulation permits CompCert's usual undefined-behaviour refinement; the
closed-program theorem needs an `int main(void)` with a successful initial
memory state, so OS delivery of `argc`/`argv` is outside it
(docs/progress/Wave134-ReadinessAudit.md Finding 2); `#guard` checks are tests,
not proofs; bounded `PrimIter` allows one step more than upstream at its
nominal `10^12` limit (Finding 3). Debug-metadata correctness and compiler
termination are not consequences of semantic preservation.

## 3. Verified facts, 2026-12-05

All rows are from the `d089794` receipt (`tools/validate-release.sh`,
engineering mode, completed `2026-12-05T14:25:36Z`) unless another source is
named.

| Fact | Evidence |
|---|---|
| Accepted engineering candidate `d089794a25001da302400948a22971548169184b`: 11/11 gates, 29/29 regression suites discovered and completed, 13,151 verified artifact hashes | receipt `gates.tsv`, `metadata/regression-{inventory,completed}.txt`, `artifacts.sha256`; `.verification.txt` |
| Five principal theorems at `[propext, Classical.choice, Quot.sound]`, 157-module proof closure | receipt `metadata/axioms.txt` |
| `bash tests/run.sh`: 84/84 run matches and 84/84 `.s` byte-identical to `ccomp` (the 38 `__stringlit_N` differences are gone) | receipt corpus gate; docs/progress/Wave1205-StringLiterals.md |
| Upstream regression 94/94; interpreter-mode upstream regression 45/45 (`tests/interpreter-regression.sh`, new) | receipt smoke logs; docs/progress/Wave1205-Interpreter.md |
| Upstream benchmarks (test/c, raytracer, compression, spass): 29/29 programs, 101/101 units, every run matches `ccomp`, 101/101 `.s` byte-identical; compile time 3.0x `ccomp` on spass, worst unit 5.9x among units where `ccomp` needs at least 0.1 s | docs/progress/Wave1205-Benchmarks.md section 9 (run outside the validator) |
| Csmith 2.3.0, default profile, flags `-fstruct-passing -fpacked-structs`: seeds 1-16, 1001-1300 and 2001-2300 at `d089794` give 542 judged, 542 pass, 542 `.s` byte-identical to `ccomp`, 74 excluded (program does not finish under gcc within 10 s) | orchestrator run 2026-12-05, outside the validator and not committed; method and earlier committed tables in docs/progress/Wave1205-Csmith.md |
| Full `lake build` green, 1,889 jobs | docs/progress/Wave1205-Benchmarks.md section 9 |

The Csmith and benchmark scripts live in subdirectories of `tests/`, so the
validator's discovery of top-level `tests/*.sh` does not run them. Any commit
after `d089794` that changes more than documentation needs a fresh receipt.

## 4. How to build

```sh
lake build                 # the library root `LCC` (all proofs; imports Mathlib) — 1,888 jobs today
lake build lcc clightgen   # the two executables; Mathlib-free closure
bash tools/build.sh        # release wrapper: the parser leaves serially, then LCC lcc clightgen
```

Mathlib `v4.32.1` is the single external dependency, allowed by user decision
on 2026-08-23 for the real-number layer under `LCC/Flocq/Reals/`; its own
floating-point theory stays unused (`lakefile.toml`; docs/flocq-strategy.md
§2.1). `lake-manifest.json` pins it.

**Parser-validator memory rule** (docs/progress/Parser-translation.md §4;
docs/progress/Wave134-ReleaseGates.md "Resource wrapper"). The generated
certificates `LCC/Cparser/Parser_v_*.lean` close one validator conjunct (or one
state-range chunk of it) each by `decide +kernel`, and kernel memory is per
process. Measured peaks: 10–28 GB per heavy module on the original split; the
unsplit `is_non_terminal_closed` was killed at 58 GB; after the Wave 134 16-way
splitting of `goto_past_state`, `shift_past_state` and `reduce_ok`, the largest
leaf still reached 23,269,052 KiB RSS (`is_terminal_shift`) and
`is_non_terminal_closed_0` about 15.05 GiB
(docs/progress/Wave134-Integration.md "Validated cursor candidate";
Wave134-ReleaseGates.md). **Never rebuild the `LCC.Cparser.Parser` closure
with default Lake parallelism on the 62 GiB host**: Lake would start dozens of
such jobs, and the 2026-10-08 attempt exhausted RAM and swap
(Wave134-Integration.md "Cursor integration and rebuild resources"). Use
`bash tools/build.sh` (`LEAN_NUM_THREADS=2`, a 40 GiB per-process
virtual-memory soft cap, the 73 dependency leaves one Lake invocation at a
time under `/tmp/lcc-wave134-build.lock`; see `tools/build.sh --help`) or at
most `lake build -j2`. Cached `.olean`s make an ordinary `lake build` cheap as
long as `Parser_auto.lean` and the tables are not regenerated differently
(Parser-translation.md §4, the `Parser_ntc.lean` note). Regeneration is
`python3 tools/translate_parser.py` from `/home/degen2/lcc/cparser/Parser.v`;
`tests/parser-generator-selftest.sh` checks that all 87 generated modules
round-trip byte-for-byte.

**Mathlib-free executable closure rule** (`lakefile.toml` comment;
docs/progress/Pipeline.md "Import-closure decision";
docs/progress/Frontend-e2e.md §1). `LCCMain.lean` and `ClightgenMain.lean`
import only the computational modules (`LCC.Driver.Pipeline`,
`LCC.Export.Runtime`, …) and never the root `LCC`. No module in that closure
may import Mathlib: two imports in `Parse.lean`/`Ceval.lean` once pulled a
1,771-module Mathlib closure that would all have had to be compiled natively
and linked into `lcc` (Frontend-e2e.md). A healthy `lake build lcc` is a few
hundred jobs (496 when the front end was wired, Frontend-e2e.md §7; 562 for
`lake build LCC.Driver.Driver lcc` in Wave134-CapabilityAudit.md); a jump into
the thousands means a Mathlib import leaked into the closure.

Builds by parallel agents must serialise on `/tmp/lcc-wave134-build.lock`
(`flock /tmp/lcc-wave134-build.lock lake build …`), which `tools/build.sh`,
`tools/check-proof-boundary.sh` and `tools/validate-release.sh` all take
(PROGRESS.md "Wave 134"; Wave134-ReleaseGates.md).

## 5. How to run

The binaries are `.lake/build/bin/lcc` and `.lake/build/bin/clightgen`
(`lake exe lcc …` also works). Configuration: `lcc` looks for `compcert.ini`
via `-conf FILE`, `-target NAME`, `$COMPCERT_CONFIG`, the current directory and
the executable's directory (`<exe-dir>/../share/compcert.ini` for an installed
tree); with none of these it falls back to the built-in x86-64 ELF/Linux
`Configuration.defaultConfig`, whose `stdlib_path` was recorded as
`/usr/local/lib/compcert`, so linking needs the runtime library explicitly
(`LCCMain.lean` "Configuration"; docs/progress/Pipeline.md;
Wave134-Packaging.md). The CompCert runtime of the reference checkout is
`/home/degen2/lcc/runtime` (`libcompcert.a`, `include/*.h`); the test scripts
default to `RUNTIME=../runtime`, `CCOMP=../ccomp`,
`COMPCERT_CONFIG=../compcert.ini` relative to this repository (`tests/run.sh`,
`tests/export-corpus.sh`).

```sh
lcc -S file.c                                  # gcc -E, front end, verified compiler, Asmexpand, PrintAsm -> file.s
lcc -c file.c                                  # ... then `gcc -c` -> file.o
lcc file.c -o prog -L/home/degen2/lcc/runtime  # link with -lcompcert (what tests/run.sh does)
lcc -stdlib /home/degen2/lcc/runtime file.c -o prog   # same through stdlib_path; or COMPCERT_CONFIG=/home/degen2/lcc/compcert.ini
lcc -E file.c                                  # preprocess only
lcc -interp -quiet -interp-fuel 10000 -interp-string-limit 4096 file.c   # reference interpreter
lcc -dall -S file.c          # every dump: .i .parsed.c .compcert.c .light.c .cm RTL 0-8 .alloctrace .ltl .mach
lcc -timings -S file.c       # per-pass CPU times; LCC_PROFILE_PASSES=1 adds pass/subphase diagnostics
lcc --backend-selftest .     # hand-built `main` through the whole backend, assembled with gcc; must exit 42
lcc -help                    # full option list, including the x86-64 no-op switches
clightgen file.c             # Coq .v export (Clight or Csyntax mode; canonical or short identifiers)
```

Options are inventoried switch by switch, with the Lean line that consumes
each, in docs/progress/Wave134-CapabilityAudit.md "Accepted-switch trace
ledger" (`-O0…-O3 -Os -Obranchless`, the `-f…` language/optimisation flags,
`-g`/`-gdwarf-N`, `-W…`, `-fdiagnostics-format=`, `-Wa,`/`-Wl,` pass-through,
`@response` files). Dumps `-dprepro -dparse -dc -dclight -dcminor -drtl -dltl
-dmach -dalloctrace -dasm` are wired; `-sdump*` is a no-op as in upstream x86
(CAP-4). Interpreter (CAP-6; `LCC/Driver/Driver.lean:710`): both
`-interp-fuel N` (transitions, or frontier levels with `-all`) and
`-interp-string-limit N` are **required and must be positive**; `-quiet` is
trace level 0, the default 1, `-trace` 2; `-random`, `-all`, `-main NAME`.
Ordinary errors exit 2 (PROGRESS.md "Wave 133"). Installation and packaging:
`tools/install.sh --prefix DIR` (relocatable `bin/`, `share/compcert.ini`,
`lib/compcert/`) and `tools/package.sh --accept-compcert-license`
(docs/progress/Wave134-Packaging.md; the CompCert licence applies).
`clightgen` details: docs/progress/Clightgen-runtime.md, Wave134-Export.md.

## 6. How to test

| Script | What it checks |
|---|---|
| `tests/run.sh [-v] [NAME…] [--glob P]` | the 84-program differential corpus `tests/c/` vs `ccomp`: `.s` byte comparison with classification (`tabs`/`registers`/`string-labels`/`DIFF`), then link, run, compare exit status + stdout; `TIMEOUT`, `RUNTIMEOUT` env |
| `tests/upstream-regression.sh` | all 94 fixed-target cases of the pinned CompCert-small-tests Makefile (`TESTS`, `TESTS_COMP`, `TESTS_DIFF`, `EXTRAS`) with upstream `Runtest` fixtures; needs `UPSTREAM_TEST_DIR` = a clean clone at revision `3cee71da…` (`~/lcc/test` is an uninitialised submodule; Wave 134 used `/tmp/lcc-wave134/upstream-small-tests`) |
| `tests/upstream-smoke.sh` | the 12 selected runnable upstream programs with checked-in stdout |
| `tests/abi-smoke.sh` | mixed-object x86-64 ABI across gcc/ccomp/lcc (40 passes; GCC aggregate cases are retained diagnostics) |
| `tests/generated-c-smoke.sh` | 48 deterministic generated functions vs gcc, ccomp and a Python oracle (fixed seed) |
| `tests/negative-corpus.sh` | invalid programs: controlled rejection compared with `ccomp` |
| `tests/assembly-review.sh` | the string-literal-order residuals: only `.rodata.str1.1` block permutation / `__stringlit_N` renaming is accepted |
| `tests/harness-selftest.sh` | `tests/run.sh` itself, with fake compilers |
| `tests/debug-corpus.sh` | the whole corpus with `-g`, behaviour compared, every object parsed by `readelf` |
| `tests/debug-info-smoke.sh` | DWARF scopes/locations/files, GNU `as` acceptance, selected GDB behaviour |
| `tests/driver-cli.sh` | help sections, response files, option validation, PIC config, cpp/as/ld forwarding order |
| `tests/pipeline-smoke.sh` | dump writing, failure paths, temporary cleanup, assembler failure |
| `tests/timings-smoke.sh` | `-timings` output and timing/assembly equivalence |
| `tests/interpreter-cli.sh` | `-interp` modes, limits, typed exits, multi-input continuation |
| `tests/diagnostics-smoke.sh` | diagnostics rendering including real PTY colour, `TERM=dumb`, pipes, `-fno-diagnostics-color` |
| `tests/lexer-smoke.sh` | lexer escapes/invalid input, bounded failure on a 12,000-line replay |
| `tests/parser-errors-smoke.sh` | exact first parser-error line vs `ccomp` (EOF, line markers, adjacent literals) |
| `tests/parser-scaling.sh` | a 100,132-token / 1,000-function fixture compiles, runs, and a near-EOF error is located |
| `tests/input-robustness.sh` | 256 KiB array/pointer string literals byte-checked at run time; strict UTF-8 rejection |
| `tests/parser-generator-selftest.sh` | regenerates the parser modules from `cparser/Parser.v` and compares byte-for-byte |
| `tests/allocation-smoke.sh` | `#pragma reserve_register` keeps the register out of generated code |
| `tests/allocation-rejection.sh` | a deliberately invalid allocation oracle is rejected by the verified checker (Lean-level) |
| `tests/printer-smoke.sh` | Clight/Csyntax/Cabs printers: exact output and `cc` syntax check |
| `tests/export-smoke.sh` | `clightgen` probe modules typecheck in real Coq/Rocq (12 checks in the accepted receipt; upstream fragment parity with `UPSTREAM_CLIGHTGEN`) |
| `tests/export-corpus.sh` | canonical `clightgen` on all 84 corpus sources in both modes (168 emissions) |
| `tests/install-smoke.sh` | staged install (path with spaces), relocation, conflicts, uninstall, archive reproducibility |
| `tests/build-selftest.sh` | `tools/build.sh` against a fake Lake: leaf discovery, ordering, limits, locks |
| `tests/proof-boundary-selftest.sh` | `tools/check-proof-boundary.sh` fails closed on scanner/discovery faults |
| `tests/release-validator-selftest.sh` (+ `.py`) | `tools/validate-release.sh` fault injection (50/50 controls) |
| `tests/ProofBoundary.lean` | the five `#print axioms` receipts (run by `tools/check-proof-boundary.sh`) |

Sources: the script headers and the matching `docs/progress/Wave134-*.md`
receipts. `tools/validate-release.sh` runs every top-level `tests/*.sh` except
`run.sh` (discovered dynamically, 28 today) plus `run.sh`, the build, the proof
gate, installation, ABI, performance and integrity gates, and writes a receipt
directory (`gates.tsv`, `release-result.txt`, per-gate logs, SHA-256 manifests;
docs/production-readiness.md "Receipt contents"). Receipts and candidates live
under `~/.local/share/lcc/`: `receipts/wave134-7b3f15a-engineering/` (accepted;
sibling `.exit-status.txt`, `.verification.txt`),
`receipts/wave134-9400e0b-engineering/` (rejected, sibling `.INVALID.txt`: only
8 of 28 suites had run), and `candidates/wave134-9400e0b/bin/{lcc,clightgen}`,
byte-identical to the accepted candidate (Wave134-Integration.md). The in-flight
Csmith campaign is `tests/csmith/` (untracked today; §11).

## 7. Verification protocol

Run after any change to the compiler, and before claiming anything green
(PROGRESS.md "Protocol per wave" step 2 as amended by "Audit 2026-08-23";
docs/progress/Wave134-ProofAudit.md "Repeatable gate"):

1. **Escape scan.** `grep -rnE 'sorry|^axiom|native_decide|bv_decide' LCC/
   LCCMain.lean ClightgenMain.lean` must show only comment lines (today: 76,
   all comments). The authoritative scanner is
   `tools/check-proof-boundary.sh --scan-only`: it strips comments and strings
   over the local import closure of `LCC.Driver.Complements` and
   `LCC.Driver.CompilerTrace` (157 modules) and also rejects `admit`,
   `sorryAx`, `opaque`, `unsafe`, `partial def/theorem`, `Lean.ofReduceBool`,
   `implemented_by` and `@[extern]`.
2. **Kernel receipts.** `bash tools/check-proof-boundary.sh` (takes the build
   lock, builds `Compiler`/`Complements`/`CompilerTrace`, runs
   `lake env lean -DwarningAsError=true tests/ProofBoundary.lean`) must print
   exactly five lines ending in `[propext, Classical.choice, Quot.sound]`. Any
   other axiom is a hard failure. The 2026-08-23 lesson: a keyword grep is
   blind to `native_decide`/`bv_decide`, which mint axioms; 25 had accumulated
   under a "clean" scan (PROGRESS.md "Audit 2026-08-23").
3. **Oracle binders.** `grep -n -A8 'theorem transf_c_program_correct'
   LCC/Driver/Compiler.lean` must still show the ten instance binders of §2 as
   `[…]` hypotheses — never discharged by a locally declared `instance`, which
   would pin correctness to a stub compiler (PROGRESS.md "Wave 2026-08-23",
   the `Complements.lean` note). The gate enforces the complement: the theorem
   closure must not import `Regalloc`, `RegallocProfile`, `Inliningaux`,
   `Selectionaux`, `RTLgenaux`, `Linearizeaux`, `Asmexpand`, `Pipeline`,
   `FrontendHook` or `CompilerProfile` (`runtime_modules` in
   `tools/check-proof-boundary.sh`).
4. **Parser.** `#print axioms` of the four `LCC.Cparser.Parser` theorems in §2
   stays standard; do not regenerate certificates casually (§4).
5. **Behaviour.** `lake build lcc clightgen`, `bash tests/run.sh` (84/84, no
   new `DIFF` class), the focused suite for the area touched, and for a
   candidate the full `tools/validate-release.sh` (docs/production-readiness.md
   "Engineering acceptance rule": no gate may be skipped or waived).

False-green traps already fixed and regression-tested: the validator's
stdin-draining PTY child (the `9400e0b` receipt), `if`-condition pipelines
swallowing scanner failures, lost `tee` statuses (Wave134-ReleaseGates.md;
Wave134-ReadinessAudit.md Finding 1).

## 8. Repository map

| Path | Holds | Per-area notes in `docs/progress/` |
|---|---|---|
| `LCC.lean` | library root import list (the proof closure; imports Mathlib) | agents append their module here |
| `LCCMain.lean`, `ClightgenMain.lean` | executable entry points (unverified glue) | Pipeline.md, Clightgen-runtime.md; closure rule in §4 |
| `LCC/Lib/` (32) | `lib/*.v`: Coqlib, Maps, Integers, Floats (+reals), IEEE754_extra*, Iteration, Parmov, Mergesort, Positive, …; OCaml helpers Camlcoq, Commandline, Readconfig, Responsefile, Tokenize, Printlines | Integers.md, Floats*.md, IEEE754_extra-*.md, Positive-csimp.md, Camlcoq.md, Responsefile.md |
| `LCC/Common/` (19) | `common/*.v`: AST, Values, Memdata, Memory, Globalenvs, Events, Smallstep, Behaviors, Linking, Separation, Determinism, Subtyping, Switch, Unityping, Builtins, Errors; glue Sections, Switchaux | Memory.md, Globalenvs-deaxiomatize.md, Switch.md, Builtins.md |
| `LCC/Flocq/`, `LCC/Flocq/Reals/` | computable IEEE-754 kernel (Binary, Bits, Round, FloatConv) and Flocq's real-valued theory over Mathlib (BSN*, Generic_fmt, Ulp, Round_odd, Calc*) | docs/flocq-strategy.md, Flocq-*.md, FlocqBits.md |
| `LCC/Backend/` (74) | Cminor … Mach passes and their `*proof` modules; glue Regalloc/IRC/XTL/Splitting, the `*aux` oracles, Print* dumps, PrintAsm, AisAnnot, Fileinfo, Json | Backend-oracles.md, Regalloc.md, IRC.md, Splitting.md, PrintAsm.md, Wave134-AllocationTrace.md |
| `LCC/X86/` (30) | Archi, Op, Asm, Asmgen (+proofs), Select*/SplitLong/CombineOp (+proofs), Machregs, Conventions1, Stacklayout; glue Asmexpand, TargetPrinter, PrintOp, CBuiltins, AsmToJSON (stub) | Asmexpand.md, TargetPrinter-platforms.md, CBuiltins.md, AsmToJSON.md |
| `LCC/Cfrontend/` (26) | Ctypes, Cop, Csyntax, Csem, Cstrategy, Cexec, Ctyping, Initializers, Clight, SimplExpr/SimplLocals/Cshmgen/Cminorgen (+proofs), Csharpminor; glue C2C, CPragmas, Atoms, PrintCsyntax, PrintClight | C2C.md, CPragmas.md, PrintCsyntax.md, Wave134-Attributes.md |
| `LCC/MenhirLib/` (13) | the verified LR(1) interpreter, validators, and the Lean-only `*_split` chunking lemmas | MenhirLib-*.md |
| `LCC/Cparser/` (115; 86 generated `Parser_*`) | Cabs, generated parser + certificates; glue Lexer, Preparser, Parse, Elab, Cutil, Ceval, Env, Diagnostics, Machine, C, Cabshelper, ErrorReports, GCC, ExtendedAsm, Cprint, and the transformations (Unblock, SwitchNorm, PackedStructs, StructPassing, Rename, Cleanup, Cflow, Checks, Transform) | Parser-translation.md, Lexer.md, Preparser.md, Parse.md, Elab.md, Cutil.md, Wave134-{Lexer,ParserErrors,ParserScaling}.md |
| `LCC/Driver/` (23) | verified Compiler, Complements, CompilerTrace, Compopts; glue Clflags, Driver, CommonOptions, Configuration, Frontend, Assembler, Linker, Driveraux, DebugInit, Interp, InterpRuntime, Pipeline, PipelineTest, FrontendHook, CompilerProfile, Timing, Version | Compiler.md, Complements.md, CompilerTrace.md, Driver.md, Pipeline.md, Frontend-e2e.md, Interp.md, Wave134-DriverOptions.md |
| `LCC/Debug/` (11) | debug collection, DWARF types/generation/printing, adapters, DebugToAsm, Runtime | Debug*.md, Dwarf*.md, Wave134-Debug.md |
| `LCC/Export/` (10) | `export/`: the `*defs` helpers, Coq-source serializers, Clightnorm, ExportDriver, Runtime | Export.md, ExportDriver.md, Clightgen-runtime.md, Wave134-Export.md |
| `tests/` | the scripts of §6, `tests/c/` (84 programs), `tests/csmith/`, `tests/benchmarks/` | Wave134-Harness.md, Wave134-Corpus.md |
| `tools/` | `build.sh`, `check-proof-boundary.sh`, `validate-release.sh`, `install.sh`, `package.sh`, `translate_parser.py` | Wave134-ReleaseGates.md, Wave134-Packaging.md |
| `docs/` | this page, `production-readiness.md`, `flocq-strategy.md`, `progress/` (224 notes), `experiments/` | |
| `.github/workflows/` | `lean_action_ci.yml` ("Build and baseline checks"), `release-gates.yml` ("Candidate acceptance gates", manual, dedicated runner) | docs/production-readiness.md |
| `PROGRESS.md`, `AGENTS.md` | the chronological handover log; agent continuity rules | |

## 9. Known gaps and limits

Scope boundaries (docs/production-readiness.md "Supported Engineering Scope"
and "Explicit exclusions"; Wave134-ReleaseGates.md "Remaining engineering
blockers" — the blocker ledger itself is empty):

- Only x86-64 Linux, SysV ABI, with the matching CompCert runtime/headers and
  GCC/binutils; Win64, macOS, Cygwin, ARM, AArch64, PowerPC, RISC-V, x86-32,
  big-endian, Diab syntax and nonstandard ABIs are rejected.
- `-fstruct-passing` aggregates interoperate with `ccomp` but not with GCC's
  aggregate ABI (same as upstream; eight retained diagnostic cases).
- Standalone input must be valid UTF-8 (rejected with status 2; upstream
  accepts bytes). Response-file expansion has no global file/depth/byte
  budget. An output that aliases an input overwrites it (upstream parity).
- No hostile-input resource isolation or filesystem race safety is claimed;
  acceptance qualifies the recorded host/toolchain only.
- Debug acceptance: successful `-g` on the corpus, structurally valid DWARF,
  selected GDB behaviour — not GCC debug parity.
- Performance: the validator's gate is still three programs under the
  provisional at-most-20x criterion (1.70x/2.40x/2.70x at `d089794`). The
  upstream benchmarks give 3.0x on spass after the 2026-12-05 Kildall
  predecessor-map fix (`d4dd475`). Every `lcc` process pays about 0.19 s of
  start-up for the parser `itemsMap` table (`LCC/Cparser/Parser_auto.lean`),
  so very small files still show 10-23x; removing it needs a certificate
  rebuild (docs/progress/Wave1205-Benchmarks.md).
- Licence: CompCert is INRIA non-commercial / AbsInt commercial; no
  public-distribution authorization exists (README; the `--distribution`
  validator mode).

Capability gaps (docs/progress/Wave134-CapabilityAudit.md "Remaining
capability gaps"; its item 1, diagnostics colour, was closed afterwards per
Wave134-ReleaseGates.md): `-sdump*` is a silent no-op (an upstream x86 stub
too); `-dump-mnemonics` must be wired in `LCCMain` before any build number
enables it; the x86-64 compatibility no-ops (`-fsmall-data`,
`-falign-branch-targets`, `-ffpu`/`-fsse`) are documented in `-help`.

Fidelity: corpus, benchmark and Csmith assemblies are byte-identical to
`ccomp` (§3). `-dparse`/`-dc` dumps match in content but not in `Format`
line-wrapping (Frontend-e2e.md §5(f)). Interpreter: the CAP-6 explicit limits;
only default single-path mode is compared with upstream, not `-random`/`-all`.
Csmith coverage is the default generator profile and default optimisation
flags only. `Ceval` and a few type walkers keep fixed recursion depths (256),
untested beyond what Csmith generates (docs/progress/Wave1205-Csmith.md).
`tools/check-proof-boundary.sh` needs a ripgrep built with PCRE2; the system
`/usr/bin/rg` 13.0.0 is not, and the 2026-12-05 receipt used one put first on
`PATH`. Running Csmith from the repository root leaves an untracked
`platform.info`, which makes the tree dirty for the validator.

Verification limits: see §2; the source scan covers the canonical closure only,
not dependencies or toolchain overrides (docs/production-readiness.md item 6).

## 3a. Verified facts, 2026-12-29 (round 3, branch `round3/integration`)

Every row was run or read on the branch for this page. The branch has four
merges of the lanes; "second merge" is the tree of commit 83c84de
(24 December), "fourth merge" that of 7185535 (29 December, 01:33). The
record with the commands and the numbers of every merge is
[Round3-integration.md](progress/Round3-integration.md).

| Fact | Evidence |
|---|---|
| The fourth merge has lanes elab 73e1145, c2c 5015943, machine cfaaab7, aarch64-front 8870291, aarch64-back 0587a8e and arm 47cd732, and lane typed at e0ab996. Lane typed's later commits (45fd79e and after) are not merged: lane c2c's order proof does not follow them yet. Commits of the lanes after 01:21 on 29 December are not merged either | Round3-integration.md section 1; `git log --merges` |
| Root `LCC` and the eight executables build: 6084 jobs, exit 0 (fourth merge) | `lake build LCC lcc clightgen lcc-aarch64 lcc-arm aarch64-run aarch64-source aarch64-elf aarch64-process` |
| The five principal theorems depend on `propext`, `Classical.choice`, `Quot.sound` only; proof closure 157 modules (second and fourth merge) | `tools/check-proof-boundary.sh` |
| Their statements reach no declaration that changed since fd4977a (9,419 constants in the closure of the statements), and the Mach semantics, which gained a class `Origin`, equals the old one at the default instance | `tests/MachOrigin.lean`; Round3-integration.md section 2 |
| No axiom beyond the three in the library: 1797 library modules, 299,009 declarations, 155,333 of them theorems (fourth merge) | `tools/check-lcc-axioms.sh` |
| `tests/run.sh`: 84 of 84 assembly files byte-identical to `ccomp`, 84 of 84 runs equal (fourth merge) | Round3-integration.md section 3 |
| Upstream regression 94 of 94; interpreter regression 45 of 45 (fourth merge) | `tests/upstream-regression.sh`, `tests/interpreter-regression.sh` |
| Eight defects of LCC that CompCert 3.17 does not have are fixed, each with a regression test (fresh identifiers in two C-to-C passes, two orders of evaluation, a call without declaration, named operands of `asm`, bytes from 128 on and the alternate octal form in the interpreter's `printf`): 5 of 5, 4 of 4 (fourth merge) | `tests/fresh-identifiers.sh`, `tests/frontend-defects.sh`, `tests/RegallocOrder.lean`; Round3-integration.md section 4 |
| Ten suspected defects of CompCert 3.17 are written down and left alone; nothing is reported upstream | [Upstream-findings.md](progress/Upstream-findings.md) |
| x86-64, from the unchanged C file under the system headers (fourth merge, 4 minutes for each file): 54 of 84 programs to the bytes of both images (`-pie` and `-no-pie`) with a text that has a value; 7 more to the expanded Asm (for 6 of them the check did not end in the time); 9 pass every check but their text has no value under the model of the library, so no theorem has a case; 14 refused. An earlier count of 61 included accepted images of texts without a value | `tests/integration/text-coverage.sh`; table in Round3-integration.md section 6 |
| AArch64 (second and fourth merge alike): 71 of 84 programs from the text to an executable file (61 with a static bound on the stack, 10 for any stack), 9 more from the C program, 4 refused; of the 71 files 67 run as the gcc build, 2 as x86-64 CompCert, 2 are not compared, none differs. The programs are compiled together with the lane's own small C library | `tests/aarch64-coverage.sh`, `tests/aarch64-executable.sh` |
| 32-bit ARM, static executable (fourth merge): 72 of 84 programs pass, run by the test's own loader on the Unicorn emulator and compared with a clang build (63 plain, 3 without a checked stack, 3 with one more C file of library functions, 3 with volatile globals as ordinary memory); 9 are refused, 2 have no reference, 1 is undefined. On the second merge 30 passed: the test now compiles a `printf` written in C with the program | `tests/arm-static.py` |
| Audit of the statements, six entries: AArch64 compiler theorems hold as summarised; x86-64 raw text to expanded Asm, x86-64 raw text to a loaded file, AArch64 process and ARM hold with caveats; x86-64 raw text to image bytes holds with caveats and is overstated if read as a statement about the whole process. 41 theorems on the three axioms; no premise without a witness | [Round3-audit.md](progress/Round3-audit.md); `tests/Round3Audit.lean`, `tests/round3-audit.sh`, `tests/audit-mutants.sh` |
| `tools/check-post-parity.sh`: on the fourth merge its scan, its builds and 237 Lean test files pass; the first full run then stopped at a fault of the gate itself (corrected in a425660), and the second had not ended when this was written | Round3-integration.md section 3 |

What the x86-64 raw-text theorems do not cover, from the audit: the C library
is a model (`printf` ignores `h` lengths as CompCert's interpreter does;
`write` always succeeds; no buffering), and the theorems without a premise
about the library say that obeying functions exist, not that glibc obeys.
Code that runs before `main` is outside unless it leaves the program's
variables as the file has them (the premise `Booted`, which a test can
check on a process). The checker of the image reads the program's own
bytes, not the entry point or the rights of the segments.

## 10. History

| Date | Milestone | Source |
|---|---|---|
| 2026-07-28 | Port starts: Lean 4.32.1 lake project, no Mathlib, `sorry` forbidden; waves of parallel agents in dependency order | PROGRESS.md "The mission" |
| 2026-08-19 | Frontend/driver integration checkpoint: `transf_c_program_correct` and `separate_…` proved in `LCC.Driver.Compiler`; more than 200k lines | PROGRESS.md "Status (2026-08-19)" |
| 2026-08-23 | Audit finds 25 `native_decide`/`bv_decide` axioms behind a clean grep; all removed; three theorems at the standard axioms; `Complements.lean` added; Mathlib allowed by the user | PROGRESS.md "Audit 2026-08-23", "Wave 2026-08-23" |
| 2026-08-24 … 09-05 | Flocq real theory over Mathlib, MenhirLib, the generated parser translated and kernel-validated (2026-09-04/05), `IEEE754_extra` 100 %; `grep TODO(` empty, 1,733 jobs: **proof port complete** | PROGRESS.md "2026-09-05 wrap-up", "State of the port (2026-09-05)"; Parser-translation.md |
| 2026-09-06 | Phase 2 decision: port the OCaml glue so `lake exe` compiles C end to end; `~/lcc/ccomp` 3.17 built as the oracle | PROGRESS.md "Phase 2" |
| 2026-09-08 | `lake exe lcc` builds; the backend self-test exits 42 with `.s` byte-identical to `ccomp -S`; the same day `lcc` compiles real C, 35/35 corpus matches (`ce429c7`) | PROGRESS.md 2026-09-08 milestones; Pipeline.md; Frontend-e2e.md |
| 2026-10-05 | Continuation checkpoints 101–131: interpreter, debug, export, trace, Flocq materialisation and parity work | PROGRESS.md; `git log` 2026-10-05 |
| 2026-10-06 | Wave 132 (21 workers): 2,119 jobs, 65/66 corpus (`48_vm` timeout) | PROGRESS.md "Wave 132" |
| 2026-10-07 | Wave 133 (25 workers): 2,133 jobs, 71/72, bounded interpreter, GNU DWARF, Coq-checked export | PROGRESS.md "Wave 133" |
| 2026-10-08 | Wave 134 (19 workers): allocator fix (`48_vm` 0.58 s), lexer/parser scaling, 84/84 corpus, 94/94 upstream, candidate `7b3f15a` passes all 11 gates | PROGRESS.md "Wave 134"; Wave134-Integration.md |
| 2026-11-03 | Baseline re-verified (1,888 jobs, standard axioms, 84/84); new wave in flight | PROGRESS.md "Wave 2026-11-03" |
| 2026-12-05 | Wave 2026-12-05 accepted at `d089794` (11/11 gates) | section 3 |
| 2026-12-14 | Round 2: optional source and linked checks, AArch64 from Linear to assembly | progress/Round2-integration.md |
| 2026-12-24 … 29 | Round 3: seven lanes merged on `round3/integration`; raw text to image bytes on x86-64, AArch64 and ARM executables, audit of the statements | progress/Round3-integration.md, progress/Round3-audit.md |

## 11. In flight

As of 2026-12-29: round 3 is on the branches `round3/*`; nothing of it is
merged into `master`. Open on `round3/integration`: lane typed's update logs
(commits 45fd79e, bc2a7d8, 4d26d03) wait for lane c2c's order proof; see
Round3-integration.md section 7.

Nothing is in flight as of 2026-12-05. The 2026-11-03 wave (string-literal
numbering, Csmith campaign, upstream benchmarks, interpreter-mode regression,
documentation) was finished on branch `wave-2026-12-05`; see PROGRESS.md
"Wave 2026-12-05". The branch is local and has not been merged into `master`
or pushed.
