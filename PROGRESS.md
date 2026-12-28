# LCC Porting Progress & Handover

## Current state (2026-12-05) — read `docs/STATE.md` first

Accepted engineering candidate: `d089794` on branch `wave-2026-12-05`
(2026-12-05, 11/11 gates, 29/29 suites), receipt
`~/.local/share/lcc/receipts/wave1205-d089794-engineering`. It supersedes
`7b3f15a`. Nothing is in flight. Details: "Wave 2026-12-05" at the end of this
file and `docs/STATE.md` section 3. The 2026-11-03 text below is kept as
history.

## State on 2026-11-03 (historical)

`docs/STATE.md` is the one-page map (trust boundary, build/run/test, the
verification protocol, repository map, known gaps, timeline). This file is the
chronological log: newest wave first, the mission/protocol sections further
down, 131 continuation checkpoints from the parallel session, and the in-flight
wave at the very end.

Re-verified by the orchestrator on 2026-11-03 (`d845cf7`):

- full `lake build` green, 1,888 jobs; `lake build lcc` green (`lcc`, `clightgen`);
- `#print axioms` of `LCC.Compiler.transf_c_program_correct`,
  `separate_transf_c_program_correct` and
  `LCC.Complements.transf_c_program_preservation` = `[propext, Classical.choice,
  Quot.sound]`; the parser theorems `parser_safe`, `parser_complete`,
  `translation_unit_file_correct`/`_complete` standard too;
- `bash tests/run.sh`: 84/84 run matches, 46 byte-identical `.s`, 38 differing
  only in `__stringlit_N` numbering;
- escape scan `sorry|^axiom|native_decide|bv_decide` clean apart from comments;
- upstream regression 94/94 per `docs/progress/Wave134-UpstreamRegression.md`;
- kernel-receipt gate: `tests/ProofBoundary.lean` + `tools/check-proof-boundary.sh`.

Accepted engineering candidate: `7b3f15a` (2026-10-08, 11/11 gates), receipt
`~/.local/share/lcc/receipts/wave134-7b3f15a-engineering`; later commits are
documentation-only. Scope: x86-64 Linux, SysV ABI (`docs/production-readiness.md`).

In flight — see "Wave 2026-11-03 — IN FLIGHT" at the end of this file; do not
edit the owned files:

1. string-literal numbering fidelity (`Cfrontend/C2C.lean`, new `Lib/OCamlHashtbl.lean`);
2. Csmith differential campaign (`tests/csmith/`, `Cparser/*` glue,
   `X86/{Asmexpand,TargetPrinter}.lean`, `Backend/PrintAsm*.lean`);
3. upstream benchmarks + performance vs `ccomp` (`tests/benchmarks/`,
   `Backend/{XTL,Splitting,IRC,Regalloc}.lean`, `Driver/{Pipeline,Timing}.lean`);
4. interpreter-mode upstream regression (`Driver/Interp.lean`,
   `tests/interpreter-regression.sh`);
5. docs consolidation (`docs/STATE.md`, `README.md`, this section).

### Wave 134 (2026-10-08, scoped engineering acceptance complete)

Accepted candidate: `7b3f15a5c94d213274b18f6a2fb82dd273d2074b`, x86-64 Linux,
little-endian standard ABI, on the recorded host/toolchain. All 11 engineering
gates pass in one clean-commit run, exit status 0, completed at
`2026-10-08T03:08:09Z`. All 28 discovered suites have matching completion
records and nonempty logs. Parent independently verifies 10,160 artifact hashes,
84/84 corpus cases, 94/94 upstream cases, 84/84 debug cases, 168 exports,
twelve Coq checks, and the five standard theorem axiom sets. There are no open
engineering blockers within the documented scope. All nineteen Sol workers
are closed; no Astra worker was used.

Receipt: `~/.local/share/lcc/receipts/wave134-7b3f15a-engineering`.
Independent checks and explicit process status are adjacent `.verification.txt`
and `.exit-status.txt` files. Byte-identical independently installed binaries
remain at `~/.local/share/lcc/candidates/wave134-9400e0b/bin/`.
This is not all-architecture, GCC aggregate-ABI, hostile-input-isolation, or
public-distribution acceptance. Future source changes require a fresh complete
receipt; current documentation-only follow-up records the accepted commit
without relabeling it. See `docs/production-readiness.md` and the Wave134
integration receipt for operational and theorem boundaries.

#### Historical checkpoints before final acceptance

Latest source-aligned milestone: the bounded parser-certificate rebuild passes
all 73 leaf checks and the full 2,233-job library/executable build. The five
principal compiler axiom sets remain standard. The formerly timing-out
`floats.c` now compiles/links in 5.29 seconds and matches reference runtime
output/status. The new 100,132-token, 1,000-function regression compiles in
4.571 seconds and matches its independent arithmetic oracle; the near-EOF
malformed variant is correctly rejected in 0.757 seconds. Parser/lexer CLI
regressions pass. All nineteen original workers were explicitly GPT-5.6 Sol;
only original workers have been resumed for follow-ups. The complete upstream
rerun now passes **94/94** with the same 180-second limit, exact runtime output,
and stable compiler/source hashes. Final clean-commit engineering acceptance
remains pending.
Production readiness is not yet claimed.

The first clean-commit validator attempt at `9400e0b` is **rejected**, despite
its printed PASS: post-run verification found only 8 of 28 smoke suites ran.
A PTY subprocess consumed the while-loop's inventory stdin. The runner now
loads the inventory before execution, isolates child stdin, and requires an
exact successful-completion ledger. The expanded fault suite passes 50/50;
the old runner fails the new controls. The original receipt is preserved with
a sibling invalidation notice under `~/.local/share/lcc/receipts/`. Next:
checkpoint this fix and rerun every gate, independently checking all 28 suite
logs and the completion ledger before accepting a candidate.
The follow-up review also closed unchecked import-discovery/sorting failures
and missing local files in the proof scanner. Its six controls and all five
canonical axiom checks pass. The root build again passes 2,233 jobs.

#### Earlier intermediate status, before cursor validation

Candidate 2 milestone: full build passes 2,135 jobs, and all five principal
theorem axiom sets remain standard. All 84 corpus programs now match stdout
and exit status; the VM timeout is resolved (0.58 seconds normal compilation).
Generated native C showed graph reconstruction/coloring at every allocation
lookup; parent now materializes the colored graph once per round, including
configured and traced paths. Twelve additional upstream regression/benchmark
programs pass. All thirteen focused suites pass; assembly classification is
green with 46 identical and 38 constrained string-label-only differences.
Broader audits found three debug-corpus failures, default canonical export
replay failures, an ignored loaded PIC setting, and quadratic long-literal
printing. The two long-input quadratic paths now pass byte-exact executable
checks in about 2.5 seconds; PIC configuration/help are fixed and focused-green.
The debug fixes pass the full 84-case debug corpus; diagnostics color passes
real terminal/pipe checks. Canonical export now passes all 168 corpus emissions
and twelve real Coq typechecks, including representative prior failures.
The complete upstream regression runner passes 93/94 cases; `floats.c`
still times out after 180 seconds. Linear lexer scanning is implemented and
validated independently (118,914 tokens in 2.175 seconds), and the pre-parser
no longer copies its output array on every append. Integrated profiling then
exposed a second parser bottleneck: nested stream-tail closures plus linear
token-list indexing. Array lookup has an explicit semantic equality proof;
a proof-preserving quotient cursor is implemented by the resumed original
ProofAudit Sol worker. Its downstream generated-validator rebuild exhausted
memory when Lake launched the large proofs concurrently. Parent stopped that
owned build and recovered the host; serial rebuilding is now in progress.
A single affected validator passes in 36 seconds at about 10.2 GiB peak RSS.
No cached proof artifacts are substituted and no compiler timeout is raised.
The next serial attempt hit the 40 GiB virtual-memory cap in a single large
validator proof. Three safety predicates are now being split into 16 checked
state ranges each, joined by a proved coverage lemma; source-aligned build and
runtime validation remain pending. The build wrapper and release workflow now
need bounded proof scheduling and automatic leaf-certificate discovery.
Independent
readiness review found no checker bypass; its fail-closed scanner fixes and
negative allocator-oracle regression pass. Final clean-candidate engineering
gates remain pending. See
`docs/progress/Wave134-Integration.md` for hashes, exact trust boundaries and
all remaining gates. This is a validated integration milestone, not yet a
production-readiness claim.

User requested nineteen more GPT-5.6 agents and continued work toward a
production-ready CompCert replacement. Exactly nineteen managed workers were
launched with explicit `gpt-5.6-sol` and high reasoning; no Astra workers were
launched. Starting checkpoint `1be3c00` was clean. The immediate release target
is the existing x86-64 little-endian Linux standard ABI, not unimplemented
architectures. Production readiness remains unclaimed until explicit release
gates and compatibility work are complete.

Parent owns allocation subphase profiling, Pipeline/FrontendHook/Main/root
integration and checkpoints. Workers own disjoint heap/interval improvements,
pragma/attribute handoffs, driver options, interpreter rendering/runtime,
debug/export, corpus/harness, installation/release gates, allocation tracing,
diagnostics/printers/lexer/parser, and an independent proof-boundary gate.
Builds are serialized with `/tmp/lcc-wave134-build.lock`; logs and probes live
under `/tmp/lcc-wave134/`. The initial critical path is the measured allocator
oracle timeout for inlined VM `main`; checker replacement or relaxed timeouts
are not acceptable fixes.

First validated slice: exact corpus selection and typed exit/signal/timeout
receipts pass the expanded fake-compiler harness; twelve new ABI, varargs,
aggregate, floating, volatile, builtin and preprocessor cases match the
Wave133 binaries and upstream. This expands the corpus inventory to 84, but
does not establish a passing integrated 84-case run. Aggregate builds are
currently red while interval-set clients and allocation-trace proofs are
adapted. Staged install/package tests pass against the prior binaries; final
source-aligned executable validation remains pending.

### Wave 133 (2026-10-07)

Integration checkpoint: all 25 Sol workers have finished and the managed
workers are closed. `lake build LCC lcc clightgen` passes 2,133 jobs. The
fresh interpreter CLI, debug-info, export, driver, pipeline and harness smoke
suites pass. Export output is actually checked by installed Rocq/Coq 9.1.1.
Debug smoke now requires function, parameter and local-variable DIEs, not
only assembler line info. The 72-case corpus matches on 71 programs; `48_vm`
still times out at 180 seconds for both assembly and compile/link. This full
matrix uses the first integrated binary; the final debug-counter and All-mode
multi-input fixes have fresh targeted checks. The exact artifact boundary,
hashes, receipts and next steps are in `docs/progress/Wave133-Integration.md`.

The executable now runs explicitly bounded First/Random/All interpreter modes
with ordered callback output and typed early process exits. `-trace` level 2
is explicitly rejected, not silently approximated. Parent fixed builtin
expression callback capture exposed by the printf CLI regression. `-timings`
now uses per-pass CPU clocks; `LCC_PROFILE_PASSES=1` adds flushed diagnostic
boundaries. Profiling narrows the VM timeout to the allocation oracle for
`main` (atom `$71`), before that function's verified validator starts.
Frontend atom lookup verified the name; the allocator input includes inlining.

The debug collector now reaches debug-aware expansion and GNU DWARF emission.
Parent added the concrete target factory, builtin typedef dependencies, and
actual first-use `.file` numbering captured before printer cleanup. The
standalone audit notes retain their earlier snapshots, with parent updates at
the top. Dynamic target configuration is rejected unless it matches this
fixed x86-64 Linux/standard-ABI build. Ordinary lcc errors now return 2 and
command-line diagnostics are emitted/checked before executing the plan.
Stronger final tests exposed and fixed shared-counter handoffs: Dwarfgen now
starts at the collector's `next_id`, and DWARF labels consume the assembly
printer's actual fresh-label supply. Successful All exploration continues to
the next source; First/Random termination still exits the plan immediately.
Both cases are covered by multi-input interpreter tests. Seven focused shell
suites pass, including the new timing/assembly-equivalence smoke test.

Recovery checkpoints: `c1d0bdc` and `f402dcc`, followed by the final validation
checkpoint. All workers are closed. Next: profile inside register allocation
for the inlined VM `main` (splitting, XTL conversion/liveness, graph coloring,
spill rounds). Do not replace the verified allocation checker, weaken the
timeout harness, or assume the static heap audit proves the measured cause.

User requested 25 parallel GPT-5.6 Sol workers. Twenty managed Sol workers
and five standalone `codex exec --model gpt-5.6-sol` audit/validation workers
were launched; the managed agent cap remains twenty. No Astra workers were
launched. The starting nested repository checkpoint is `8f4e0b3` and was clean.

Priorities: locate the VM compile-time bottleneck using per-pass timing;
connect explicitly bounded interpreter execution and typed process exits;
complete cleanup/debug handoffs; close concrete parser, printer, allocator,
export, response-file and CLI gaps; expand the differential corpus. Parent
owns Pipeline/LCCMain, root imports, aggregate validation and checkpointing.
Workers own disjoint files and individual `docs/progress/Wave133-*.md` notes.
Standalone receipts/logs are under `/tmp/lcc-wave133/`. Focused Lake builds
are serialized by `/tmp/lcc-wave133-build.lock` to control memory use.

At wave start, the validated baseline was Wave132: 2,119 build jobs,
standard axioms only, and 65/66 corpus cases matching with `48_vm` timing
out. The integration receipt above supersedes that starting baseline.

First focused checkpoint: Cprint attribute escaping/separators, explicit
interpreter limit parsing/validation, immutable custom-attribute registration,
and allocator reserved-register filtering. Each changed module passed its
focused build; the combined Cprint/IRC/Driver rebuild passed 62 jobs. Runtime
interpreter wiring, pragma-to-allocator wiring and custom-registry threading
remain separate integration boundaries. Aggregate validation is pending while
other workers edit dependent modules.

### Wave 132 (2026-10-06)

Integration update: all 21 GPT-5.6 Sol workers have finished. The lexer
build-cost problem is resolved by preserving the legacy scanner and providing
an opt-in located-token API; its focused build now takes about three seconds.
`lake build LCC lcc clightgen` passes all 2,119 jobs. Strict checks for
LCCMain, FrontendHook, Pipeline, and Parse pass, as do the driver CLI,
pipeline dump/failure/debug-assembly smoke tests, backend self-test, and
fake-compiler harness self-tests. All three top-level preservation theorems
still have exactly the three standard axioms. The fresh 66-program corpus
completed: 65 match CompCert's exit status and stdout, while case 48 times out
at 180 seconds in both assembly and compile/link phases. The new layout and
300-element initializer case is byte-identical and exits 0. Full receipts,
binary hashes, and exact next steps are in `docs/progress/Wave132-Corpus.md`.
The corpus suite correctly exits nonzero for the VM timeout; it is not green.

Additional integrated work includes typed trace IO, clightgen timings and
temporary names, complete frontend debug-state retention, and a proved
`@[csimp]` binary implementation for inlining's formerly unary positive
addition. Existing proof equations remain unchanged.

Recovery: implementation is checkpointed in `0112e93`, `ad5cb0c`, and
`eabca7d`. Start the next wave with per-pass profiling of `tests/c/48_vm.c`,
then executable interpreter integration and the remaining Cleanup/debug
handoff. Do not regenerate parser validators or weaken the timeout/behavior
checks to make the corpus appear green. All 21 workers are closed.

User requested 21 parallel GPT-5.6 Sol subagents. Twenty managed workers and
one standalone read-only Sol audit worker were launched; the managed worker cap
is twenty. Assignments were disjoint: Regalloc; IRC; Elab; C2C; Pipeline and
FrontendHook; Interp; clightgen Runtime; Lexer; Preparser/Parse/ErrorReports;
PrintCsyntax; Cprint; TargetPrinter; PrintAsm; Unblock; Cutil; Splitting/XTL;
Positive performance; differential harness; debug adapters; ExportClight and
ExportBase; independent compiler trust audit. The orchestrator owns root
imports, LCCMain, aggregate builds, integration, and checkpoint records.

The starting tree contains substantial uncommitted work from earlier
sessions, including the 65-program corpus and clightgen runtime. Preserve it.
The initial tracked diff and status were captured in
`/tmp/lcc-wave132/preexisting.patch` and `preexisting-status.txt`. New workers
write their individual receipts to `docs/progress/Wave132-*.md`.

First verified Wave 132 checkpoint: PrintCsyntax escaping/initializer rendering,
Splitting/XTL map effect ordering, and TargetPrinter Cygwin inline-assembly
reference collection. Each changed module passed focused Lake builds and
strict direct elaboration. The three top-level compiler preservation theorem
axiom checks still report only `propext`, `Classical.choice`, and `Quot.sound`.
The aggregate tree is not yet green: its initial build failed in the
pre-existing Elab totalization work, and the remaining workers are active.

Second verified Wave 132 checkpoint: a combined focused build passed all
114 jobs for IRC, Regalloc, PrintAsm, Splitting, Cutil, Cprint, Elab, Unblock,
C2C, Interp, the debug adapters, and both changed export serializers. This
includes the repair of Elab's pre-existing build failures, total parallel-move
scheduling, source-accurate struct/bitfield layout, source-derived Unblock
budgets, explicit declaration/debug callbacks, platform-aware DWARF spelling,
and generated Clight temporary names. The top-level audit is saved in
`docs/progress/Wave132-TrustAudit.md`.

Aggregate/native integration is still pending. The first native build was
intentionally stopped when the in-flight Lexer change consumed more than
17 GB during elaboration/code generation; its worker is reducing that change.
The failed command was `lake build lcc clightgen`; the diagnostic was
`LCC.Cparser.Lexer: Lean exited with code 143`, recorded in
`/tmp/lcc-wave132/native-build.log`. Do not treat the older cached executable
as validation of the current Pipeline or Runtime sources.

**Purpose:** living handover document. Any agent (or fresh Claude session) must be
able to resume the port from this file alone. Updated and committed after every
wave. If you are a fresh session: read this file, README.md, and
`~/.claude/projects/-home-degen2/memory/lcc-lean-c-compiler.md`, then continue
the protocol below.

## The mission (user mandate, 2026-07-28)

Port ALL of CompCert (Coq checkout at `~/lcc`, x86_64 target) to Lean 4 in this
repo, fully automated: run waves of 3–5 parallel subagents on disjoint files,
verify + integrate + **git commit after every wave**, update this file, launch
the next wave. Continue until the whole compiler + proofs are ported (final
target: `transf_c_program_correct` in Lean) or the user interrupts. Speed is
the priority; the 15-agent-per-wave guideline may be exceeded when tasks are
genuinely disjoint.

## Protocol per wave

1. When wave agents finish: `~/.elan/bin/lake build` (full), fix small
   integration issues directly (bigger breakage → dedicated fix-agent).
2. Audit: `grep -rn "sorry\|^axiom\|native_decide\|bv_decide" LCC/` must stay
   empty, and `#print axioms LCC.Compiler.transf_c_program_correct` must list
   only `propext, Classical.choice, Quot.sound`.
3. Update the status table below + README table; `git add -A && git commit`
   (message: wave summary; keep the Co-Authored-By/Claude-Session trailer
   convention from `git log`).
4. Launch next wave from the queue below (adjust from agent reports — agents
   discover corrections, e.g. missing deps; fold their reported TODOs into the
   queue). Every agent prompt must include the boilerplate below.
5. Schedule a fallback wakeup (~30 min) in case notifications are lost.

## Agent prompt boilerplate (include in every spawn)

- Project: /home/degen2/lcc/lean-c-compiler, Lean 4.32.1, lake. Coq source of
  truth: /home/degen2/lcc. Mathlib (v4.32.1) is a dependency since 2026-08-23
  (user decision) and may be imported by `LCC/Flocq/Reals/*` and other
  reals-side files; the computable kernel files (`LCC/Flocq/Binary.lean`,
  `Round.lean`, `Bits.lean`, `Lib/IEEE754_extra.lean`, `Lib/Floats.lean`) and the
  compiler proper stay Mathlib-free.
- Style: namespace LCC, CompCert names kept, every def/theorem doc-commented
  with its .v counterpart, Coq Z→Lean Int. Read 2–3 existing modules first.
- NO `sorry`, NO axioms, NO `native_decide`, NO `bv_decide`: fully prove or drop
  with `-- TODO(<topic>)` comment. Acceptance test is `#print axioms` on the
  main theorems: only `[propext, Classical.choice, Quot.sound]`.
- Build own module: `~/.elan/bin/lake build LCC.<Module>`; on lake lock
  contention (parallel agents) sleep a few seconds and retry. Iterate to green.
- Edit ONLY your assigned file(s) + your import line in LCC.lean (re-read
  LCC.lean immediately before editing; preserve other agents' lines).
- **On completion, write `docs/progress/<Module>.md`**: what's ported/proved,
  what's TODO with reasons, gotchas for the next agent on this file. (Distinct
  file per agent — never edit a shared progress file.)
- Do not git commit (the orchestrator commits).

## Status (2026-08-19 — final frontend/driver integration checkpoint)

The tree now contains more than 200,000 Lean lines and 4,800 named
theorem/lemma/remark declarations.  The forbidden-declaration scan remains
empty on the current checkpoint set.  The frontend proof modules
(`SimplExprproof`, `SimplLocalsproof`, `Cshmgenproof`) are at EOF and imported
via `LCC.lean`, and `LCC.Driver.Compiler` now includes:
`transf_c_program_match`, `transf_c_program_correct`, and
`separate_transf_c_program_correct`.
This checkpoint is package-and-commit ready.

Completed and imported:

- the common semantic foundation (memory, global environments, events,
  linking, small-step simulations, behaviors, determinism, separation);
- all executable backend IRs and passes from Cminor/CminorSel through x86 Asm;
- the backend correctness chain through RTLgen, optimization, allocation,
  linearization/stacking, and Mach-to-Asm generation;
- the x86 smart-constructor stack and its proof modules;
- frontend C types/operators/syntax, Csem/Cstrategy/Cexec, Clight/Csharpminor,
  initializers, SimplExpr/SimplLocals/Cshmgen/Cminorgen, Ctyping, and the
  completed Cminorgen proof;
- `Driver.Compiler` executable whole-program pipeline plus generic optional
  pass/link/simulation infrastructure.

Current frontier:

1. No active proof-module frontier remains.
2. Pre-experiment hardening: final aggregate/hygiene checks and commit packaging.

Exact next integration sequence:

1. rerun full aggregate checks on this committed checkpoint;
2. run the final hygiene sweep (`git diff --check`, `sorry/axiom/unsafe` scan);
3. add and commit this checkpoint; then push to the configured remote branch for experimentation.

## Gotchas (accumulated)

- `Empty` and `Float32` clash with core Lean names → `.Empty` dot-patterns,
  `Float32'`.
- This CompCert revision (a354849): `xtype` not `rettype`; size_chunk/align_chunk
  are in Memdata.v not AST.v; MemoryChunk includes Mbool.
- Archi stub (`Archi.ptr64 := true`, `Ptrofs := BitVec 64`) lives in AST.lean
  with TODO(archi) — replace with real LCC/Archi.lean when porting x86 Op.
- Proof-pattern that crushes trie/case-explosion goals:
  `induction i generalizing m <;> cases m <;> simp_all [defs]`; also
  `fun_induction`, bit-level `BitVec.eq_of_getLsbD_eq` + `omega`.
- Coq's `Z.div` is floor-div; Lean `Int./` is Euclidean — equal for positive
  divisors (Coqlib.lean documents this).
- lake builds by parallel agents contend on a lock — sleep/retry loops work.

## Usage-outage recovery

Everything needed to resume is in: this file, README.md, docs/progress/*.md,
in-file `-- TODO` comments, and git history (commit after every wave — check
`git log` and `git status` for a possibly-uncommitted in-flight wave).

## Audit 2026-08-23 — the sorry/axiom scan was not sufficient

An independent check of the 2026-08-19 checkpoint confirmed the good news: `#print
axioms LCC.Compiler.transf_c_program_correct` shows **no `sorryAx`**. The top-level
theorems are genuinely proved, and the `*Oracle` / `*Heuristic` typeclasses are
`Type`-valued data (faithful stand-ins for CompCert's OCaml-realized `Parameter`s),
not propositional assumptions smuggled past the grep.

But the protocol's step-2 gate — `grep -rn "sorry\|^axiom"` — **cannot see
`native_decide` or `bv_decide`**, and 25 such axioms reach the top-level theorem:

| Site | Count | Reaches top theorem |
|---|---|---|
| `LCC/X86/ConstpropOpproof.lean` (float ×2 lemmas) | 10 | yes |
| `LCC/Common/Globalenvs.lean` (`store_zeros_read_as_zero`, 1 site) | 11 axioms | yes |
| `LCC/X86/SplitLongproof.lean` | 6 | not observed |
| `LCC/X86/{SelectOp,SelectLong,SelectDiv}proof.lean` | 1 each | yes |
| `LCC/Backend/Constpropproof.lean` | 1 | yes |

These trust native compiler evaluation rather than the kernel — a materially larger
TCB than CompCert's Coq proof, which uses no such escape. **Amend the step-2 gate to:**

    grep -rn "sorry\|^axiom\|native_decide\|bv_decide" LCC/

and treat `#print axioms LCC.Compiler.transf_c_program_correct` as the real
acceptance test: it should list only `propext, Classical.choice, Quot.sound`.

Also found missing, despite the "complete" checkpoint: `driver/Complements.v` (11
results, incl. `transf_c_program_preservation` — the behaviour-level statement of
correctness) and `lib/IEEE754_extra.v`. Confirmed NOT missing, merely merged
elsewhere: `Archi` (into `Common/AST.lean`), `Asmgenproof0` (into
`X86/Asmgenproof.lean`), `Memtype` (into `Common/Memory.lean`).

### Wave 2026-08-23 — COMPLETE (5/5 landed)

**All 25 native-evaluation axioms are gone.** Verified independently by the
orchestrator, not merely reported by agents:

    'LCC.Compiler.transf_c_program_correct' depends on axioms:
      [propext, Classical.choice, Quot.sound]
    'LCC.Compiler.separate_transf_c_program_correct' depends on axioms:
      [propext, Classical.choice, Quot.sound]
    'LCC.Complements.transf_c_program_preservation' depends on axioms:
      [propext, Classical.choice, Quot.sound]

Those three are Lean's standard axioms. `LCC/Driver/Compiler.lean` was NOT touched
by this wave, so the footprint got clean by fixing proofs, not by restating goals.
Full build green (144 jobs); repo-wide scan for
`sorry|axiom|native_decide|bv_decide` is empty.

Landed:
- `Globalenvs.store_zeros_read_as_zero` — 11 axioms. Coq closes these 11 chunk
  cases by plain conversion; the port had reached for the native evaluator where
  a kernel `rfl` sufficed.
- `ConstpropOpproof` — 10 axioms. **Root cause worth remembering:** `Pos.ofNat2`
  (`LCC/Flocq/Bits.lean`) is defined by well-founded recursion, so it compiles to
  `WellFounded.fix` and the kernel cannot reduce `Pos.ofNat2 (2^52)` — `whnf`
  sticks on the opaque `Acc.rec`. Plain `decide` does not merely get slow there,
  it fails. Fix: represent mantissas as structural shifts so no big literal ever
  enters a proof term. Any future big-literal float goal hits this same wall.
- 9 `bv_decide` sites across `SplitLongproof` + three `Select*proof` — replaced by
  a real reconstruction of CompCert's `Z_one_bits` summation argument as induction
  on prefix length over `BitVec`.
- `Constpropproof.transf_ros_correct` — 1 axiom; `I64.eq_true` already existed.
- **`LCC/Driver/Complements.lean` (NEW)** — all 11 results proved, none dropped,
  statements faithful to `driver/Complements.v`, oracles taken as section
  `variable [...]` binders (NOT locally-declared instances, which would have
  pinned the result to a degenerate compiler).
- **`LCC/Lib/IEEE754_extra.lean` (NEW)** — honest partial: 21 CompCert decls fully
  proved; `Bexact_inverse_correct` partial; **51 dropped**, grouped under 9
  `-- TODO(flocq-reals)` comments. A raw TODO count therefore understates the
  remaining work ~5x.

### Wave 2026-08-23b — cleanup wave COMPLETE (3/4; MenhirLib agent died on session limit, relaunching)
- Behaviors sections rehomed: Complements.lean 1053 -> 338 lines; bigstep lemmas now
  stated against Smallstep.BigstepSemantics as Behaviors.v does (more faithful).
- one_bits consolidation: foldr_bits_all + helpers public in Integers.lean;
  I32.one_bits_decomp / I64.one_bits'_decomp close the old TODO; three Select*proof
  files are one-line applications. Left on the table: SelectLong.lean:283 private
  one_bits' can be re-pointed at I64.one_bits'.
- Float dedupe: FloatConv's binary_round_aux_exact/shr_fexp_exact de-privatised
  (note: they live in namespace Float32' — consider rehoming); ConstpropOpproof
  duplicates deleted; Floats.from_parsed/exact_inverse defined via
  Bparse/Bexact_inverse (IEEE754_extra now in the root import graph);
  SelectDiv.exact_inverse re-pointed at the shared def.
- POLICY CHANGE (user, 2026-08-23): Mathlib is now ALLOWED. Being integrated at tag
  v4.32.1 (matches pinned toolchain). The real-number layer for flocq-reals TODOs
  builds on Mathlib's reals; Mathlib's own FP theory remains unusable for our purposes.
- Parser plan: Parser.v (40,866 lines) is generated data whose proofs are two
  VM-checked validator booleans + two applications of parse_correct/parse_complete.
  Lean has no VM-checked kernel cast, so either the validators must stay kernel-
  reduction-friendly or we accept exactly two quarantined native_decides there.
  Decide when the interpreter wave lands.

### Wave 2026-08-24 — parser foundations + reals substrate COMPLETE
(Both agents died once at a session limit and were resumed from their partial
files; salvage worked — brief the resumption with exact per-file state.)

- **MenhirLib foundations** (7 files, all green, zero drops): Alphabet, FSetAVL
  (genuinely required — Coq's Validator_complete instantiates FSetAVL/FMapAVL;
  bare-AVL, soundness-only, kernel-fast), Grammar, Automaton, Validator_classes,
  Validator_safe, Validator_complete, plus Cparser/Cabs (string:=String,
  char_code:=Nat, loc:={filename,lineno}; `attribute'` for the keyword clash).
  Coq derives validators via IsValidator typeclass search + Hint Extern; Lean
  writes is_safe/is_complete out with the derivation's computational shape and
  proves soundness directly (mapping table in Validator_*.lean headers).
  KERNEL-REDUCIBILITY VERIFIED: zero WellFounded/termination_by in the tree;
  toy automata validate end-to-end by `rfl` (orchestrator reproduced).
  safe_is_validator / complete_is_validator: [propext, Quot.sound].
- **Flocq/Reals substrate** (7 files over Mathlib ℝ, all green): Zaux (needed
  slice), Raux 130/168, Defs 12/12, Round_pred 29/78 (DN/UP/N core),
  Float_prop 32/36, Generic_fmt COMPLETE minus 4 (incl. full monotonicity
  family, all five round_*_pt theorems, Znearest theory, Inclusion section),
  FLT/FLX/FIX 42/65 (minus ulp/succ/pred/NE, queued). Every drop has a
  TODO(flocq-reals). Docs: docs/progress/Flocq-Reals-substrate.md has the
  per-file tables, the Mathlib mapping contract, and the B2R-wave briefing.
- export/ defs landed earlier in the wave (commit 7086cf2).
- Full build: 1,155 jobs green (Mathlib now in the closure). Top-level
  theorems unchanged: [propext, Classical.choice, Quot.sound].

### B2R-wave risks (from the substrate agent, keep in the next briefs)
1. mag 0 = 1 here vs unspecified in Coq — reorganize Binary.v proofs that
   destruct mag before the x ≠ 0 hypothesis; do not transcribe.
2. The Zdigits bridge (generic radix vs kernel's Pos.digits2) crosses the
   canonical_mantissa ↔ canonical equivalence; Digits.v port is the
   schedule risk — do it FIRST in the next wave.
3. unfold-round/F2R proofs are defeq-brittle across Mathlib bumps — use the
   helper lemmas (round_eq_fexp, Znearest_eq_DN/mid/UP, ...).

### Queue for the next wave
1. Move the four behaviour sections (`BACKWARD_SIMULATIONS`, `ATOMIC`,
   `INF_SEQ_DECOMP`, `BIGSTEP_BEHAVIORS`) out of `Complements.lean` into
   `LCC/Common/Behaviors.lean` — they were missing from it entirely and are not
   Complements-specific. Mechanical move.
2. Lift `foldr_bits_all` + 3 helpers into `LCC/Lib/Integers.lean` (currently
   duplicated privately in three `Select*proof` files); closes the existing
   `TODO: one_bits_decomp` at `Integers.lean:1586` and collapses each
   `one_bits*_decomp` to one `exact`.
3. De-privatise `binary_round_aux_exact` / `shr_fexp_exact` in
   `LCC/Flocq/FloatConv.lean`; delete the duplicates in `ConstpropOpproof.lean`.
4. Close `Floats.lean:519,735` (`from_parsed`, `exact_inverse`) with the new
   `Bparse` / `Bexact_inverse`; `X86/SelectDiv.lean:291` duplicates the latter.
5. Decide the `flocq-reals` question: 51 IEEE754_extra decls and the `B2R`
   conjuncts of `Bexact_inverse_correct` need a real-number layer. Options are a
   quarantined axiom set per `docs/flocq-strategy.md`, or relaxing the no-Mathlib
   policy for this corner. **User decision — do not pick unilaterally.**

Gotchas recorded this wave: `cases` fails on the coinductive `Forever*` predicates
unless `step`/`ge` are free variables (use the `foreverSilent_inv` helpers);
`by_contra`/`push_neg` are Mathlib — use `Classical.byContradiction`.

### Waves 2026-08-29/30 — Flocq reals + MenhirLib complete (all committed)
Per-wave detail is in docs/progress/*.md (file named in parentheses):
- Flocq Digits + kernel digit bridge `Zdigits2_Zdigits` (Flocq-Digits.md).
- Flocq Ulp 100% and Round_NE 100%, incl. the Rnd_NG half of Round_pred
  (Flocq-Ulp-RoundNE.md).
- Flocq Calc layer complete: Bracket, Operations, CalcRound, CalcDiv, CalcSqrt
  (Flocq-Calc.md; the file also lists the bridges promised to the B2R wave).
- MenhirLib complete: Interpreter, Interpreter_correct, Interpreter_complete,
  Main incl. `parse_complete` + `unambiguity` (MenhirLib-interpreter.md,
  MenhirLib-complete.md).
- B2R wave 1: `LCC/Flocq/Reals/BSN.lean` — SF2R/B2R, generic_format_B2R,
  shr_truncate, binary_round_aux_correct, binary_round_correct,
  binary_normalize_correct, BofZ_correct (Flocq-BSN.md §4 = frontier).
- Coverage note: `flocq/Prop/*` (Sterbenz, Relative, …) are only used by
  Flocq-internal proofs that LCC re-derives differently; FIX/FLX live in
  FLT.lean; Calc/Div,Sqrt are CalcDiv/CalcSqrt; BinarySingleNaN is BSN.lean.

### Wave 2026-08-30/09-04 — the generated C parser (Parser-translation.md)
`tools/translate_parser.py` translates the 40,866-line menhir-generated
`cparser/Parser.v` into `LCC/Cparser/Parser_tables1..7.lean` (47k lines, all
green in <1 min total) and `LCC/Cparser/Parser.lean` (automaton, 13 validator
conjuncts each closed by `decide +kernel` — ordinary kernel reduction, no
axioms — `translation_unit_file` + correctness/completeness theorems).
Representation change that made it feasible: `noninitstate := Fin 664`, all
state-keyed tables as balanced `if n < k` trees, state sets as bitmasks
(rationale + measurements in the doc). Cabs.lean `Tenum` fixed to Coq's
left-nested product. The agent died before building Parser.lean; the
orchestrator is running that build now (2026-09-04) — expected ~10–15 min,
~16 GB peak. `Parser.v` is the last `.v` file of cparser/; the lexer and
Elab are OCaml (unverified) in CompCert too.

### Wave 2026-09-04/05 — COMPLETE: BSN arithmetic, IEEE754_extra reals, Round_odd, verified C parser
All landed, full build green (1,723 jobs), repo scan for
`sorry|axiom|native_decide|bv_decide` empty, and (orchestrator-verified)
`transf_c_program_correct`, `separate_transf_c_program_correct`,
`transf_c_program_preservation` at `[propext, Classical.choice, Quot.sound]`.

- `LCC/Flocq/Reals/BSN_Arith.lean` (956 ln): shr_limit, Bmult_correct(_aux),
  Fplus_naive_correct, sign_plus_overflow, Bplus_correct, Bminus_correct,
  Bplus/Bmult_commut. Nothing dropped. (Flocq-BSN-Arith.md)
- `BSN_DivSqrt.lean` (520 ln): Bdiv_correct(_aux), Bsqrt_correct(_aux); the
  shared SF2B-transport lemmas (is_nan/is_finite/Bsign/B2SF_SF2B,
  B2R_build_nan, B2SF_of_is_nan) live HERE — Arith and Compare import it.
  Coq's use of Prop/Relative.v was replaced by a direct bound. (…-DivSqrt.md)
- `BSN_Compare.lean` (734 ln): B2R_Bopp/Babs, Bcompare_correct, Beqb/Bltb/
  Bleb_correct, Bfma_correct, Bone, Bmax_float, Bnormfr_mantissa. Unported
  on purpose (CompCert never uses them): Bnearbyint, Btrunc, Bldexp, Bfrexp,
  Bulp, Bsucc, Bpred. (…-Compare.md)
- `LCC/Lib/IEEE754_extra_reals.lean` (1,110 ln, 38 decls) +
  `IEEE754_extra_reals2.lean` (655 ln, 9 CompCert decls): every dropped
  IEEE754_extra declaration except the Round_odd family. (IEEE754_extra-reals*.md)
- `LCC/Flocq/Reals/Round_odd.lean` (907 ln, all 40 decls of Prop/Round_odd.v)
  + `LCC/Lib/IEEE754_extra_odd.lean` (round_odd_flt/fix, Zrnd_odd_int' — the
  prime because Flocq's own Zrnd_odd_int is a different lemma — and
  BofZ_round_odd). **IEEE754_extra.v is now 100 % ported.** (Flocq-Round_odd.md)
- **The verified C parser is built.** Parser-translation.md has the full
  story: the single-module design was OOM-killed at 58 GB; now one module per
  validator conjunct (`Parser_v_*.lean`), and `is_non_terminal_closed` alone
  needed a further state-range split (16 chunks, `Validator_complete_split.lean`
  provides the `forallb_items`/`&&` factoring and the glue theorem). Per-chunk
  cost 1.3–1.8 min, 13–19 GB. `parser_safe`/`translation_unit_file_correct`:
  `[propext, Quot.sound]`; `parser_complete`/`_complete`: standard three.
  `import LCC.Cparser.Parser` is in LCC.lean. Emitter: `tools/translate_parser.py`.
  **Never build the parser closure with default `lake` parallelism** — two
  heavy modules at a time is the limit on 62 GB (drivers in the doc).
- In flight at commit time: `LCC/Lib/Floats_reals.lean` (real-valued half of
  lib/Floats.v; agent fixing 5 build errors; NOT wired into LCC.lean yet).

Wave lessons: (1) agents die at session limits mid-file — always build the
orphaned file yourself first; twice the file was already green or one fix
away. (2) Sibling agents duplicate helper lemmas (SF2B transport, B2R_of_is_nan)
and only the root build catches it — dedupe toward one owner file.
(3) `decide +kernel` memory is per-process, not per-declaration: split modules.

### Follow-ups 2026-09-05 (commits 350b80b, c55b6a3, 0fb21cc)
- Cleanup: FloatConv's generic rounding lemmas rehomed to `LCC.Flocq`;
  `SelectLong` uses `I64.one_bits'`; X86 proof files lost their private
  copies (cleanup-2026-09-05.md). README rewritten: status, module table,
  coverage audit of every `.v` without a same-named `.lean`.
- Flocq substrate markers closed (+71 decls; Flocq-Reals-markers.md). Two
  precise markers remain: `Rnd_NG_unique`, and 11 FLX/FLT ulp/succ/pred
  exact-shift lemmas that need Ulp above FLT.
- `LCC/Lib/Floats_reals.lean` green and wired (53 public theorems;
  Floats-reals.md). 5 `TODO(floats-wave4)` items need `IEEE754_extra_odd`
  — agent in flight at commit time.
- Full build 1,724 jobs; standard axioms throughout.

### 2026-09-05 wrap-up (commits b3882ae, 91cd19a, and this one)
- Archi module (`LCC/X86/Archi.lean`), stray "move to" markers closed;
  `FLT_ulp.lean` closes the last substrate markers; the 17 discharged
  IEEE754_extra TODOs are now `PORTED(...)` pointers.
- `Floats_reals.lean` complete: all 47 real-valued lib/Floats.v theorems
  proved (58 public theorems incl. aliases), round-to-odd family via
  `IEEE754_extra_odd`. Needs `Mathlib.Data.Int.Bitwise` (core has no Int
  bitwise ops). Gotchas in Floats-reals.md §4 (`exponentiation.threshold`
  for `2^1024` in norm_num; `BitVec.toNat_add_of_lt` avoids the kernel
  deep-recursion trap).
- **`grep -rn "TODO(" LCC/` is EMPTY.** Full build 1,733 jobs; standard
  axioms on the top-level theorems and every spot-checked new declaration.

### State of the port (2026-09-05)
Every `.v` of CompCert's x86_64 build that has proof content is ported
(README "Coverage" table explains the remaining basename mismatches), with
Flocq's real theory and the verified parser included. What is NOT Lean:
the OCaml parts of CompCert (lexer/pre-parser, Elab, C2C, the assembler
printer, the driver) — CompCert does not verify them either.

## Phase 2 (user decision 2026-09-06): port CompCert's OCaml so LCC runs end to end

The user wants "literally a C compiler at the end of the day": everything
CompCert does in OCaml (because Coq extracts to OCaml) gets written in Lean,
so `lake exe lcc file.c` works. This is UNVERIFIED GLUE, exactly as in
CompCert; the verified core is untouched. ~30k lines of OCaml, ~18k on the
critical path. File headers say "Port of <X>.ml (OCaml, unverified in
CompCert too)". Glue rules: pure Lean, `partial def` OK, no sorry/axiom/
native_decide/bv_decide, OCaml names kept, doc-comment ↔ OCaml counterpart,
mutable OCaml state → StateM/Except, one docs/progress/<X>.md per file group.

Pipeline (CompCert `driver/Frontend.ml`, `cparser/Parse.ml`, `driver/Driver.ml`):
`gcc -E` → Lexer (Lexer.mll) → pre-parser (pre_parser.mly, classifies
identifiers) → verified `translation_unit_file` → Elab (Cabs → C AST) →
Unblock → [SwitchNorm] → [PackedStructs] → [StructPassing] → Rename →
C2C (C AST → Csyntax) → verified `transf_c_program` (oracles: Regalloc,
RTLgenaux, Selectionaux, Linearizeaux, Inliningaux, …) → Asmexpand →
PrintAsm/TargetPrinter → `as`/`ld`.

### Wave OC-1 — IN FLIGHT (7 agents, disjoint new files)
1. `LCC/Cparser/Lexer.lean` ← Lexer.mll (interface: `LCC/Cparser/Pretoken.lean`,
   written by the orchestrator: `PreToken = tok Parser.token | name id loc`).
2. `LCC/Cparser/Preparser.lean` ← pre_parser.mly + Lexer.mll's context machinery;
   `classify : List PreToken → Except String (List Parser.token)`.
3. `LCC/Cparser/{C,Diagnostics,Machine,Env,Cutil,Ceval}.lean` ← C.mli, Diagnostics,
   Machine, Env, Cutil, Ceval (foundation for Elab/C2C).
4. `LCC/Backend/{XTL,Splitting,IRC,Regalloc}.lean` + `instance RegallocOracle`.
5. `LCC/Backend/{RTLgenaux,Selectionaux,Linearizeaux,Inliningaux}.lean`,
   `LCC/Common/{Switchaux,Sections}.lean`, `LCC/X86/{CBuiltins,Machregsaux}.lean`,
   `LCC/Driver/Clflags.lean` + the instances of every oracle typeclass.
6. `LCC/Backend/Asmexpandaux.lean`, `LCC/X86/Asmexpand.lean`.
7. `LCC/Backend/{PrintAsmaux,PrintAsm}.lean`, `LCC/X86/{PrintOp,TargetPrinter}.lean`.

### Wave OC-2 (after OC-1; depends on 3)
- `Elab.lean` ← Elab.ml (3,360 lines; may need 2 agents by section: declarations/
  types vs expressions/statements, agreed interface first).
- Transformations: Unblock, SwitchNorm, PackedStructs, StructPassing, Rename,
  Cleanup, Cflow, Checks, Transform (cparser/*.ml).
- `LCC/Cfrontend/C2C.lean` ← C2C.ml (1,574) + CPragmas.

### Wave OC-3 — driver and end-to-end
- `LCC/Driver/{Driver,Frontend,Driveraux,Commandline,Configuration,Assembler,Linker}.lean`,
  `Main.lean`, `[[lean_exe]] lcc` in lakefile; `gcc -E`/`as`/`ld` via `IO.Process`.
- Differential testing against CompCert: **`~/lcc/ccomp` (CompCert 3.17) is built**
  (2026-09-06, `eval $(opam env --switch=default --set-switch) && make -j16 all`;
  rebuild the same way if needed). Use `ccomp -S`, and `-dparse -dc -dclight
  -dcminor -drtl -dltl -dmach -dasm` dumps, as stage-by-stage oracles for the
  Lean pipeline on `~/lcc/test/`.
- Optional later: Interp.ml (reference interpreter), debug/ (DWARF), export/ (clightgen),
  the Print* dumps for `-dclight` etc.

### Queue for the next wave (user decisions, do not pick unilaterally)
1. Unverified glue in Lean so `lake exe` can run end to end: a C lexer +
   pre-parser feeding `translation_unit_file`, an Elab (Cabs → Csyntax)
   pass, and an Asm printer. Large (Elab.ml alone is ~3k lines of OCaml);
   not part of the proof port.
2. Hygiene: 74 pre-existing linter warnings (unused simp args etc.) in
   `Flocq/Reals/*`, `IEEE754_extra_reals`, `Cparser/*`.
3. Parser build cost: `is_goto_past_state` (28 GB) and the 16 ntc chunks
   dominate; a `Nat`-keyed item map instead of AVL-with-`Comparable`
   could cut both, if ever needed.

### Continuation checkpoint 2026-09-06

Two disjoint OCaml-glue modules were added without touching the other
agent's in-flight OC-1 files or the shared `LCC.lean` import list:

- `LCC.Cparser.Cabshelper` ports `cparser/Cabshelper.ml`, including all
  specifier predicates and Cabs location extractors;
- `LCC.Backend.PrintRTL` ports `backend/PrintRTL.ml`, including all RTL
  instruction forms, builtin rendering, CFG ordering, and a pure
  `print_if` replacement.

Both modules build standalone; the root `lake build LCC` remains green.
They are intentionally not imported into `LCC.lean` until the OC-1 wave is
integrated, avoiding a concurrent import-list edit.

### Continuation checkpoint 2 (2026-09-06)

The next independent backend-diagnostics slice is also complete:

- `LCC.Backend.PrintAST` ports the shared type/chunk/external/builtin
  rendering helpers from `common/PrintAST.ml`;
- `LCC.Backend.PrintLTL` ports the LTL dump printer;
- `LCC.Backend.PrintMach` ports the Mach dump printer.

All three build standalone, and smoke tests produce the expected minimal
LTL/Mach function dumps. The files remain outside `LCC.lean` until the
in-flight OC-1 integration can update the shared import list safely.

### Continuation checkpoint 3 (2026-09-06)

The XTL diagnostic slice is complete:

- `LCC.Backend.PrintXTL` ports the register-allocation dump printer,
  including typed pseudo-registers, optional allocation annotations,
  liveness sets, parallel moves, builtins, and jump tables;
- the RTL, LTL, and XTL printers now explicitly sort CFG entries in
  CompCert's descending program-point order rather than depending on map
  traversal order.

Focused builds and a smoke test for allocated/unallocated XTL output pass.
The module remains outside `LCC.lean` until the in-flight OC-1 integration
can update the shared import list safely.

### Continuation checkpoint 4 (2026-09-06)

The independent Cminor diagnostics slice is complete:

- `LCC.Backend.PrintCminor` ports the Cminor expression, statement,
  function, global-variable, and initialization-data printer;
- C-like precedence/associativity and CompCert's identifier quoting rules
  are preserved, with formatter break hints rendered as deterministic text;
- focused compilation and a smoke test over a small Cminor program pass.

This file also remains outside `LCC.lean` until the OC-1 integration can
update the shared import list without conflicting with the parallel agent.

### Continuation checkpoint 5 (2026-09-06)

The small JSON serialization helper is complete:

- `LCC.Backend.Json` ports `backend/Json.ml` as pure string functions;
- its mutable generated-ID counter is represented by `StateM`, with a pure
  `run` helper for callers that want a fresh counter;
- focused compilation and JSON object/array/counter smoke tests pass.

It is not yet wired into `LCC.lean`, preserving the parallel agent's shared
import-list ownership.

### Continuation checkpoint 6 (2026-09-06)

The next C-front-end diagnostic slice is complete:

- `LCC.Cfrontend.PrintCsyntax` ports Csyntax declarations, expressions,
  statements, functions, globals, composites, and initialization data;
- its mutable C2C naming facts are represented by explicit `PrintConfig`;
- focused compilation and expression/declarator/function smoke tests pass.

It remains outside `LCC.lean` until the shared OC-1 integration point is
safe to update.

### Continuation checkpoint 7 (2026-09-06)

The Clight diagnostic family is now covered:

- `LCC.Cfrontend.PrintClight` ports the Clight printer for both Clight1 and
  Clight2, including temporaries, structured control flow, globals, and
  composite declarations;
- it reuses the Csyntax declarator and string-initializer helpers while
  keeping naming and literal facts explicit;
- focused compilation and a small function smoke test pass.

The new frontend printers remain outside `LCC.lean` to avoid competing with
the parallel agent's integration work.

### Continuation checkpoint 8 (2026-09-06)

The C intermediate-AST diagnostic printer is now ported:

- `LCC.Cparser.Cprint` ports `cparser/Cprint.ml`/`.mli`, including C
  constants, declarators, precedence-aware expressions, initializers,
  statements, functions, composites, enums, pragmas, and programs;
- the OCaml formatter state and mutable debug switches are explicit Lean
  configuration, with deterministic pure `String` output;
- source-compatible aliases and a focused smoke test cover the public printer
  surface.

This file remains outside `LCC.lean`; the shared import list is still owned by
the parallel OC-1 integration work.

### Continuation checkpoint 9 (2026-09-06)

The frontend control-flow analysis is now ported:

- `LCC.Cparser.Cflow` ports `cparser/Cflow.ml`, including conservative
  return/fall-through analysis, loops, switch labels, gotos, `noreturn`
  calls, and the goto-label fixpoint;
- evaluator/type-unrolling services are explicit `Config` hooks, keeping
  this file disjoint from the parallel Cutil/Ceval foundation work;
- a structural fuel bound was verified on nested sequences and goto labels,
  and constant-condition loop smoke tests pass.

The module remains outside `LCC.lean` until the OC-1 import integration is
complete.

### Continuation checkpoint 10 (2026-09-06)

The first C-level declaration transformation is now ported:

- `LCC.Cparser.Cleanup` ports `cparser/Cleanup.ml`, collecting references
  through the full C AST, saturating externally visible roots, and removing
  unreachable globals;
- mutable `IdentSet`/debug state is represented by pure identifier-list
  threading and bounded structural recursion;
- smoke tests verify that a visible `main` retains a referenced static helper
  while dead static functions and variables are removed.

The module is disjoint from the parallel OC-1 files and remains outside the
shared `LCC.lean` import list.

### Continuation checkpoint 11 (2026-09-06)

The foundational C utility layer is now ported:

- `LCC.Cparser.Cutil` covers attributes, typedef unrolling, type
  compatibility/classification, machine-dependent sizes and layouts, C
  conversions, l-value/assignment predicates, constructors, substitution,
  and default initialization;
- OCaml exceptions and mutable configuration are represented by total,
  fuel-bounded pure Lean functions over the existing `Env` and `Machine`
  interfaces;
- focused semantic smoke tests cover typedefs, sizes, conversions, casts,
  struct offsets, null-pointer assignment, and default initializers.

The new file and its progress note are disjoint from the parallel agent's
files and remain outside the shared `LCC.lean` import list.

### Continuation checkpoint 12 (2026-09-06)

The generic C-to-C transformation framework is now ported:

- `LCC.Cparser.Transform` ports fresh temporary allocation, l-value
  binding, assignment/increment expansion, statement traversal, function
  temporary collection, and configurable program traversal;
- mutable temporary refs become explicit `TempState`/`TempM`, impossible
  operator cases return `Option`, and structural traversals use fuel;
- focused smoke tests cover temporary creation, expression expansion,
  statement/location preservation, and program order.

### Continuation checkpoint 13 (2026-09-06)

The C front-end checking layer is now ported:

- `LCC.Cparser.Checks` covers source-ordered AST folds, evolving-environment
  program traversal, unknown-attribute diagnostics, unused-variable checks,
  non-stack-local analysis, safe-expression analysis, and non-linear
  conditional diagnostics;
- diagnostic effects are explicit `Diagnostics.Diag` computations, while the
  initial environment and branchless-codegen flag are explicit in
  `CheckConfig`;
- focused smoke tests produce the expected unknown-attribute, unused-variable,
  and non-linear-conditional warnings, plus identifier-set results.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 14 (2026-09-06)

The switch-normalization pass is now ported:

- `LCC.Cparser.SwitchNorm` normalizes structured switches and lowers
  unstructured switches with generated labels, case dispatch, end labels,
  and loop-sensitive break substitution;
- the OCaml global label counter and diagnostics side effects are explicit
  `LabelState`/`SwitchM` and `Diagnostics.Diag` state;
- focused smoke tests cover structured normalization, unsupported
  unstructured-switch diagnostics, and the enabled lowering path.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 15 (2026-09-06)

The compile-time C evaluator is now ported:

- `LCC.Cparser.Ceval` covers signed/unsigned 64-bit constant arithmetic,
  normalization, casts, `sizeof`/`alignof`, conditional expressions, and
  the public `integer_expr`/`constant_expr` helpers;
- ISO C constant-initializer, constant-expression, and lvalue recognition
  is implemented with explicit environment lookup and bounded recursion;
- focused semantic smoke tests cover integer wrapping, signed and unsigned
  division, string-to-pointer constants, and static versus automatic
  lvalue recognition.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 16 (2026-09-06)

The C identifier-renaming pass is now ported:

- `LCC.Cparser.Rename` covers builtin/public-name reservation, collision-free
  renaming, and identifier rewriting across the complete elaborated C AST;
- explicit rename state replaces OCaml's persistent maps and global builtin
  refs, with `programWithInitial` available for the eventual driver while the
  source-shaped `program` API remains available;
- focused smoke tests cover public and builtin collisions, parameter/local
  scope threading, and rewritten variable references.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 17 (2026-09-06)

The Cminor if-conversion heuristic layer is now ported:

- `LCC.Backend.Selectionaux` covers operation/expression costs, branch-cost
  criteria, x86-64 conditional-move support, successor-pattern detection,
  and the flag-dependent optimization heuristic;
- explicit `Config` replaces the OCaml global if-conversion flags, while
  impossible assertion branches are totalized as zero-cost fallbacks;
- focused smoke tests cover costs, CminorSel pattern recognition,
  optimization criteria, and the enabled/disabled/branchless flag paths.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 18 (2026-09-06)

The C block/initializer simplification pass is now ported:

- `LCC.Cparser.Unblock` lowers scalar, array, struct, and union initializers;
  removes block declarations; and collects generated local/global variables;
- compound literals are expanded with explicit state for fresh identifiers,
  declaration accumulators, scope IDs, and optional debug annotations;
- `Config` and `programWithDebug` expose the initial environment, fresh-name
  seed, `-g` behavior, and debug scope events without mutable global refs;
- focused smoke tests cover local declaration lowering, global compound-literal
  ordering, debug annotations, and scope events.

It remains outside `LCC.lean` to avoid competing with the parallel integration.

### Continuation checkpoint 19 (2026-09-06)

The packed-struct and byte-swapped-field pass is now ported:

- `LCC.Cparser.PackedStructs` handles packed-attribute alignment, persistent
  byte-swapped-field tracking, transformed l-value accesses, and aggregate
  initializer byte swapping;
- explicit `Config` replaces the OCaml global reversed-builtin flag and
  initial environment, while the existing `Transform` state handles generated
  temporaries;
- focused smoke tests cover packed alignment, `__builtin_bswap32` reads, and
  32-bit constant initializer conversion.

It remains outside `LCC.lean` to avoid competing with parallel integration.

### Continuation checkpoint 20 (2026-09-06)

The ABI aggregate-passing pass is now ported:

- `LCC.Cparser.StructPassing` classifies composite returns and parameters for
  reference, caller-copy, and flattened integer-word conventions;
- function signatures, calls, assignments, initializers, returns, generated
  temporaries, and aggregate loads/stores are rewritten with explicit
  `Config` and `PassState` state;
- focused smoke tests cover `SR_ref` result pointers, `SP_ref_caller`, and
  `SP_split_args` parameter/buffer lowering.

It remains outside `LCC.lean` to avoid competing with the parallel integration.

### Continuation checkpoint 21 (2026-09-06)

The driver process-support slice is now ported:

- `LCC.Driver.Driveraux` handles external commands, response files, temporary
  files, output naming, input checks, and deferred linker actions through
  explicit `Config`/`ActionState` and Lean `IO`;
- `LCC.Driver.Timing` accumulates named stage timings in `TimingState`, and
  `LCC.Driver.Version` exposes the CompCert 3.17 release constants;
- an executable smoke test covers process invocation, stdout redirection,
  cleanup, action order, output naming, and timing accumulation.

These modules remain outside `LCC.lean` until the driver integration wave is
coordinated with the parallel frontend/backend agents.

### Continuation checkpoint 22 (2026-09-06)

The generic command-line parsing layer is now ported:

- `LCC.Lib.Commandline` covers CompCert's exact/prefix/suffix/regexp pattern
  precedence, action algebra, bounded argument ranges, long options, and
  structured command-line errors;
- the regexp interpreter supports the anchored, grouped, alternative,
  character-class, wildcard, and repetition forms used by the driver and
  diagnostics;
- mutable OCaml callbacks become explicit state-threaded actions, while
  invalid integer arguments remain observable as `CmdError` values;
- an executable smoke test covers mixed driver flags, grouped alternatives,
  strict unknown arguments, and malformed integers.

It remains outside `LCC.lean` until the driver integration wave is coordinated
with the parallel frontend/backend agents.

### Continuation checkpoint 23 (2026-09-06)

The response-file and configuration-token support is now ported:

- `LCC.Tokenize` covers CompCert's quoted/unquoted configuration-string
  lexer, identifier rules, punctuation tokens, and tolerated unterminated
  quotes;
- `LCC.Responsefile` covers GNU response-file parsing, recursive `@file`
  expansion, cycle detection, GNU/Diab quoting, and explicit IO errors;
- `LCC.Commandline.parse_cmdline_expanded` connects expanded argv to the
  state-threaded command-line parser;
- an executable smoke test covers nested expansion, quote round trips,
  cycles, and parsing a flag supplied through a response file.

These modules remain outside `LCC.lean` until the driver integration wave is
coordinated with the parallel frontend/backend agents.

### Continuation checkpoint 24 (2026-09-06)

The configuration-file reader is now ported:

- `LCC.Readconfig` preserves CompCert's key/value grammar, comments,
  continuations, quote and escape rules, duplicate-key precedence, and
  line-numbered lexical errors;
- the mutable OCaml hash table becomes an explicit `Readconfig.Table`, with
  pure `parse` and IO-shaped `read_config_file` entry points;
- focused smoke tests cover comments, whitespace, continuations, quoting,
  duplicate keys, malformed lines, unterminated quotes, terminal backslashes,
  and filesystem-backed loading.

It remains outside `LCC.lean` until the driver integration wave is coordinated
with the parallel frontend/backend agents.

### Continuation checkpoint 25 (2026-09-06)

The driver configuration layer is now ported:

- `LCC.Driver.Configuration` represents target/toolchain settings explicitly,
  with x86-64 GNU/Linux defaults matching the checkout's generated ini file;
- `fromTable` validates and constructs tool commands, options, booleans,
  architecture, endianness, runtime-library, CFI, PIC, and response-file
  settings from `LCC.Readconfig`;
- argv config selection covers last-match `-conf`/`-target`, environment
  override, candidate ordering, and first-existing-file lookup;
- an executable smoke test loads the real `compcert.ini`, checks defaults and
  path resolution, exercises selection precedence, and rejects invalid arch
  values.

It remains outside `LCC.lean` until assembler, linker, and driver integration
is coordinated with the parallel frontend/backend agents.

### Continuation checkpoint 26 (2026-09-06)

The common driver option layer is now ported:

- `LCC.CommonOptions` covers version, language-support, and general option
  specifications with CompCert's exact/prefix matching behavior;
- `CommonOptions.State` threads `Clflags`, diagnostics warning state, and
  explicit version requests without process-global refs or exits;
- `-std=` performs ASCII case folding, toggles the C11-extension warning,
  and reports unsupported standards as structured command-line errors;
- focused smoke tests cover mixed `-std`, `-fall`, `-fno-*`, general flags,
  version requests, and invalid standards.

It remains outside `LCC.lean` until assembler, linker, and driver integration
is coordinated with the parallel frontend/backend agents.

### Continuation checkpoint 27 (2026-09-06)

The assembler/linker invocation layer is now ported:

- `LCC.Driveraux.explode_comma_option` preserves comma-separated tool options,
  including empty fields;
- `LCC.Assembler` covers GNU/Diab assembler option actions, pure command
  construction, external invocation, and failed-output cleanup;
- `LCC.Linker` covers GNU/Diab linker actions, deferred argument ordering,
  runtime-library arguments, pure command construction, and invocation;
- executable smoke tests cover GNU and Diab action order, command vectors,
  successful tool execution, and assembler failure cleanup.

These modules remain outside `LCC.lean` until the driver integration wave is
coordinated with the parallel frontend/backend agents.

### Orchestrator integration note (2026-09-06, session with the OC-1 wave)
Thanks to the parallel continuation session for the transformations and
printers. Coordination: this session owns `LCC.lean` and the commits, and
has agents IN FLIGHT on: `Cparser/Preparser.lean`, `Backend/{IRC,Regalloc}.lean`,
`Backend/{Inliningaux}.lean` + `Common/Switchaux.lean` + `X86/CBuiltins.lean`,
`X86/TargetPrinter.lean` + `Backend/PrintAsm.lean`, and (wave OC-2)
`Cparser/Elab.lean` and `Cfrontend/C2C.lean`. Please do not edit those.
Everything standalone-built on disk is being wired into `LCC.lean` and
committed now.

### Continuation checkpoint 28 (2026-09-06)

The frontend preprocessing slice is now ported:

- `LCC.Frontend` constructs CompCert version/ABI macros, preprocess commands,
  GNU preprocessing actions, and target-specific help text;
- preprocessing uses explicit `CommonOptions.State`, pure command vectors, and
  an `IO` wrapper with stdout redirection and failed-output cleanup;
- the earlier `Driveraux.explode_comma_option` implementation was corrected
  to match OCaml `Str.split` plus `List.tl`, and assembler/linker callers now
  pass complete option strings as CompCert does;
- executable smoke tests cover preprocessing option order and forwarding,
  GNU/Diab comma behavior, command vectors, successful invocations, and
  preprocessor cleanup on failure.

The parse/elaborate/C2C orchestration remains the next frontend integration
slice; these modules remain outside `LCC.lean` to avoid competing with the
parallel `Elab`/`C2C` work.

### Continuation checkpoint 29 (2026-09-06)

The Cabs parser bridge is now ported:

- `LCC.Cparser.Parse` checks the translation-phase invariants expected of
  preprocessed C and exposes explicit text/file entry points;
- `tokens_stream` composes the lexer, typedef-name pre-parser, and adjacent
  string-literal merger before creating the EOF-terminated buffer consumed by
  the verified LR(1) parser;
- `parse_string` and the file wrapper return Cabs definitions with explicit
  parser errors/timeouts, without touching the parallel `Elab`/`C2C` files;
- runtime smoke tests parse declarations, typedef uses, and a function body,
  and reject an illegal backslash-newline input.

The remaining `Parse.preprocessed_file` work is Cabs elaboration and the
optional source-to-source transformation pipeline; it remains the next
frontend integration slice once the active `Elab`/`C2C` work is available.

### Continuation checkpoint 30 (2026-09-06)

The GCC compatibility table is now ported:

- `LCC.Cparser.GCC` preserves CompCert's `__builtin_va_list` typedef and all
  136 builtin function signatures, including variadic markers and `size_t`;
- the 33 registered GCC attributes and their classifications are preserved;
- exact source-name/cardinality checks and strict Lean compilation pass;
- the module is standalone so it does not conflict with the active
  `Elab`/`C2C` integration work.

The next frontend integration step remains connecting builtin initialization
once the parallel elaborator/C2C wave is available.

### Continuation checkpoint 31 (2026-09-06)

The target pragma layer is now ported:

- `LCC.Cfrontend.CPragmas` handles `section`, `use_section`, and
  `reserve_register` with the same token forms, state updates, and diagnostic
  cases as CompCert;
- section tables, atom interning, reserved callee-save registers, warnings,
  and errors are explicit immutable state;
- runtime smoke tests cover section/access updates, symbol interning,
  reservation validation, malformed-register diagnostics, and unknown
  pragmas;
- the module intentionally remains independent of the still-in-progress
  `C2C.lean` and is ready to be lifted into its explicit pragma hook later.

The next frontend integration step remains connecting this hook and builtin
initialization once the parallel elaborator/C2C wave is buildable.

### Continuation checkpoint 32 (2026-09-06)

The source-line buffer is now ported:

- `LCC.Printlines` provides filesystem-backed buffers with explicit cursor
  state and forward/backward/absolute line positioning;
- line copying preserves prefixes, CR/VT/FF normalization, inclusive ranges,
  and CompCert's EOF newline behavior;
- runtime smoke tests cover normal copying, cursor advancement, backward
  seeking, EOF handling, and past-EOF failure;
- the module is standalone and does not modify the active `PrintAsmaux` work.

The next driver/backend integration step is wiring this buffer into file-line
assembly annotations once the parallel printer wave is available.

### Continuation checkpoint 33 (2026-09-06)

Two remaining standalone glue utilities are now ported:

- `LCC.Cparser.DeLexer` preserves CompCert's generated-terminal spelling table,
  `PRE_NAME` diagnostic, unknown-terminal failure, and trailing-space output;
- `LCC.X86.AsmToJSON` preserves the x86 target's intentional JSON no-op while
  exposing its two mutable command-line references through explicit state.

Both modules are standalone and do not touch the active lexer/pre-parser,
elaborator, assembler-printer, or shared import list.

The generated pre-parser diagnostic table is also now available as
`LCC.Cparser.PreParserMessages`: all 180 state groups are preserved with exact
message text and a total `Option` fallback for unknown states. It is standalone
and ready for the later `ErrorReports` slice.

`LCC.Cparser.ErrorReports` now consumes that table and ports the complete
source-span diagnostic path: sliding token context, sanitization/compression,
30-character range shortening, `$n` substitution, and location-rich fallback
messages. It uses an explicit checkpoint record because the verified Lean
interpreter does not expose Menhir's OCaml checkpoint type.

### Continuation checkpoint 34 (2026-09-06)

The backend JSON AST serializer is now ported as `LCC.Backend.JsonAST`:

- section names, initializers, variables, functions, atom metadata, and the
  CompCert JSON envelope are preserved;
- architecture/mthumb selection, compile information, response-file quoting,
  and mnemonic joining are represented without process-global state;
- driver and C2C inputs are explicit in `JsonAST.Config`, while filesystem
  output remains outside this pure serializer;
- focused guards and strict warning-as-error compilation pass.

This slice is standalone and does not touch the active register-allocation,
frontend elaboration, or assembly-printer files owned by the parallel agent.

### Continuation checkpoint 35 (2026-09-06)

The remaining source-facing Caml/Coq conversion layer is now available as
`LCC.Lib.Camlcoq`:

- extracted `nat`, `positive`, `N`, and `Z` conversion/comparison names are
  represented over Lean's exact arithmetic and the existing `Pos`/bit-vector
  types;
- CompCert's canonical atom encoding and short/canonical fresh-identifier
  policy are preserved;
- mutable OCaml atom hash tables are replaced by explicit `AtomState`, keeping
  interning deterministic and composable;
- strict standalone compilation and focused contract guards pass.

This utility remains standalone and does not alter the active parallel agent's
frontend, register-allocation, or assembly-printer files.

### Continuation checkpoint 36 (2026-09-06)

The executable-driver boundary advanced with two coordinated slices:

- `LCC.DebugInit` ports CompCert's debug flag actions (`-g0` through `-g3`,
  `-gdwarf-2`, and `-gdwarf-3`) and makes the selected debug implementation
  explicit;
- `LCC.Driver.Driver` ports the pure driver command-line/state layer, including
  option composition, diagnostics, source-file dispatch, deferred linker
  arguments, output naming, no-link validation, interpreter settings, and
  source-compatible usage text;
- both modules compile strictly, with focused kernel-evaluated guards.

The driver deliberately leaves external process calls to the already-ported
IO modules and leaves the C-to-assembly callback at the active `Elab`/`C2C`
integration boundary. No active parallel-agent file or `LCC.lean` was edited.

### Continuation checkpoint 37 (2026-09-06)

The unclaimed interpreter boundary is now available as `LCC.Interp`:

- event/value formatting and external-argument conversion preserve the
  source interpreter's observable representation;
- world-memory construction replays explicit store history, preserving
  volatile event behavior without mutable process state;
- source world-program rewriting, `main` signature fixup, initial-state
  preparation, and non-exiting executable stepping are ported against the
  existing verified `Csem`/`Cexec` animation;
- strict warning-as-error compilation and focused guards pass.

The module remains standalone so it does not touch the active frontend,
register-allocation, assembly-printer, or shared-import work.

### Continuation checkpoint 38 (2026-09-06)

The unclaimed AST-export serializer stack is now ported as pure Lean modules:

- `LCC.Export.ExportBase` preserves Coq text encodings for values,
  initialization data, external functions, calling conventions, identifiers,
  and run metadata;
- `LCC.Export.ExportCtypes` preserves C type/attribute/bitfield/composite
  serialization;
- `LCC.Export.ExportCsyntax` preserves Csyntax expression, statement,
  function, global-definition, and complete-program serialization.
- `LCC.Export.ExportClight` preserves Clight expression/statement forms,
  temporary-bearing functions, global definitions, and complete-program
  serialization.

All formatter and atom-table effects are explicit string/function arguments.
The four modules build strictly and do not modify the active C2C, elaborator,
register-allocation, assembly-printer, or shared `LCC.lean` files.

### Continuation checkpoint 39 (2026-09-06)

The debug-interface seam is now available as `LCC.Debug.Debug`:

- the complete source callback record and forwarding API are represented;
- the mutable implementation reference is replaced by explicit `StateT`;
- default no-op behavior is preserved, including section existence;
- the future DWARF entry payload remains an opaque typed boundary until its
  `DwarfTypes` module is ported.

The module builds strictly and does not modify shared imports or active
frontend/backend files.

### Continuation checkpoint 40 (2026-09-06)

Parallel independent work also completed two executable-boundary slices:

- `LCC.Export.ExportDriver` ports export-specific command-line state,
  identifier mode, preprocessing/trace planning, output naming, input
  dispatch, and pure serializer selection;
- `LCC.Debug.Debug` ports the full typed debug implementation seam and
  forwarding API with explicit state and source-compatible no-op defaults.

Both modules compile strictly. The debug entry payload remains opaque until
the separate DWARF type modules are ported; no shared import or active
frontend/backend file was changed.

### Continuation checkpoint 41 (2026-09-06)

The debug data-model wave is now available:

- `LCC.Debug.DwarfTypes` ports DWARF encodings, locations, ranges, tag
  payloads, entry trees, target tables, and the target-printer interface;
- `LCC.Debug.DebugTypes` ports source-debug type/global/local metadata;
- `LCC.Debug.DwarfUtil` ports entry construction/traversal/folding, form/tag
  codes, operation codes, and LEB/location sizing;
- `LCC.Export.Clightnorm` ports Clight load naming, statement/function/program
  normalization, explicit temporary state, and canonical temporary bounds.

All four new modules plus the integrated `LCC.Debug.Debug` compile strictly
and build standalone. `DwarfUtil.entry_iter_sib` uses an explicit finite
action stack with structural fuel derived from the entry tree, so the slice
contains no partial recursion or proof escape. No active frontend/backend
file or `LCC.lean` was changed.

### Continuation checkpoint 42 (2026-09-06)

The export-driver normalization flag is now executable in the pure boundary:
`LCC.Export.ExportDriver.renderProgram` accepts explicit `Camlcoq.AtomState`,
selects canonical versus short temporary naming from the driver state, and
applies `Clightnorm.normProgram` before Clight serialization when
`-normalize` is selected. Existing call sites remain source-compatible via
the default empty atom state. Strict compilation and the focused export-driver
build pass; no shared import or active pipeline file was changed.

### Continuation checkpoint 43 (2026-09-07)

The DWARF emission boundary is now ported as `LCC.Debug.DwarfPrinter`:
target callbacks, abbreviation emission, DIE attributes, locations, ranges,
strings, and Diab/GNU debug entries are represented as a pure string printer
with an explicit IO adapter. Its mutable source tables are explicit state and
its tree traversals are structurally terminating. Strict compilation and the
focused module build pass; no active backend/frontend file or `LCC.lean` was
changed.

### Continuation checkpoint 44 (2026-09-07)

The remaining DWARF generation path advanced:

- `LCC.Debug.DebugInformation` ports the explicit-state collector and
  state-passing default implementation;
- `LCC.Debug.Dwarfgen` ports type/location/range generation and DIAB/GNU
  compilation-unit assembly with explicit target/configuration services;
- `LCC.Debug.DebugInformationAdapter` connects collector state to the
  generator's read-only information boundary and exposes `runDiab`/`runGnu`.

All new debug modules compile strictly and build standalone. The adapter keeps
target-section/name services explicit; no active frontend/backend file or
`LCC.lean` was changed.

### Continuation checkpoint 45 (2026-09-07)

The export serializers were tightened for the verified boundary: recursive
`Ctypes`, Csyntax, and Clight printers now use structural size functions and
explicit fuel instead of `partial def`. Output guards and strict compilation
remain green, and a broad `sorry|axiom|native_decide|bv_decide|partial|unsafe`
scan over `LCC/Debug` and `LCC/Export` is clean.

### Continuation checkpoint 46 (2026-09-07)

The next OCaml glue wave is available as standalone, strict-clean modules:

- `LCC.Backend.Inliningaux` ports the RTL call/address-taken analysis and
  inlining heuristic with explicit command-line/atom configuration;
- `LCC.Backend.Machregsnames` ports x86 machine-register name lookup using
  persistent association lists;
- `LCC.Backend.Fileinfo` ports filename numbering and GNU/Diab file-line
  directive rendering through explicit persistent state.

The local `LCC.Debug.DebugInformation.insert_type` entry point also now derives
its total fuel from the finite generated representation of the complete C type,
covering nested parameters and attributes instead of relying on `100000`.
All four changed/new modules compile with warning-as-error. The three glue
modules remain intentionally outside `LCC.lean` and avoid the active frontend,
backend-printer, and driver worktree files; `Fileinfo` documents its deliberate
filesystem/source-buffer boundary.

### Continuation checkpoint 47 (2026-09-07)

The following OCaml-side boundaries are now available and strict-clean:

- `LCC.Backend.AisAnnot` ports AIS annotation parsing, rendering, JSON
  fragments, validation, diagnostics, and persistent accumulation state;
- `LCC.Cparser.ExtendedAsm` ports GCC extended-asm operand transformation,
  clobber checks, placeholder substitution, and explicit x86 target hooks;
- `LCC.X86.CBuiltins` ports x86 `va_list` metadata, processor-dependent
  builtin declarations, and `asm_mem_argument`.

The existing `LCC.Backend.PrintAST` was audited against `common/PrintAST.ml`
and confirmed complete; its missing progress note was added. These modules
remain standalone and do not edit `LCC.lean` or the active C2C, preparser,
assembler-printer, driver, or register-allocation files.

### Continuation checkpoint 48 (2026-09-07)

The pending assembly-program printer boundary is now available as
`LCC.Backend.PrintAsm`. It renders x86 functions, globals, initializers,
literal pools, jump tables, AIS annotations, CFI/version/stack-note output,
and optional debug hooks through the existing explicit `PrintAsmaux.PM`
state. `renderProgram` provides a pure string adapter for eventual driver IO.

The module builds strictly and standalone, and an empty-program smoke test
produces the expected CompCert header and GNU-stack note. It does not modify
the active `PrintAsmaux`, `TargetPrinter`, frontend, driver, or shared import
files; the DWARF hook remains explicit until the other agent's shared printer
integration is complete.

### Continuation checkpoint 49 (2026-09-07)

`LCC.Debug.PrintAsmAdapter` now connects the pure DWARF emission boundary to
the standalone x86 assembly printer. It derives x86 ELF target spelling from
explicit assembly configuration and turns optional `debug_entries` into the
printer's `DebugHook`; both effectful and pure-string entry points are
available. The collector and generator remain explicit inputs, so no mutable
debug state or unverified entry fabrication is introduced.

The adapter compiles strictly, builds standalone, and passes an empty-program
render smoke test. It is a new file only and leaves the active shared printer,
frontend, driver, and `LCC.lean` files untouched.

### Continuation checkpoint 50 (2026-09-07)

`LCC.Debug.DebugToAsm` now composes the complete pure debug emission chain:
`DebugInformation.State` → `Dwarfgen` (`runGnu`/`runDiab`) → `DwarfPrinter` →
`PrintAsm`. It exposes `renderGnuProgram` and `renderDiabProgram` as
`Except String String`, preserving generator failures for the eventual driver
instead of inventing fallback debug data.

The module compiles strictly and remains new-file-only relative to the active
frontend, driver, and shared printer work.

### Continuation checkpoint 51 (2026-09-07)

The completed assembly/debug boundary is now wired into `LCC.lean`: the x86
target printer, `PrintAsm`, the DWARF model/generator/adapter, and
`DebugToAsm` are available from the umbrella module. The integration is
limited to those completed modules; the other agent's active frontend,
driver, register-allocation, and shared-printer edits remain unmodified and
unstaged.

### Continuation checkpoint 52 (2026-09-07)

The assembly/debug boundary now preserves the printer-side debug events that
CompCert uses for DWARF: `PrintAsm.renderProgramWithMetadata` records printed
symbols, function high/low labels, and per-function source-label translations.
`DebugToAsm.renderGnuProgram` and `renderDiabProgram` apply those events to
the explicit `DebugInformation.State` before generating DWARF, then perform a
deterministic final render with the debug hook. Kernel-checked metadata smoke
guards cover symbols, function ranges, and labels.

### Continuation checkpoint 53 (2026-09-07)

The completed standalone OCaml glue modules `Inliningaux`, `Machregsnames`,
`Fileinfo`, `AisAnnot`, `ExtendedAsm`, and x86 `CBuiltins` are now imported by
`LCC.lean`. Their explicit configurations/hooks keep the active frontend,
driver, and C2C work untouched; each module passed strict warning-as-error
compilation before integration.

### Continuation checkpoint 54 (2026-09-07)

The x86 assembly-expansion memcpy loop no longer uses Lean's partial-definition
escape. `LCC.X86.Asmexpand.memcpy_small_copy_fuel` recurses structurally on
explicit fuel, and the OCaml-compatible wrapper supplies `sz.toNat + 1`; the
fuel-exhaustion branch is an explicit error for malformed direct calls. The
module passes strict warning-as-error compilation, with the other agent's
frontend, driver, allocator, and shared-printer files left untouched.

### Continuation checkpoint 55 (2026-09-07)

The Cminor diagnostic printer's recursive expression walk is now also
structurally terminating. `LCC.Backend.PrintCminor.exprFuel` computes an
expression-height bound and `render_expr_fuel` consumes it while preserving
the existing public `print_expr` output contract. Strict compilation is
checked without touching the parallel agent's active files.

### Continuation checkpoint 56 (2026-09-07)

The XTL extended-basic-block transformer on the register-allocation path is
now total. `transform_block` keeps its existing public signature while using
a private worker with fuel bounded by the finite CFG `PTree`; single-
predecessor successor propagation and the generic monadic transfer interface
are unchanged. Strict compilation passes without modifying the parallel
agent's active `IRC`, `Regalloc`, or shared-printer files.

### Continuation checkpoint 57 (2026-09-07)

`LCC.Backend.Linearizeaux` no longer relies on partial recursive definitions.
Join-point discovery now uses an explicit finite CFG worklist, while basic
block construction retains its source-compatible helper APIs over fuelled
workers bounded by the function's code, instruction, and successor counts.
The standalone module remains outside the parallel agent's dirty set.

### Continuation checkpoint 58 (2026-09-07)

`LCC.Backend.Asmexpandaux.expand_debug` now uses an explicit instruction-list
fuel worker while retaining its public signature and all debug-hook behavior.
This removes the partial-definition escape from the active x86 debug-expansion
path; the generic branch-relaxation fixpoint remains a separately documented
future totalization target.

### Continuation checkpoint 59 (2026-09-07)

`LCC.Cfrontend.PrintClight` now has total expression, statement, and switch-case
rendering. Explicit syntax-tree fuel preserves the existing public printer
helpers and formatting branches while making this frontend diagnostic module
strictly warning-as-error compilable without `partial` definitions.

### Continuation checkpoint 60 (2026-09-07)

`LCC.Cfrontend.PrintCsyntax` now has total declarator, expression, statement,
and switch-case rendering. Type, expression-list, expression, and mutually
recursive statement heights supply explicit fuel; the existing public printer
APIs and CompCert formatting branches remain intact, including inline assembly
and C declarator handling.

### Continuation checkpoint 61 (2026-09-07)

`LCC.Backend.Splitting` no longer relies on partial recursion for live-range
path compression or the monadic backward-dataflow fixpoint. `repr` is bounded
by the live-range table, and `fixpoint_from` uses CompCert's existing
`PrimIter.num_iterations` fuel while preserving the public state-monad APIs.

### Continuation checkpoint 62 (2026-09-07)

`LCC.Backend.Asmexpandaux.Branch_relaxation.relaxation` now uses an explicit
`PrimIter.num_iterations` worker instead of `partial` recursion. The existing
label-position, need-relaxation, instruction-rewrite, and emitter-reset
behavior is preserved, with deterministic current-function fallback at fuel
exhaustion.

### Continuation checkpoint 63 (2026-09-07)

`LCC.Cparser.Env.find_member` no longer relies on mutually recursive `partial`
definitions.  Its anonymous-struct/union search now uses explicit fuel derived
from the supplied members and all composite member lists in the finite tag
environment, preserving the public API and access-path order while making
malformed cyclic environments terminate.  The module passes strict
warning-as-error compilation; the parallel agent's frontend, driver, allocator,
and shared-printer files remain untouched.

### Continuation checkpoint 64 (2026-09-07)

`LCC.Tokenize` no longer relies on `partial` recursion.  The standalone
CompCert configuration-string lexer keeps its identifier, punctuation,
whitespace, quote, and escape behavior while using explicit fuel for
double-quoted reprocessing and top-level suffix traversal.  Strict compilation
passes, with the parallel agent's frontend, driver, allocator, and shared
printer files untouched.

### Continuation checkpoint 65 (2026-09-07)

`LCC.Responsefile` no longer relies on partial recursion. GNU response-file
lexing uses explicit fuel, while recursive `@file` expansion is implemented as
an iterative worklist carrying per-branch ancestry. Expansion order,
cycle-detection scope, quoting helpers, and typed IO errors are preserved;
strict compilation and the full build pass without touching the parallel
agent's frontend, driver, allocator, or shared-printer files.

### Continuation checkpoint 66 (2026-09-07)

`LCC.Readconfig` no longer relies on partial recursion. Its value scanner and
mutually recursive comment/line/binding parser use explicit input-derived fuel,
while preserving configuration grammar, duplicate-key precedence, line
continuations, quote escapes, and source-shaped diagnostics. Strict compilation
and runtime grammar/error checks pass; the parallel agent's frontend, driver,
allocator, and shared-printer files remain untouched.

### Continuation checkpoint 67 (2026-09-07)

`LCC.Commandline` no longer relies on partial recursion. The source-shaped
regexp parser uses pattern-derived fuel, and regex AST/input backtracking uses
an explicit finite bound; exact-pattern precedence, grouped alternatives,
repetition, action threading, integer diagnostics, and argv bounds are
preserved. Strict/runtime checks and the full build pass without touching the
parallel agent's frontend, driver, allocator, or shared-printer files.

### Continuation checkpoint 68 (2026-09-07)

`LCC.Driver.Configuration` no longer relies on partial recursion. Directory
extraction and first-existing configuration-file probing are ordinary total
definitions; path resolution, candidate ordering, pure `.ini` conversion, and
filesystem error boundaries are preserved. Strict/runtime checks and the full
build pass without touching the parallel agent's frontend, allocator, or
shared-printer work.

### Continuation checkpoint 69 (2026-09-07)

`LCC.Driveraux.explode_comma_option` no longer depends on a partial character
walk. The driver utility remains behaviorally unchanged: option prefixes are
dropped, leading/trailing empty fields are omitted, internal empty fields are
retained, and deferred actions preserve command-line order. Strict/runtime
checks pass without touching the parallel agent's frontend, allocator, or
shared-printer files.

### Continuation checkpoint 70 (2026-09-07)

`LCC.Backend.IRC` no longer relies on partial recursion for linked-list
snapshots, coalescing alias lookup, or allocator node ordering. Explicit graph-
derived fuel preserves the normal well-formed traversal behavior and makes
malformed cyclic state total. Strict compilation passes without touching the
parallel agent's frontend, allocator, or shared-printer files.

### Continuation checkpoint 71 (2026-09-07)

`LCC.Backend.PrintAsmaux` no longer relies on partial recursion. Builtin
annotation rendering is structural, and the annotation, inline-assembly, and
AisAnnot template splitters use input-derived fuel while preserving delimiter
recognition and fragment order. Strict/runtime checks pass without touching the
parallel agent's frontend, allocator, or shared-printer files.

### Continuation checkpoint 72 (2026-09-07)

`LCC.Commandline` character classes now expand inclusive ranges, so source-
shaped expressions such as `[0-9]` and `[a-zA-Z]` match interior characters
instead of only literal endpoints. The existing total parser, matcher fuel,
and command-line action behavior remain unchanged. Strict and runtime checks
pass without touching the parallel agent's frontend, allocator, or shared-
printer files.

### Continuation checkpoint 73 (2026-09-07)

`LCC.Commandline` regexp classes now also support `[^...]` negation via a
total complement atom. Inclusive ranges, escaped class characters, matcher
fuel, and command-line action behavior remain unchanged. Strict/runtime checks
pass without touching the parallel agent's frontend, allocator, or shared-
printer files.

### Continuation checkpoint 74 (2026-09-07)

`LCC.Driver.Frontend` now forwards prefix include options (`-I<dir>`) to both
the preprocessor and assembler option streams, matching CompCert's exact-
option behavior. Kernel-checked command-line examples cover the forwarding;
the parallel agent's dirty frontend elaboration, allocator, and integration
files remain untouched.

### Continuation checkpoint 75 (2026-09-07)

`LCC.Driver.Linker.linker_help` now preserves CompCert's complete
`-nostartfiles` description, including suppression of standard libraries. A
kernel-checked help-text guard passes; active parallel frontend, allocator, and
integration files remain untouched.

### Continuation checkpoint 76 (2026-09-07)

`LCC.Driver.Driver` now includes CompCert's legacy `-fsse` and `-fno-sse`
aliases, both mapped to the existing FPU flag. Kernel-checked parser guards
cover both settings; the active parallel frontend, allocator, integration, and
pre-parser files remain untouched.

### Continuation checkpoint 77 (2026-09-07)

`LCC.Cparser.Preparser`'s entire 69-function mutually recursive grammar is
now kernel-checked with explicit fuel; the public `classify` API and normal
parser behavior are preserved. Strict compilation, focused build, and parser
smoke tests pass. The parallel agent's frontend, allocator, and integration
files remain untouched.

### Continuation checkpoint 78 (2026-09-07)

`LCC.Cparser.Parse` now exposes CompCert's C-AST emulation pipeline after the
verified parser boundary. `transform_program` preserves the implied Unblock
rule, switch normalization's Off/Partial/Full modes, optional packed-struct
and struct-passing passes, the always-on final Rename pass, and diagnostic
checkpoints after each enabled pass. Strict compilation and the focused lake
build pass; the active parallel agent's frontend, allocator, elaborator, and
shared integration files remain untouched.

### Continuation checkpoint 79 (2026-09-07)

`LCC.Lib.Integers` now defines CompCert's 32-bit `divmodu2` and proves
`divmodu2_divu_modu` without axioms or evaluator escapes. The theorem covers
the zero-high-word case used by x86 unsigned division, including the quotient
fit bound and the `BitVec`/CompCert division-remainder correspondence.
Strict compilation and the focused `LCC.Lib.Integers` build pass. The x86
`movsq?` audit found no missing feature: CompCert's `Pmovsq` is scalar XMM
`movq`, and its source retains the same TODO.

### Continuation checkpoint 80 (2026-09-07)

The same verified unsigned extended-division support now exists for
`Int64.divmodu2`, with `Int64.divmodu2_divu_modu` proved by the kernel. Both
32-bit and 64-bit zero-high-word cases are covered, and the full repository
build passes all 1818 jobs. The signed `divmods2` family remains the next
integer-semantics gap; active frontend/backend integration files remain
untouched.

### Continuation checkpoint 81 (2026-09-07)

The signed extended-division family is now complete for the two machine
widths: `I32.divmods2`/`divmods2_divs_mods` and
`I64.divmods2`/`divmods2_divs_mods` match CompCert's sign-extended numerator,
quotient-fit guard, and non-overflow hypotheses. Their helper proofs are
local to `LCC.Lib.Integers`, independent of X86-private models. Strict,
focused, and full 1818-job builds pass; the active frontend/backend files
remain untouched.

### Continuation checkpoint 82 (2026-09-07)

The x86 executable semantics and correctness proofs now consume the public
verified extended-division layer. `LCC.X86.Asm` delegates all four private
helper names to the public I32/I64 operations, while `Asmgenproof1` uses the
four public zero-high/sign-extended correctness lemmas and no longer carries
duplicate division models. Strict focused builds pass; the active
Elab/C2C/Regalloc/Asmexpandaux files remain untouched.

### Continuation checkpoint 83 (2026-09-07)

The Nat-indexed counterpart of CompCert's `Int.bits_le` is now proved for
`Int32`: inclusion of every set bit within the word implies unsigned numeric
order, with out-of-range bits discharged by `bits_above`. The original
`bits_signed` statement remains explicitly deferred because the current Lean
representation has no infinite signed-integer bit function. Strict and
focused integer builds pass; active integration files remain untouched.

### Continuation checkpoint 84 (2026-09-07)

The same Nat-indexed unsigned bit-inclusion theorem is now proved for
`Int64.bits_le`, completing the fixed-width 32/64-bit pair. The proof uses
`Nat.le_of_testBit` and fixed-width out-of-range-bit elimination, with no
evaluator or axiom escape. Strict, focused, and full-build verification is
being run before checkpoint commit; active integration files remain untouched.

### Continuation checkpoint 85 (2026-09-07)

Three independent real-free parity slices are now verified. `Int32.ror_rol_neg`
proves the negative-rotation identity under the concrete 32-bit modulus;
`Flocq.Round` proves `cond_incr_bounds` and `choice_mode_bounds`; and the
binary64/binary32 float kernel exposes real-free counterparts of CompCert's
`add_commut` and `mul_commut` under the non-NaN-handler ambiguity condition.
Strict module checks and focused builds pass. The full build is being rerun
after resolving existing declaration-name overlap, while the active
frontend/backend integration files remain untouched.

### Continuation checkpoint 86 (2026-09-07)

The next clean-module batch is verified: `Int64.decompose_shl_1` and
`decompose_shl_2` now cover both cross-half shift regimes, while
`Flocq.Round` exposes the exponent projection and no-op invariants of
`shl_align`. Strict and focused checks pass; the full build is being rerun
before commit, with the active frontend/backend integration files still
untouched. The rerun completes successfully across all 1818 jobs.

### Continuation checkpoint 87 (2026-09-07)

The 64-bit decomposition coverage now includes both cross-half shift families:
`decompose_shl_1/2` and `decompose_shru_1/2` are kernel-proved. The Flocq
payload-level kernel also proves NaN propagation for subtraction,
multiplication, and division on either operand. The stale float-header TODO
for `Bparse`/`Bexact_inverse` is corrected because those definitions are
already ported. Focused verification is complete and the full build is being
rerun before commit; active frontend/backend edits remain untouched. The
rerun completes successfully across all 1818 jobs.

### Continuation checkpoint 88 (2026-09-07)

The remaining 64-bit shift decomposition pair is now kernel-proved:
`decompose_shr_1/2` covers arithmetic-right shifts below and above the
32-bit-half boundary. The Flocq rounding kernel now also proves structural
FMA NaN propagation for both product operands and the addend. Strict and
focused checks pass; the full build is being run before commit, with active
frontend/backend edits preserved. The full build completes successfully across
all 1818 jobs.

### Continuation checkpoint 89 (2026-09-07)

The 64-bit word bridge now has kernel-proved arithmetic decomposition for both
addition and subtraction: `I64.decompose_add` and `I64.decompose_sub` account
for the low-word carry/borrow through the existing `I32` unsigned identities.
Two independent clean-module parity slices also landed: `Round.lean` proves
`binary_overflow_not_nan`, and `IEEE754_extra_reals2.lean` exposes the
positive-left-factor corollary `BofZ_mult_of_pos_left`. Strict checks pass for
all three modules; the full build is the remaining verification step, with
active frontend/backend edits preserved.

### Continuation checkpoint 90 (2026-09-07)

The 64-bit word bridge now also proves `I64.mul'_mulhu`, reconstructing a
full 32×32 unsigned product from its high and low words. `Flocq.Round` proves
that `binary_fit_aux` preserves the non-NaN classification of overflow, and
the IEEE754 kernel exposes the successful-result shape of `Bexact_inverse`.
Strict checks and focused builds pass for the affected modules; the full
repository build is the remaining verification step, with active
frontend/backend edits preserved.

### Continuation checkpoint 91 (2026-09-07)

The I32 integer bridge now proves the exact `shru_shl` and `shr_shl` shift
composition laws, including their zero- and sign-extension case splits. The
rounding payload bridge exposes bounded `SF2B` non-NaN/finite invariants, and
the IEEE754 kernel proves that `BSN2B'`, `BofZ`, and `Bparse` never produce a
NaN under the totalized computable definitions. Strict checks, focused builds,
and the full repository build all pass across 1,818 jobs; active
frontend/backend edits remain untouched.

### Continuation checkpoint 92 (2026-09-07)

The signed 64-bit word bridge `I64.ofwords_add''` is now part of the integer
module and is reused by the real-valued float conversion proofs. The common
value layer now exposes `Val.norm_bool_idem`, and `Memdata` uses that shared
theorem instead of a private duplicate. README status claims were corrected to
record the remaining parser-elaboration, C2C, register-allocation, and driver
integration work. Strict checks and focused builds pass for all changed
modules; the full build is the final verification step for this checkpoint.

### Continuation checkpoint 93 (2026-09-07)

The GNU debug-to-assembly path now preserves CompCert's epilogue ordering for
source-file enumeration. `TargetPrinter.print_epilogue_core` leaves the final
`.text` switch to `PrintAsm`, which folds the explicit collector file list
through `Fileinfo.print_file`; `DebugToAsm.renderGnuProgram` supplies that list
to the new debug-aware rendering boundary. The separate Diab rendering path
continues without GNU `.file` directives. `PrintAsmaux` also now ports
`Fileinfo.print_file_line_d2` and its `last_file` state for Diab source
locations. Strict checks and focused builds pass; the concurrent
frontend/elaboration/allocator worktree files remain untouched.

### Continuation checkpoint 94 (2026-09-07)

The driver now exposes a typed pure `CompilationPlan` covering preprocessing,
the C-to-assembly callback boundary, assembly, interpretation, and optional
linking, with explicit stdout/named/temporary artifacts and linker inputs.
Response-file quoting now follows the target-specific GNU and Diab rules, and
interpreter event rendering preserves signed `Ptrofs` offsets. The Flocq
rounding kernel proves nonnegativity through right-shift/alignment and rules
out the totalized NaN fallback for `binary_round_aux`, `binary_round`, and
`binary_normalize`. Strict checks and focused builds pass for all owned
modules; the concurrent frontend/elaboration/allocator files remain untouched.

### Continuation checkpoint 95 (2026-09-07)

The pure driver schedule now preserves command-line order across generated
source artifacts and transformed linker arguments. A new `Driver.Plan` module
provides the bounded IO executor: typed callbacks receive resolved paths,
temporary files are allocated and cleaned up, and invalid stdout/temporary
artifact flows are rejected before execution. Flocq now ports
`relative_error_FLT_ex` and integrates it into the existing division/square
root dependency chain. The lexer also exposes strict `ByteArray` UTF-8 entry
points that reject malformed, truncated, overlong, surrogate, and
out-of-range sequences before delegating valid text to the existing lexer.
Temporary artifacts now carry stable source/phase identities, so multiple
source files retain distinct object paths even though allocation still uses
the `.i`/`.s`/`.o` suffixes. Strict checks pass for all owned modules;
concurrent frontend/elaboration/allocator files remain untouched.

### Continuation checkpoint 96 (2026-09-07)

The Flocq square-root layer now exposes the four real-square-root declarations
that had been deliberately parked in `Raux`: nonnegativity, the nonpositive
case, exact radix-power square roots, and the halved-exponent lower bound. The
LPMap1 lattice port now also exposes CompCert's `Same`/`Same1`/`Same2`/
`Changed` xcombine result contract, with a proved lookup/agreement API and a
correct `PTree.combine` fallback; the existing `lub` semantics are unchanged.
Strict checks and focused builds pass for both clean slices, and the full
repository build remains green. The six concurrent Claude-owned files remain
untouched.

### Continuation checkpoint 97 (2026-09-07)

The parser runtime now exposes an explicit `parse_tokens` fuel boundary and
derives the normal `parse_string` fuel from the token stream instead of using
the fixed `50` exponent. This removes the old input-size-independent parser
ceiling while keeping the verified LR(1) parser and its timeout diagnostics
unchanged. Strict checks and a focused parser build pass; the full build is
the remaining verification step. The six concurrent Claude-owned files remain
untouched.

### Continuation checkpoint 98 (2026-09-07)

The interpreter now exposes a total, explicitly bounded `Mode.All` successor
enumerator. `explore_all_fuel` preserves state IDs, reduction rules,
termination codes, stuck states, and an unfinished frontier at the fuel
boundary. It deliberately does not guess equality for proof-carrying
`Csem.state` values; no distinct successor is silently discarded. Strict
checks and a focused interpreter build pass. The concurrent frontend/backend
and parser files remain outside this slice.

### Continuation checkpoint 99 (2026-09-07)

The Flocq digit layer now proves finite radix-digit reconstruction
(`Zsum_digit_digit`) and digit extensionality (`Zdigit_ext`), removing another
deliberate drop from `Core/Digits.v`. The cparser deLexer port now also has the
one-line stdin/stdout runtime entry point from the OCaml utility, with pure
line handling and ordinary IO errors for EOF or unknown terminals. Strict
checks, focused builds, and the full 1,819-job repository build pass. The
concurrent frontend/backend/parser files remain outside these slices.

### Continuation checkpoint 100 (2026-09-07)

The x86 target printer now includes the ELF, macOS, and Cygwin system
surfaces, including platform-specific sections, symbol conventions, alignment,
and Cygwin indirect-reference declarations with explicit platform dispatch.
Flocq's computable rounding layer now proves bounded overflow/fitting results
and rules out the proof-erased NaN fallback when materializing a canonical
`binary_fit_aux` result. Strict checks, focused builds, and the full 1,819-job
repository build pass. Parsed driver configuration is not yet threaded into
the printer state, and concurrent frontend/backend/parser files remain
outside these slices.

### In flight 2026-09-08 (OC-1 wave session; please do not edit these files)
`Cparser/Elab.lean` (+Cutil/Ceval additions), `Cfrontend/C2C.lean`,
`Backend/Regalloc.lean` (tail: spilling, XTL→LTL, entry), and the oracle
typeclass instances (InliningOracle, IfConversionHeuristic,
SymbolRelocationOracle, HelperFunctions, CompilerPrinters, InternStringOracle)
in `Backend/{Inliningaux,Selectionaux,RTLgenaux,Asmexpandaux}.lean`,
`X86/CBuiltins.lean`, `Cfrontend/Atoms.lean`, `Driver/Clflags.lean`.

### OC-1 status 2026-09-08 (this session)
Green and committed: Lexer, Preparser, Parse (lex→classify→verified parse to
Cabs), C AST foundation, all transformations (parallel session), IR
printers, Regalloc (XTL/Splitting/IRC/Regalloc, validated by the ported
checker), all oracle instances (Backend-oracles.md), Asmexpand, TargetPrinter
+ PrintAsm, Sections, driver layer (parallel session). Full build 1,820 jobs;
`transf_c_program_correct` still quantifies over all nine oracle classes.
IN FLIGHT: `Cparser/Elab.lean` (+Cutil/Ceval), `Cfrontend/C2C.lean`, and the
executable (`LCCMain.lean`, `LCC/Driver/Pipeline.lean`, `[[lean_exe]] lcc`)
with an end-to-end backend test on a hand-built Csyntax `main` returning 42.
Subagents now run on Opus (Fable session caps were killing them mid-file).

### 2026-09-08 — MILESTONE: `lake exe lcc` builds and the backend runs end to end
Commits 42a0445 (Elab complete), ae00589 (C2C complete), 3c77244 (executable),
29b9957/eba14ec (.globl fix). `lcc --backend-selftest` takes a hand-built
Csyntax `main`, runs transf_c_program → Asmexpand → PrintAsm, assembles and
links with gcc, and the binary exits 42; the `.s` is now byte-identical to
`ccomp -S`. Exe closure: 173 modules, no Mathlib, ~90 s native build.
Pipeline.md has the details and two driver sharp edges (argv[0], stdlib path).
IN FLIGHT (this session; do not edit): the front-end hookup in
`Driver/Pipeline.lean` + removing Mathlib from `Cparser/Parse.lean`/`Ceval.lean`
+ a `tests/c/` corpus with `tests/run.sh` diffing `lcc` against `ccomp`
(`docs/progress/Frontend-e2e.md`).
Still OCaml-only in CompCert and not ported: `debug/` (DWARF), `export/`
(clightgen), `driver/Interp.ml` runtime wiring (ported, out of the exe closure).

### 2026-09-08 — MILESTONE: `lcc` compiles real C; 35/35 tests match ccomp (ce429c7)
`tests/c` + `tests/run.sh` (run it after any change: `bash tests/run.sh`).
Remaining .s differences (Frontend-e2e.md): IRC register-colour choice (most
files), Cminorgen stack-slot order (Lean mergeSort vs Coq Mergesort on equal
keys), `__stringlit_N` numbering (OCaml Hashtbl order), parse-error text.
IN FLIGHT (this session; do not edit): `Lib/Positive.lean` (csimp Pos.ofNat →
binary), `Backend/{IRC,Regalloc}.lean` (iteration-order fidelity),
`Backend/Cminorgen.lean` + `Cminorgenproof.lean` (sort-order fidelity),
`tests/c` extension with larger programs.

### Continuation checkpoint 101 (2026-10-05)

The first rolling parity batch lands six disjoint source-faithful slices.
`I32` and `I64` now expose CompCert's executable `is_false`, `is_true`, and
`notbool` family with both logical bridge theorems.  Flocq's digit layer now
proves nonoverlapping same-sign remainder/quotient distribution and
`Zdigit_plus`; only the three slice-recombination declarations remain in that
source group.  The computable rounding layer proves sign preservation through
overflow, fitting, auxiliary rounding, exact rounding, and normalization.
`IEEE754_extra.pos_pow` now uses source-shaped logarithmic binary
exponentiation while preserving its specification theorem, and the reals
layer includes the upstream integer-exponent `Float32'.int_round_odd_plus_int`
surface.  Driver configuration validation now reports `pic_supported` before
`response_file_style`, matching OCaml binding order.  Every owned file passes
strict warning-as-error compilation; focused builds reported green except for
one cache-churn retry to be covered by the serialized aggregate verification.
The concurrent allocator/frontend/corpus files remain untouched.

### Continuation checkpoint 102 (2026-10-05)

Driver/runtime parity advances on eight independent surfaces.  The typed plan
executor now checks named/preprocessor inputs at CompCert's first-use boundary;
ARM configurations expose source-shaped `-mthumb`/`-marm` dispatch and help;
linker help and GNU/Diab `-Xassembler` forwarding match their OCaml paths; and
`Driveraux.print_error` renders `MSG`/`CTX`/signed `POS` fragments purely.
Command-line regexes now reproduce OCaml `Str` newline behavior for `.` and
trailing `$`, while nested response-file expansion preserves source order.
The float kernel proves real-free binary64/binary32 `mul2_add`.  The reference
interpreter now has bounded C-string extraction, the complete source conversion
parser with executable integer/string/pointer/`%g` formatting, symbol-only
external-argument conversion, and a pure `printf` external runner that returns
both emitted text and its syscall trace/result.  Exact `%a`/`%e`/`%f` rendering
and the final IO/process-exit loop remain explicit follow-up work.  All owned
files pass strict warning-as-error compilation and their focused builds; the
rolling worker wave and the separate allocator/frontend/corpus edits continue
outside this checkpoint.

### Continuation checkpoint 103 (2026-10-05)

Frontend, debug, and Coq-export parity advances across nine isolated fixes.
Preprocessing now flushes and aborts on buffered diagnostics before launching
an external command, and readconfig reports horizontal-whitespace-at-EOF as an
ill-formed line.  Debug source files retain `Set.Make(String)` lexical order,
the DWARF statement-list label is source-accurate, and generated GNU/Diab DIEs,
definitions, compilation units, and multi-section ranges reproduce OCaml fold
ordering.  Already-preprocessed export inputs no longer invent a `-dprepro`
artifact; C type identifiers consistently use atom names; and both Csyntax and
Clight `mkprogram` terms include the final `Logic.I` proof argument.  Strict
checks and focused builds pass for every owned module.  Active parser/frontend
workers and Claude's allocator/corpus edits remain outside this checkpoint.

### Continuation checkpoint 104 (2026-10-05)

Parser/runtime parity advances across six source boundaries. Error reporting
now treats lexer positions and sanitization as UTF-8 byte operations, including
safe `???` fallback for invalid spans. Extended-assembly constraints reproduce
OCaml `Str`'s before-newline `$` behavior. Switch normalization removes four
artificial 10,000-step cutoffs in favor of total structural recursion, while
the default packed-structure pass reconstructs the builtin environment needed
to emit byte-swap calls. AIS offsets use signed low-32-bit OCaml formatting.
The interpreter now follows the source pattern-match order for integer/float
length diagnostics and preserves the raw, flag-ignoring string/pointer paths.
Strict checks and focused builds pass for the owned modules. The rolling worker
wave and Claude's allocator/corpus work remain disjoint and in flight.

### Continuation checkpoint 105 (2026-10-05)

ABI and serialization parity advance in five isolated modules. Structure
passing now follows OCaml's observable right-to-left effect order, reverse
flattened-parameter allocation, repeated pointer/array inner rewrites, and the
source's double `_res` fresh allocation. Assembly auxiliaries gate the GNU
non-executable-stack note on Linux/BSD. JSON helpers expose left-to-right
effectful array rendering, while JSON AST address offsets use signed low 32
bits. Standalone Fileinfo now carries explicit `Printlines` source cursors,
appends source text after GNU/Diab directives under `-S`/`-dasm`, and preserves
duplicate-binding shadowing. Strict checks and focused builds pass; the final
aggregate build waits for the active rolling workers and Claude-owned files.

### Continuation checkpoint 106 (2026-10-05)

All five diagnostic IR printers now preserve their source formatting and
symbol tables. Cminor no longer prints OCaml Format's zero-width `@,` break as
a comma. RTL, LTL, Mach, and XTL thread the supplied `extern_atom` equivalent
through operations, addresses, calls, externals, and builtin/debug symbols;
their default `$<id>` fallback remains unchanged. The x86 Mach-O target also
prints custom sections in segment-then-section order. Every owned file passes
warning-as-error compilation and its focused build; PrintOp and the remaining
rolling slices are still in flight and will receive aggregate verification.

### Continuation checkpoint 107 (2026-10-05)

AIS annotation validation is now connected at its original C2C call site.
The pure `AisAnnot.validate_ais_annot` result is replayed through the parser's
diagnostics monad before annotation conversion, preserving source locations,
ordinary validation errors, and the `-Wwrong-ais-parameter` and
`-Wunused-ais-parameter` warning classes without changing generated programs.
A focused replay guard checks error/warning counts, ordering, and warning-key
rendering. Strict compilation and the 55-job focused C2C build pass; DWARF
bookkeeping remains the only documented C2C side-effect boundary.

### Continuation checkpoint 108 (2026-10-05)

The shared AST printer now reproduces OCaml `%S` escaping over UTF-8 bytes for
external-function names and debug atoms, including named control escapes and
three-digit decimal escapes. Builtin stack/global pointer offsets now follow
the extracted `Ptrofs.int` through `camlint_of_coqint` behavior and print their
signed low 32 bits instead of interpreting the full target pointer width.
Focused guards exercise control and non-ASCII escaping, atom propagation,
signed integer widths, offset truncation, and nested builtin arguments and
results. Strict compilation and the 46-job focused build pass.

### Continuation checkpoint 109 (2026-10-05)

Flocq's remaining signed slice-recombination surface is proved in source
order. `Zslice_slice` composes nested slices, `Zslice_div_pow_scale` relates a
truncated quotient slice to a scaled longer slice, and `Zplus_slice` recombines
adjacent slices after restoring the upper rank. The proofs retain generic
radices, signed indices, and truncated integer semantics, using digit
extensionality and an explicit same-sign argument rather than an escape hatch.
The old deliberate-drop note is removed. Warning-as-error compilation and the
954-job focused build pass.

### Continuation checkpoint 110 (2026-10-05)

Assembly address initializers now use the selected target printer's symbol
spelling, as `backend/PrintAsm.ml` does, instead of the ELF-only symbol-offset
helper. This restores Mach-O underscore prefixes while retaining signed
64-bit pointer offsets and the source's ` + -n` formatting. Focused guards pin
the macOS negative-offset case and confirm that the GNU-stack note is emitted
for Linux but omitted for macOS. Warning-as-error compilation and the 52-job
focused PrintAsm build pass.

### Continuation checkpoint 111 (2026-10-05)

The source interpreter's floating `printf` boundary is now executable without
an FFI escape. Exact natural-number formatting covers `%f`, `%e/%E`, `%g/%G`,
and lowercase `%a`, with half-even rounding, signed zero, subnormals,
infinities/NaNs, alternate forms, case, precision, and sign/width/zero/left
padding. The source's argument and length-modifier dispatch is retained,
including intentionally unsupported `%A`. Focused guards cover the boundary
cases, and a 693-case corpus matched OCaml 4.07.1 byte-for-byte. Strict
compilation and the 56-job focused interpreter build pass.

### Continuation checkpoint 112 (2026-10-05)

Debug initialization now exposes source-shaped `init_debug`, `init_none`, and
`init` selection, defaults to `Configuration.gnu_toolchain`, and retains the
former `implementation` API as an alias. Guards cover all debug depths, `-g0`
field preservation, DWARF versions, non-GNU rejection, exact help text, and
GNU/Diab/disabled dispatch. Version metadata is pinned by executable guards.
The oracle inventory is also corrected: Pipeline already installs the
per-compilation-unit `SimplExpr.FreshIdentOracle`, so every extraction oracle
has a default or per-unit realization. Both driver modules pass strict and
focused builds; concrete debug callback installation remains coordinated with
the active frontend/debug integration slice.

### Continuation checkpoint 113 (2026-10-05)

Driver timing now uses process user-plus-system CPU milliseconds instead of a
wall clock, retains accumulated time across caught exceptions through a scoped
reference, and renders OCaml's `%7.2fs  %s` layout with nearest-even rounding.
Pure extracted functions and effectful Lean actions have separate timing APIs;
`runAndPrint` supplies the explicit safe counterpart of `at_exit`. Compopts is
audited declaration-by-declaration at 10/10 parameters, with a theorem and
mixed executable guard pinning every query-to-field mapping. Strict checks and
focused builds pass for both modules; automatic global exit registration and
driver call-site wiring remain explicit integration choices.

### Continuation checkpoint 114 (2026-10-05)

The map lattices now use CompCert's full sharing-aware combination algorithm
rather than a semantic `PTree.combine` fallback. The port includes
`Node_combine_l/r/2`, structural `xcombine`, `combine`, `opt_beq`, all reuse
certificates, and verified lookup contracts for bottom- and top-defaulting
maps. Both `LPMap1.lub` and `LPMap.lub` route through this implementation, so
unchanged tries are reused with the same four outcomes as extracted
`Lattice.ml`. Guards cover every reuse class plus rebuilt lookups. Strict
compilation and the focused Lattice build pass without proof escapes.

### Continuation checkpoint 115 (2026-10-05)

Two source-ownership mismatches are closed without widening the active
frontend integration boundary. Selection now consumes the public
`Op.builtin_arg_ok` implementation, as `Selection.v` does, instead of carrying
a stale private copy. Debug-information collection now keeps an initialized
`extern` global marked external, matching `DebugInformation.ml`; focused
guards cover extern declarations with and without initializers plus static and
default storage. Warning-as-error checks pass for Selection, Selectionproof,
and DebugInformation. Full focused rebuilds remain deferred until the active
Flocq worker finishes replacing its shared `Round` object file.

### Continuation checkpoint 116 (2026-10-05)

Cleanup now preserves its previously omitted debug-removal effects at a pure
boundary. `programWithEvents` returns the cleaned C program together with
typed global-declaration and function-definition removal events in OCaml's
forward effect order, while retained declarations keep the source pass's
reverse accumulator order. The existing `program : program → program` API is
unchanged as a projection. Mixed guards pin retention, event kinds, and event
ordering; warning-as-error compilation and the focused Cleanup build pass
without proof or evaluator escapes.

### Continuation checkpoint 117 (2026-10-05)

The assembly printer's Fileinfo boundary now carries the complete immutable
source-line state instead of omitting `Printlines.copy`. `PrintAsmaux.Config`
exposes `-S`/`-dasm`, `PState` stores supplied source contents and per-binding
cursors, and GNU/Diab file-line rendering delegates to the shared Fileinfo
implementation. Guards cover backward cursor movement, missing lines,
duplicate failed opens, numbering, reset/close, and Diab output. Existing
printer signatures remain compatible. Strict compilation and focused
PrintAsmaux/PrintAsm builds pass; whole-program source-content and driver
option forwarding are isolated follow-up boundaries.

### Continuation checkpoint 118 (2026-10-05)

The completed Export surface is now part of the public `LCC` root. All nine
modules—generated definition helpers, serializers, Clight normalization, and
the pure export-driver planner—are reachable through dependency-ordered root
imports with no cycle or back-edge. Their 73-module closure and all nine
focused targets build successfully, and the README now distinguishes this API
exposure from executable export-tool integration. The README also reflects
the existing x86-64 executable pipeline while retaining the concrete debug,
interpreter, and concurrent frontend/allocator parity boundaries.

### Continuation checkpoint 119 (2026-10-05)

Whole-program assembly rendering can now consume source contents through the
public pure `PrintAsm.renderProgramWithSources` boundary. It initializes the
Fileinfo cursors added in checkpoint 117 while preserving every existing
printer API. Guards pin newest-binding shadowing, missing-source behavior,
both `-S` and `-dasm`, and the source-observable order from function symbol
through `.file`, `.loc`, copied comment, and `.cfi_startproc`. Strict PrintAsm
compilation and the focused Fileinfo build pass. Pipeline forwarding of the
two flags and source contents remains deliberately separate from this commit.

### Continuation checkpoint 120 (2026-10-05)

Assembly expansion no longer has to discard its five `Debug.*` side effects.
The emitter carries an explicit `DebugInformation.State`,
`DebugHooks.ofDebugInformation` adapts every scope/live-range/stack-variable
callback, and `expand_programWithDebug` threads and returns that state across
definitions in source order. Existing `expand_program` behavior and its no-op
default remain API-compatible. Kernel guards exercise all five callbacks and
pin scope ranges, variable live ranges, labels, locations, and callback order.
Both changed modules pass warning-as-error elaboration; their focused Lake
build awaits the active shared Round proof repair before aggregate checking.

### Continuation checkpoint 121 (2026-10-05)

The computable Flocq kernel now has a fallback-free proof-carrying path for
normalization, addition, and subtraction. New integer mantissa, shift, digit,
and exponent bounds prove validity through `binary_round_aux`, alignment,
normalization, `SFadd`, and `SFsub`. `SF2B_valid` and
`SF2B_valid_non_nan` materialize those results directly; `Bplus_proved`,
`Bminus_proved`, and `binary_normalize_proved` avoid runtime validity checks
and unreachable fallback values, with equivalence theorems to the compatible
legacy APIs. The legacy signatures remain total for malformed format
parameters, where validity can actually fail. Strict compilation and the
focused Round build pass with no proof escapes.

### Continuation checkpoint 122 (2026-10-05)

The source interpreter now has a bounded, non-exiting execution API for
`First` and `Random` modes. It preserves reduction rules, traces, successor
states, worlds, termination/stuck/fuel status, detailed initialization
failures, stuck-subexpression diagnostics, and callback-owned output—including
bytes emitted before a failed `printf` event conversion. `printf` return and
event lengths now use UTF-8 byte count like OCaml `String.length`; a non-ASCII
guard pins the distinction. `Mode.All` remains explicitly unsupported by the
single-path API because its source algorithm needs a verified executable
equality for proof-carrying states; the existing bounded, non-deduplicating
frontier API is retained. Strict compilation and the 58-job focused build
pass.

### Continuation checkpoint 123 (2026-10-05)

The remaining `Bparse` materialization proof now has its first three
integer-only invariants. The scaled finite quotient is bounded below by the
precision power, that bound yields the required `Zdigits2` inequality, and
the exact finite/finite `SFdiv` shape used by literal parsing is proved
non-NaN. The final switch from `BSN2B'` to `SF2B_valid_non_nan` is not yet
made: validity still needs the `binary_round_aux` exponent precondition,
especially the zero quotient at `emin`. This checkpoint records the honest
supporting slice rather than hiding that branch. Strict compilation and the
8-job focused IEEE754_extra build pass.

### Continuation checkpoint 124 (2026-10-05)

The integrated rolling wave passes a serialized full repository build:
`lake build` completed all 1,830 jobs, including the concurrently modified
frontend and allocator modules. Every owned Lean file also passed direct
warning-as-error elaboration after rebuilding the new Asmexpandaux dependency.
`#print axioms LCC.Compiler.transf_c_program_correct` remains exactly
`[propext, Classical.choice, Quot.sound]`. The only whole-tree escape scan
hits are pre-existing/actively owned `partial def` groups in C2C, Elab, and
Regalloc plus comments mentioning banned evaluators; the next rolling wave is
assigned to the disjoint C2C/Elab groups and the remaining sound parity
boundaries.

### Continuation checkpoint 125 (2026-10-05)

Two proof-carrying runtime boundaries are closed. `IEEE754_extra` now proves
validity of the exact finite division used by `Bparse`, including the
zero-quotient-at-`emin` case, and exposes `Bparse_proved` with an equivalence
theorem to the generic compatibility API. Cleanup can now replay its ordered
typed removal events directly over an explicit `DebugInformation.State`, so
removed globals and functions disappear from the collector while retained and
unrelated entries survive. Both owned modules pass warning-as-error
elaboration and their focused builds; no proof escape or external-owned file
is included in this checkpoint.

### Continuation checkpoint 126 (2026-10-05)

The fallback-free computable Flocq path now covers every arithmetic operation.
Integer-only digit, exponent, division-core, and square-root-core bounds prove
validity for multiplication, division (including zero-mantissa gradual
underflow), square root, and fused multiply-add. `Bmult_proved`,
`Bdiv_proved`, `Bsqrt_proved`, and `Bfma_proved` join the existing proved
addition/subtraction/normalization APIs, each with an equivalence theorem to
its compatible generic API. Strict elaboration and focused Round and
IEEE754-extra builds pass without proof escapes.

### Continuation checkpoint 127 (2026-10-05)

The interpreter now exposes proof-carrying, source-ordered `Mode.All`
exploration. A caller-supplied exact `StateComparator` drives per-level
deduplication, first-representative ID/world reuse, OCaml-style level-local
numbering, and complete transition, callback-output, termination, stuck, and
frontier reports. `execute_all_fuel` includes whole-program preparation while
the older non-deduplicating API remains compatible. A concrete exact
comparator is still an explicit boundary because C states contain
function-valued contexts and memory access maps; the source-shaped OCaml
comparison remains a follow-up runtime-parity path. Strict compilation and the
58-job focused interpreter build pass.

### Continuation checkpoint 128 (2026-10-05)

The extraction-printer boundary now has a pure, typed compiler trace.
`CompilerTrace.transf_c_program` executes the verified pass composition once,
retains every reached Clight, Cminor, numbered RTL, LTL, and Mach hook even if
a later pass fails, and renders enabled dump artifacts with explicit naming
configuration. Its outcome-projection theorem is definitionally tied to
`Compiler.transf_c_program`, so the existing correctness theorem applies
unchanged. The new module is root-exported; effectful artifact writes remain a
small Pipeline integration step while that file is concurrently owned. Strict
compilation and the 157-job focused build pass.

### Continuation checkpoint 129 (2026-10-05)

Parser failures now retain the strongest diagnostics supported by the Lean
front end's actual data. The preparser records the previous token and exposes
structured failure classification; the verified parser reports its concrete
automaton state, lookahead spelling, source-end position, and available line
context while preserving the legacy string API. An inverse parser-state
mapping and source-aware token entry point keep these reports executable.
Non-EOF byte spans and parser-stack fragments remain explicit limitations
because the current token locations and parser failure payload do not carry
them. All three parser modules pass warning-as-error elaboration and their
120-job focused build.

### Continuation checkpoint 130 (2026-10-05)

The C-to-Csyntax conversion layer has no remaining unchecked recursive
definitions. Typedef expansion and function-type projection use bounds derived
from the source type and finite typedef environment; fresh string-literal
search is bounded by atom-table cardinality; expression, lvalue, call, and
argument conversion use a source-node bound; statements, normalized switches,
initializers, and global passes use kernel-checked structural measures. Public
APIs and conversion order are retained, while malformed cyclic typedefs and
impossible private fuel exhaustion take explicit diagnostic paths. Focused
guards cover deep expressions and initializers, normalized switches, typedef
chains and cycles, and atom-name collisions. Warning-as-error elaboration and
the 55-job focused build pass; C2C debug-information callbacks remain the next
separate integration boundary.

### Continuation checkpoint 131 (2026-10-05)

Typed compiler traces now have an explicit filesystem boundary. The new
`CompilerTraceIO` adapter renders and writes every hook reached before a later
compiler failure, preserves deterministic event order, and returns compiler
and dump-write outcomes independently. Write receipts identify the completed
prefix and failed/unattempted suffix; empty or duplicate destinations are
rejected before IO, and an injectable writer keeps tests free of process
globals. The adapter deliberately remains separate from the concurrently
owned executable pipeline. Warning-as-error elaboration and the 158-job
focused build pass.

### Wave 2026-11-03 — stopped unfinished on 2026-11-03, completed as Wave 2026-12-05 below
Baseline re-verified today: build green (1,888 jobs), top-level theorems at
[propext, Classical.choice, Quot.sound], exe builds, tests/run.sh 84/84 run
matches, 46 byte-identical / 38 string-label-only differences.
1. String-literal numbering fidelity (OCaml Hashtbl order) — owns
   `LCC/Cfrontend/C2C.lean`, new `LCC/Lib/OCamlHashtbl.lean`.
2. Csmith differential campaign — owns `LCC/Cparser/*` glue (not C2C),
   `LCC/X86/{Asmexpand,TargetPrinter}.lean`, `LCC/Backend/PrintAsm*.lean`,
   `tests/csmith/`.
3. Upstream benchmarks (test/c, raytracer, spass, …) + performance vs ccomp —
   owns `tests/benchmarks/`, `LCC/Backend/{XTL,Splitting,IRC,Regalloc}.lean`,
   `LCC/Driver/{Pipeline,Timing}.lean` (performance-only edits).
4. Interpreter-mode upstream regression — owns `LCC/Driver/Interp.lean`,
   `tests/interpreter-regression.sh`.
5. Docs consolidation — owns `docs/STATE.md`, `README.md`, the top of this file.

### Wave 2026-12-05 — complete (branch `wave-2026-12-05`, local, not merged or pushed)
Resumed the four unfinished 2026-11-03 tasks with two GPT-6 Astra workers
(through `codex exec`) and two Claude Fable 5.2 workers, one task each, same
working tree, file ownership as in the 2026-11-03 map. Receipts:
`docs/progress/Wave1205-{StringLiterals,Interpreter,Csmith,Benchmarks}.md`.
1. String-literal numbering (Astra; `451dcb6`, `2bdfdd9`): OCaml `Hashtbl`
   order and literal discovery order reproduced; corpus 84/84 byte-identical
   to `ccomp`; `tests/assembly-review.sh` now requires exact matches.
2. Interpreter-mode upstream regression (Astra; `42e558e`, `772e0af`, and the
   orchestrator's `f7886e8`): new `tests/interpreter-regression.sh`, 45/45;
   `-interp -quiet` now prints upstream's fatal diagnostics, and
   `tests/interpreter-cli.sh` expects them.
3. Csmith (Fable; `ca4aedf`, `29e96f6`, notes `7622a40` `33da61a` `41cfa24`):
   the nine 2026-11-03 failures were four wrong rejections from fixed
   recursion fuel in the Cparser glue (now size-derived budgets) and compile
   timeouts in CSE. No miscompilation, crash or wrong rejection found.
4. Benchmarks and performance (Fable; `705af95`, `4a6d699`, `d4dd475`, notes
   through `d089794`): 101/101 upstream benchmark units byte-identical to
   `ccomp`; `Kildall.BBlockSolver.fixpointShared` with a `@[csimp]` lemma
   stops the per-query rebuild of the predecessor map (additive, no existing
   statement or proof changed): spass 8.1x to 3.0x of `ccomp`, and the Csmith
   compile timeouts disappear.
Orchestrator checks at `d089794`: Csmith seeds 1-16, 1001-1300, 2001-2300 give
542/542 judged programs passing and byte-identical; full
`tools/validate-release.sh` passes 11/11 gates with 29/29 suites, receipt
verified independently (`.verification.txt`).
Open items: parser `itemsMap` start-up cost (0.19 s per process, needs a
certificate rebuild); `check-proof-boundary.sh` depends on a PCRE2 ripgrep;
Csmith and benchmark scripts are not run by the validator; Csmith leaves
`platform.info` in its working directory; `-random`/`-all` interpreter modes
and non-default Csmith/optimisation profiles are untested; other CompCert
targets (ARM, AArch64, RISC-V, PowerPC, x86-32) are not ported.

## 2026-12-14 · Post-parity targets · Machine parameters

Added LCC.Target.Spec and checked TargetSpec regressions for the 39 distinct
CompCert target configurations. Pointer offsets now have a parameterized
alternative. The deployed compiler still accepts x86-64 Linux only. Next
connect name and configuration selection to the driver. See
[the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 • Post-parity preprocessing, phases 1–2

The new `LCC.Cparser.Preprocess.physical_iff` and regression tests pass, as
does the root build. See [the lane notes](docs/progress/PostParity-preprocess.md)
for domain limits and proof audit. Next implement phase 3 tokenization.

## 2026-12-14 • Elab lane • Shared typed C observation

Built `LCC.Cparser.CSemantics` and passed `lake env lean tests/CSemantics.lean`
on real Elab and transform outputs (13 cases). The new evaluator defines a
partial signed-int observation only. Elab remains unverified. Next, prove
soundness for a Cabs-to-C typing and translation validator. See
[the lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity RISC-V · ABI foundations

RV32 ILP32D and RV64 LP64D share the target model of ed8874b. The
register banks, calls, frame layout, structural proofs and ABI tests
build, including the root. No driver capability changed. The next step
is integer operation selection and verified instruction generation.
See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · ARM32 target and register layer

See [PostParity-arm](docs/progress/PostParity-arm.md). ARM and Thumb2 modes,
32-bit operand syntax, signature projection, registers, index/name proofs and
constraints build explicitly. ARM tests pass. Next implement EABI and hardfloat
calling conventions. The driver and compiler theorem remain x86-64 only.

## 2026-12-14 — PowerPC register and ABI checkpoint

`LCC.PowerPC` now imports the PowerPC target configuration, operation syntax,
register tables and EABI calling convention. Explicit module builds, root build
and `tests/PowerPC.lean` passed. No production target enabled. Next port
stack layout and instruction semantics. See [PowerPC](docs/progress/PostParity-powerpc.md).

### 2026-12-14 — Post-parity x86, IA32 calling convention

Added IA32 address arithmetic and Linux/BSD machine and ABI semantics in
`LCC/X86_32`. The stack round-trip and non-overlap proofs use the shared
`loc_arguments_32` algorithm. Explicit module builds, `lake build LCC` and
`lake env lean tests/X86_32.lean` passed. See
[PostParity-x86](docs/progress/PostParity-x86.md). The driver stays scoped
to x86-64 Linux. Next, lower scalar Cminor functions to IA32 instructions.

## 2026-12-14 — post-parity AArch64 conventions

Added a separately importable AArch64 target, operator syntax and typing,
register tables and both argument layouts. Kernel proofs cover argument
acceptability, non-overlap, typing and count. Explicit module builds,
`lake build LCC.AArch64 LCC` and `lake env lean tests/AArch64.lean` passed.
See [the AArch64 record](docs/progress/PostParity-aarch64.md) for the Apple
small-integer caveat. Next add operator evaluation with target NaN rules.
Code generation and driver integration remain open.

## 2026-12-14 — post-parity lexer

* Proved successful string concatenation groups maximal runs, preserves
  contents, encoding rules, locations, other tokens and the final EOF.
  Built Lexer, LexerProof.Merge, LexerProof and LCC. Axiom checks pass.
  See docs/progress/PostParity-lexer.md for exact limits and next steps.

## 2026-12-14 — Post-parity parser, finite words

Kernel-checked the grammar's single-final-EOF property and proved exact,
fuel-bounded acceptance of the real token wrappers. Explicit modules, root
(1,891 jobs), parser regressions and axiom receipts passed. See
[the parser record](docs/progress/PostParity-parser.md). The pre-parser and
source wrappers remain to be connected next.

## 2026-12-14 — pipeline, real oracle selection and frontend handoffs

The driver now has post-parity proof modules described in
[PostParity-pipeline](docs/progress/PostParity-pipeline.md).
`FrontendHook.run_decompose` exposes every successful handoff from source checks
to C2C. `Pipeline.compile_csyntaxTrace_correct` instantiates the existing
simulation with real options and oracles. The pure and debug-aware emission
lemmas recover exact successful expansion and rendering calls. Root and module
builds and the five kernel receipts pass. Next prove profiled and traced
allocator equivalence and lift the result through driver IO. Text semantics,
frontend semantics, external tools and OS effects remain outside these proofs.

## 2026-12-14 • Post-parity preprocessing, tokens

`tokens_sound`, token regressions and the root build pass. The
[lane notes](docs/progress/PostParity-preprocess.md) record shared lexical
tables and scope limits. Next implement macro expansion.

## 2026-12-14 — post-parity benchmark lane, runner

Added the opt-in [generated-code runtime suite](tests/benchmarks/RUNTIME.md).
Six fault checks and a 25-program, two-pair smoke run passed. Two upstream
inputs failed signed-shift UBSan screening and are excluded. No compiler or
proof changes. Next collect the full baseline and profiles as detailed in
[PostParity-bench](docs/progress/PostParity-bench.md).

## 2026-12-14 — PowerPC activation records

The EABI layout now has separation-logic, range and alignment proofs.
Explicit module, root and PowerPC regression checks pass. Next build a
checked integer Cminor leaf-function path to PPC. [Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — post-parity binary, ELF evidence

Built `LCC.X86.Binary.Elf` and the root. Proved ELF64 function lookup, uniqueness,
file-byte correspondence and RX segment witness characterization. LCC return42
object and PIE/non-PIE regression tests passed, including malformed-file checks.
No current build failure. Machine-code and relocation checks remain next.
See [PostParity-binary](docs/progress/PostParity-binary.md).

## 2026-12-14 — post-parity/helpers, unsigned conversions

Proved the x86-64 arithmetic for all three unsigned conversions against
`builtin_function_sem`. Both conversion directions use the runtime's exact
branches and constants. The double-to-unsigned result is conditional on a
defined source conversion. Explicit module and root builds passed, as did
`lake env lean tests/RuntimeConversions.lean`, including three standard-axiom
checks. Next connect the executable code bytes to SysV registers and
`Asm.Step`. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 · Post-parity printer · AT&T operands and label allocation

Kernel proofs for real register and condition spellings, plus mixed branch /
literal allocation and temporary freshness. Both new modules and
`tests/PrintAsmProof.lean` pass. No new axioms. Full instruction and program
round-tripping remains open. Next decode instruction groups and ELF directives.
See `docs/progress/PostParity-printer.md`.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 1
- Added `LCC.X86.AsmexpandProof` and `.Machine`. For a successful
  `expand_program {}` whose silent closed executions pass the executable
  comparison, `expand_program_correct` proves backward simulation from
  pre-expansion Asm to an expanded machine with stack-based calls/returns.
  Global symbols and successful memory initialization are preserved without
  the execution check. No CLI change.
- Explicit module and root builds, `lake env lean tests/AsmexpandProof.lean`
  passed. Five axiom checks list the three standard axioms. See
  `docs/progress/PostParity-expand.md` for scope.
- Open: fuel exhaustion, external interactions, unsupported expansion-only
  instructions, and unchecked programs. Next prove frame effects and label
  relocation independently of bounded execution.

## 2026-12-14 — post-parity transforms, Cleanup projection

`LCC.Cparser.CleanupProof` proves the accumulator and callback order of
`programWithEvents`, export retention, and ordered resolution for collected
identifiers. Explicit builds of Cleanup, CleanupProof and LCC passed.
`tests/TransformCleanup.lean` passed with only propext and Quot.sound.
Reference completeness and execution preservation remain open. Next connect
the result to CSemantics and validate the driver passes. See
`docs/progress/PostParity-transforms.md`.

## 2026-12-14 · Post-parity targets · Driver selection

LCC.Target.Selection and LCC.Driver.Target prove exact name and .ini lookup
and admission of only the built-in target. Both executables reject conflicting
-target requests even when -conf or COMPCERT_CONFIG overrides the file lookup.
The root and executable builds, Lean checks, target CLI and existing driver CLI
tests pass. Next instantiate target-dependent machine and memory operations.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — Post-parity C2C, expression validation

Built C2CExit and C2CExpr explicitly and ran the LCC root build successfully.
All four probes in tests/C2CExpr.lean show only the three standard axioms.
These proofs cover all-order Csem evaluation for successful pure expressions.
The C2C program boundary remains open. Next implement the statement and
program checker. See docs/progress/PostParity-c2c.md.

## 2026-12-14 • Elab lane • Expression proofs

Built `LCC.Cparser.ElabExprProof` and root, passed
`lake env lean tests/ElabExprProof.lean`. Validator soundness, completeness,
literal range and semantic agreement under compatible bindings have only
the three standard axioms. This is an opt-in signed-int expression fragment.
Next, extend the proof to statements and main. Details in
[the lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · ARM32 calling conventions and frames

[PostParity-arm](docs/progress/PostParity-arm.md) records result and argument
typing and placement, tail-call and frame bounds proofs, and the tests. Builds
and tests pass. Numerical frame bounds still need a memory model. Next port
Mach-to-Asm including both immediate encodings.

## 2026-12-14 • Post-parity preprocessing, macros

`expand_sound` proves the restricted macro expander correct and
`Expands.normal` proves the absence of unexpanded macro names. Regressions
and root build pass. [Lane notes](docs/progress/PostParity-preprocess.md)
list omissions. Next parse and execute directives.

## 2026-12-14 · Integration · Traced driver and checked expansion

Merged first checkpoints from all 18 lanes. The new
`LCC.Integration.compileExpanded_correct` proves Csem to expanded x86
backward simulation for accepted non-debug silent runs. Full
`tools/check-post-parity.sh` passed, including 22 Lean test files, the
five core axiom receipts, 8,720 audited declarations and 84/84 corpus runs
and byte-identical assemblies. No current failures. Next connect frontend
validators. See [scope and remaining stages](docs/progress/PostParity-integration.md).

## 2026-12-14 — post-parity transforms, signed-int validation

`TransformProof.validate_eq` proves equal CSemantics observations for two
programs with an accepted symbolic translation certificate. This includes
Unblock's real initializer hoisting and Rename's change of local names on
the tested inputs. Both the explicit module builds and LCC passed. The
driver-level regression and four axiom checks passed. Next expose each stage
of transformWithDebug and handle structured switches. Details in
`docs/progress/PostParity-transforms.md`.

## 2026-12-14 — Post-parity C2C, validator for actual translations

C2CStmt and C2CProof build explicitly with the elab CSemantics dependency
(3ba1999). The real converter wrapper certifies exact Csem behavior for
validated closed programs. Root build and 11 frontend guards pass. All four
new probes report only standard axioms. Local assignment checks are next.
See docs/progress/PostParity-c2c.md for the acceptance boundary.

## 2026-12-14 • Post-parity preprocessing, directives and includes

The new pure `LCC.Cparser.Preprocess.run` has a soundness theorem over source
and output strings, initial definitions and header contents. All new tests
and root build pass. See [lane notes](docs/progress/PostParity-preprocess.md)
for restricted grammar and open work. Next add the actual frontend bridge.

* Added verified prefix splitting and independent grammars for numeric
  constants, literal bodies, comments and directive effects. Explicit builds,
  root build (1,895 jobs) and axiom checks pass. Next connect keyword and
  punctuator proofs and the token loop.

## 2026-12-14 · Post-parity printer · Instruction groups

Added `LCC.X86.ATTCode`, with proofs of exact partitioning, uniqueness given
context and hints, and recovery at an arbitrary instruction index. Module,
root and tests passed including real output examples of 172 constructors.
Next construct the context from the emitted ELF directives and check the
whole program. See `docs/progress/PostParity-printer.md` for limits.

## 2026-12-14 · Post-parity targets · Floating-point semantics

Added target-parametric binary32 and binary64 arithmetic and conversions.
Proved cross-target agreement up to NaN payloads and exact specialization
to current LCC operations. The root and TargetFloat regressions pass. Next
connect target-dependent C layout and access modes. Details in
[the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — post-parity AArch64 operator semantics

Implemented AArch64 operator, addressing and condition evaluation with
shared target-specific Flocq arithmetic. Proved non-move result typing and
the key negation, symbol, memory independence and stack/offset laws.
Explicit module builds, the integrated root and tests/AArch64.lean passed.
The [AArch64 record](docs/progress/PostParity-aarch64.md) lists the remaining
injection and less-defined-value lemmas. Next implement assembly and immediate
materialization. The driver remains closed.

## 2026-12-14 — PowerPC Cminor leaf functions

Added an executable word fragment and Cminor compiler with a general
`Leaf.compile_correct` result for successful translations. No external
driver path enabled. Explicit and root builds and PowerPC tests passed.
Next encode, decode and test big-endian instruction bytes.
[Scope](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — post-parity benchmark lane, measured baseline

At `5dfcb87` the 25-program fixture gate passed 500 timed runs and 75
preflights. The 15 primary workloads measured 1.404× GCC 11.4.0 `-O3` by
geometric mean of median paired process CPU ratios. Ten GCC flag probes,
16 corrected Callgrind profiles and 10 Python tests passed. Wrapped
`lake build LCC lcc` succeeded with unchanged executable hash. See
[PostParity-bench](docs/progress/PostParity-bench.md) for the raw data,
diagnostic exclusions, shared-host limits and ranked proof obligations.
After pipeline formalisation, start with bounded small-leaf inlining.
No optimisation or Lean change in this checkpoint.

## 2026-12-14 — pipeline, allocator observations

`Regalloc.regalloc_with_trace_result` and `RegallocProfile.run_result`
now establish exact `Res` equality for both instrumented allocator paths.
The IO theorem concerns every normal return, at arbitrary worlds. It allows
instrumentation failures. No compiler computation changed. Both allocator
modules, `LCC.Driver.IOProof`, root and eight kernel receipts pass. Next
connect all timed compiler passes, validation and the actual driver dispatch.
See [PostParity-pipeline](docs/progress/PostParity-pipeline.md).

## 2026-12-14 — post-parity transforms, production bridge

`Cleanup.evalProgram_preserved` and `elaborated_program_preserved` preserve
defined closed observations without a certificate. `traceTransforms_erase`
is exact for FrontendHook.transformWithDebug including diagnostics and scope
events. `transformWithDebug_validated` proves equal observations under
per-pass validation. The explicit builds and root build (1894 jobs) passed.
Both test files pass after separating rejection tests from the positive
stage checks. Next extend structured switch semantics.

## 2026-12-14 — Post-parity parser, identifier classification

The real pre-parser conserves the source stream up to identifier classes.
Proved local lookup, shadowing, override and scope rules. Root (1,892 jobs),
explicit builds, regressions and axiom checks passed. Full grammar-level
scope correctness remains open. Next, connect the source wrappers. See
[the parser record](docs/progress/PostParity-parser.md).

## 2026-12-14 · ARM32 Mach to pre-expansion assembly

[PostParity-arm](docs/progress/PostParity-arm.md) describes ARM and Thumb2
Mach program translation, structural proofs, immediate decomposition proofs,
and tests. Root and explicit builds pass. Execution and simulation are pending,
starting with ARM-specific values and instruction semantics.

## 2026-12-14 · Post-parity RISC-V · Cminor integer leaves

Added an integer selector, register-only assembly semantics, immediate
decomposition, a checked Cminor leaf compiler and a kernel proof from
Cminor.EvalExpr to the returned register. Explicit builds and the root
succeeded. Assembly printing and execution tests are next. See
[the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 — post-parity/helpers, checked SysV conversion bytes

`LCC.Runtime.Leaf` and `LCC.Runtime.Call` validate and run all three
x86-64 conversion helpers. `invoke_after_push` proves a matching LCC
`Asm.Step` with equal memory at helper entry and return and register
refinement. Both modules and root built. The five theorem checks report
standard axioms only. Linked-library test accepted 6 real slices and rejected
10 damaged variants. The host image extraction, symbol correspondence,
machine model and caller frame are still boundaries. Next cover SysV
variadic helpers. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 • Elab lane • Whole-function validation

Built the new Elab bindings, statements, proofs and root and passed
`tests/ElabProof.lean` (16 successes, 12 rejections, 6 output corruptions).
`validate_sound` and `checkedElab_sound` prove signed-int main preservation
for checked outputs, including stamped locals, assignment and early returns.
All five axiom checks used only the standard three. The standalone checker
does not cover arbitrary Elab output. Next, connect the actual integer scanner
and extend the fragment. See [the lane note](docs/progress/PostParity-elab.md).

### 2026-12-14 — Post-parity x86, executable IA32/SSE2 leaf lowering

`LCC.X86_32.compile_correct` connects two real Cminor steps with the
IA32 word-stack instruction model. Native Linux differential passed for
five GCC-called functions across 4,096 input vectors. Explicit builds and
root passed (1,897 jobs). [Receipt](docs/progress/PostParity-x86.md).
The restricted API rejects unsupported operations, signatures and targets.
Next, implement separate SysV and Win64 ABI bridges for x86-64 platforms.

## 2026-12-14 • Post-parity preprocessing, frontend

`LCC.Driver.Preprocess.checkedRun_sound` reaches the real FrontendHook
entry point. The explicit bridge, C2C regression and root build pass.
[Lane notes](docs/progress/PostParity-preprocess.md) list restrictions.
Next validate external output against the checked source derivation.

## 2026-12-14 — PowerPC instruction bytes

Added a big-endian binary path with kernel-checked decoding and a separate
GNU text printer. The LLVM assembler produced identical bytes for the
272-byte test. Next lift the leaf result to closed Cminor and restricted
Csyntax mains. [Scope](docs/progress/PostParity-powerpc.md).

## 2026-12-14 · Integration · Restricted source to expanded x86-64

`LCC.Integration.compile_behavior` now connects the signed-int source evaluator
to every expanded behavior on successful checked compilation. The three new
modules, root (1,996 jobs), 15 source checks and nine axiom queries passed.
No current failures. The standard CLI and executable behavior remain outside.
Next connect lexer derivations and actual ELF artifact validation.
See [the integration notes](docs/progress/PostParity-integration.md).

## 2026-12-14 — Post-parity C2C, local scalar assignments

Validated ordinary local writes and all operand reduction orders in Csem.
Explicit module and root builds, 15 frontend guards and five standard-axiom
checks passed. Next add short-circuit operators. See PostParity-c2c.md.

## 2026-12-14 — post-parity transforms, switch semantics

Extended CSemantics and symbolic validation for structured signed-int
switches. Fall-through, break, negative keys, and no match passed driver
tests. Explicit builds of CSemantics and TransformProof, root build and
both focused tests passed. Next prove the structured SwitchNorm grouping
directly. See `docs/progress/PostParity-transforms.md`.

## 2026-12-14 — Post-parity parser, text entry points

Verified the two text checks and related successful source parsing to the
actual lexical stages and an LR derivation with the exact Cabs result.
Explicit builds, root (1,893 jobs), regression tests and axiom checks
passed. Full-word composition takes two lexer EOF lemmas. Next, strengthen
the global classification invariant. See
[the parser record](docs/progress/PostParity-parser.md).

* `Lexer.tokenize_sound` now proves a lexical derivation of the entire input
  for successful calls. `Stream.wellFormed` gives a bounded body, excludes
  classified identifiers, and proves exactly one terminal EOF. The root
  build passed (1,898 jobs), along with the axiom checks and targeted tests.
  Next prove adequacy of the loop bounds and connect the located scanner.

## 2026-12-14 — post-parity binary, AMD64 instruction streams

Added proof-producing integer encoding, ELF RELA checks and the closed-function
`Binary.validate_sound` and `Binary.validateCompilation` gates. All five
additional modules and root built. Tests of the checker and ordinary LCC
executions passed on five programs in each of two link modes, with malformed
artifacts and unsupported data rejected. The theorem concerns structural and
PC-relative facts, with no claim about machine execution. Next, prove a
constant-return leaf execution theorem. [Details](docs/progress/PostParity-binary.md).

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 2
- `Frame.lean` proves exact non-variadic emitter equations and lifts
  straight-line execution to fetched instructions. `Simulation.lean` proves
  the layout from Stacking and Asmgen and local simulations of frame entry,
  exit, stack-based call and return. These results are independent of fuel.
- Explicit build of both modules, parent and root passed. The regression file
  passed, with 12 axiom reports all within the standard three. Scope and
  hypotheses in `docs/progress/PostParity-expand.md`.
- Open: preservation through arbitrary bodies, labels and return PC mapping,
  varargs. Next cover relocation and the constant-return family.

## 2026-12-14 · Post-parity targets · C machine and storage layout

Target.Machine and Target.Layout connect the architecture model to Cutil,
Frontend, AST and Ctypes, including target-indexed aggregate environments.
Proved exact specialization, field bounds, alignment and non-overlap. Root
and TargetLayout checks pass. Next port byte and opaque pointer storage.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — pipeline, compiler pass timings and real mode selection

Profile erasure now covers all compiler passes, the checked allocation
traversal, full typed dumps and compiler errors. `compileTranslation_result`
and `compileTranslation_correct` discharge both allocator callbacks for
the actual driver. Extracted the existing IO dispatch and preprocessed
reader into named functions without changing the flags or pass order.
Root, executable, three modules, all 13 kernel checks, allocation and timings
smoke tests pass. Next establish input-read to assembly-emission provenance
for `compileCFile` in [PostParity-pipeline](docs/progress/PostParity-pipeline.md).

## 2026-12-14 • Post-parity preprocessing, external validation

The new `validate_sound` and `validatedRun_checked` tie actual candidate
strings to derived spellings and the real frontend result. Both GCC fixture
modes, mutation tests and the root build pass. [Lane notes](docs/progress/PostParity-preprocess.md)
record coverage. Next prove determinism of derivations.

### 2026-12-14 — Post-parity x86, 64-bit system selection

`LCC.X86_64.compileCsyntax` selects the existing SysV pipeline and printer
for Linux, BSD and macOS. Successful compilation implies backward simulation
to its pre-expansion result. Cygwin has separate Win64 ABI definitions and
is rejected by this SysV path. Explicit builds and root passed (1,900 jobs).
Linux executed, macOS and BSD cross-assembled. See the
[receipt](docs/progress/PostParity-x86.md). Next, Cygwin scalar lowering.

## 2026-12-14 · Integration · Full token word and binary file validation

The restricted source result now includes exact lexer through Menhir
derivations and `checkFiles_sound` for supplied object and executable bytes.
137 library targets and 36 Lean test files passed. Checked real PIE and
non-PIE artifacts and rejected mutations. File guarantees are structural.
Next connect the byte machine, renderer readback and file IO. See
[checks and scope](docs/progress/PostParity-integration.md).

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 3
- `Relocation.lean` proves exact whole-function expansion and relocation of
  instruction boundaries and first-hit labels for non-variadic functions
  under the stated restrictions. `ConstantMain.lean` proves backward
  simulation without a checker-success hypothesis for every 32-bit constant
  in the four-instruction source main shape. See
  `docs/progress/PostParity-expand.md`.
- Four explicit module builds, root build, regressions and 18 axiom reports
  passed. Remaining work includes arbitrary bodies, builtins, variadic
  prologues, I/O and divergence. Next extend support for pure builtins.

## 2026-12-14 — post-parity binary, byte-executed constant main

The new optional `Binary.compileConstant_sound` result consumes real compilation
and file validation. It proves six projected x86 instructions return the
checked 32-bit constant with explicit stack and file-backed memory. Built
Leaf, Machine, Run, Constant and root. All PIE/non-PIE tests passed, including
a signed immediate and checks for matching corruption in both files.
Execution is restricted to the constant-return frame. Next, derive general
mapped call-site evidence. [Details](docs/progress/PostParity-binary.md).

## 2026-12-14 · Post-parity printer · Whole-program recovery

`LCC.Backend.PrintAsmProof.checkedRender` checks actual non-debug
`PrintAsm.renderProgram` text against a conservative Linux ELF reader.
Kernel proofs recover all instructions and initializer values on success,
given the documented declaration, type and grouping metadata. Module, root
and regression builds passed. Initial corpus test 62/84 then all four
varargs cases passed after accounting for the expander's extra runtime name.
Eighteen files have erased low-word views. Next address those separately.
No claim for host assembly or debug. See `docs/progress/PostParity-printer.md`.

## 2026-12-14 — pipeline, file compiler IO

`LCC.Driver.CompileFileProof` recovers actual input and emission IO transitions
for successful default-frontend `compileCFile` runs. This includes the precise
pure frontend output, traced compiler and successful dump receipt, core
simulation and both expansion/rendering paths. `compileCFile_plain` isolates
the non-debug expander and printer for integration. Explicit and root builds
and 17 kernel receipts pass. Filesystem semantics and tool fidelity remain
open. Next connect the executable plan loop per
[PostParity-pipeline](docs/progress/PostParity-pipeline.md).

## 2026-12-14 • Post-parity preprocessing, determinism

`Translates.unique` and `run_fuel_independent` pass kernel audit, regressions
and root build. Next prove sufficient-budget completeness. See the
[lane notes](docs/progress/PostParity-preprocess.md).

## 2026-12-14 — Post-parity C2C, conditional expressions

Csem validation covers short-circuit, conditional and comma expressions,
with direct safety and rank proofs. All explicit and root builds, both
probe files and 21 frontend guards passed. Next add normalized switches.
See docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, switch and break

Added validated switch dispatch, fall-through and break. Explicit module
builds, LCC root, 25 guards and ten axiom checks pass with CSemantics from
transforms 5efa096. Next prove direct arithmetic conversion properties.
See docs/progress/PostParity-c2c.md.

* Proved `Lexer.run_bound` and `Lexer.runLocated_project`. Larger loop
  budgets preserve results and located token erasure agrees with ordinary
  scanning. Explicit builds, root (1,900 jobs) and axiom tests pass. Next
  check exact byte offsets for successful scans.

## 2026-12-14 • Elab lane • Direct integer scanner proof

Built `LCC.Cparser.ElabIntProof` and root, passed `tests/ElabIntProof.lean`.
Proved the actual Elab scanner agrees with fitting 64-bit positional values
after case normalization, and unsuffixed signed-int literals elaborate with
the correct value, kind, spelling and unchanged states. All three axiom
checks report only standard axioms. Remaining inputs are outside these
theorems. Next, widen effect statements. See
[the lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — post-parity transforms, direct switch proof

`SwitchNorm.normalizeSwitch_structured` uses exactly the real branch guard.
It proves the action leaves state and diagnostics unchanged and every store
observes the same switch outcome. Explicit SwitchNorm and proof builds,
LCC (1895 jobs), driver regressions and axiom checks passed. Next relate packed
integer initializers to Memdata and the byte-swap builtins.

## 2026-12-14 — post-parity transforms, packed integer initializer proof

PackedStructsProof connects the real constant initializer rewrite to
Memdata encodings and Builtins0 byte-swap operations. Explicit PackedStructs
and proof builds, LCC (1896 jobs) and TransformAggregates passed at the
standard three axioms. Next fix and prove the split-argument word count
above the old 1024-byte cap. See `docs/progress/PostParity-transforms.md`.

## 2026-12-14 · Integration · Source to linked byte execution

`checkLeaf_sound`, `checkLeaf_runs` and `compileCFile_leaf` compose the
restricted source, printer, ELF and projected AMD64 execution proofs for
constant-return main frames. The source result is proved equal to the
literal. Both new module builds, root and PIE/non-PIE checks passed.
General functions, startup and hardware remain open. Next integrate remaining
stage and target changes. [Details](docs/progress/PostParity-integration.md).

## 2026-12-14 — post-parity transforms, effect expressions

Adopted the shared effect lowering from elab commit 04c9426. Updated the
symbolic proof for increment, decrement and compound assignment. Explicit
builds and root build passed, including TransformValidation on those cases.
Next derive the split-argument bound from the aggregate size.

## 2026-12-14 • Elab lane • Typed C effect statements

Extended the shared target evaluator for compound assignments and effect-only
increment/decrement. Rebuilt CSemantics, ElabStmtProof, ElabProof and root,
and passed all 20 cases of `tests/CSemantics.lean`. Next, extend source
typing and the preservation theorem. [Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Compound and step update preservation

Built ElabEffects, ElabStmt, ElabStmtProof, ElabProof and root.
`tests/ElabProof.lean` passed 21 successes, 15 rejections and six corruptions.
The proof includes typed lowering and store effects of all discarded
signed-int updates on simple variables, with only standard axioms.
Next, prove expansion of local declaration lists.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Grouped declaration expansion

Proved that signed-int declarator groups can be split in order, and extended
validation to check their typed outputs. Built ElabStmt, ElabStmtProof,
ElabProof and root. Seven standard axiom checks and the expanded
`tests/ElabProof.lean` passed. Next, connect structured switch validation.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — Post-parity parser, global typedef provenance

Proved a resolution history and earlier declaration evidence for every
nonbuiltin typedef-name use on unclassified input. Added constant-index
checks for typedef declarations and scope restoration. Explicit and root
builds, native compiler, regression and axiom checks passed. The native
compiler matched ccomp on all 84 assemblies and all 84 status/stdout pairs.
See [the parser record](docs/progress/PostParity-parser.md). Next, abstract
the source result over independent lexer and literal-merging relations.

## 2026-12-14 — Post-parity parser, unconditional grammar fuel bound

The kernel checks all production bounds and proves the driver's log fuel
suffices for every grammatical word. Semantic results are unique. Explicit
modules, root (1,896 jobs), tests and axiom receipts passed. Next, investigate
a step bound on malformed LR words. See
[the parser record](docs/progress/PostParity-parser.md).

* Located scanning now has UTF-8 offset, line-start, non-overlap, positive
  token width and final EOF bounds theorems. The Position module, LexerProof,
  LCC (1,901 jobs) and axiom tests pass. Next connect raw UTF-8 decoding.
* Proved exact UTF-8 decoder success iff the original ByteArray is the
  canonical encoding of the result, plus correspondence of all byte
  entry points to the String scanner. Bytes, LexerProof, LCC (1,902 jobs)
  and axiom/regression tests pass. Next eliminate executable negative
  guards in the declarative lexical rules.
* Replaced all negative scanner guards on lower-priority lexical rules with
  spelling exclusions. Proved completeness for spans, openings, line markers
  and pragmas. Explicit modules, LCC (1,902 jobs) and axiom tests pass. Next
  expose direct source spelling witnesses for token occurrences.

## 2026-12-14 — Post-parity C2C, direct expression proof

Proved conversion and semantic agreement for arbitrary closed signed-int
expression trees with no validator premise. The production converter is
unchanged. C2C, C2CDirect and LCC built, tests passed, all probes show
standard axioms. Next lift to statements. See PostParity-c2c.md.

## 2026-12-14 · Post-parity printer · Low-word views

Optional `PrintAsmProof.Views` checker with explicit layout metadata.
Unconditional byte identity after removing only `Pmovls_rr`, typed low-word
step and conditional full reconstruction proved. Explicit build, root and
Lean tests pass with standard axioms only. Corpus coverage 66/84 strict and
83/84 with layout. Both reject a missing ISO inline body. Next prove textual
location of arbitrary instructions. See `docs/progress/PostParity-printer.md`.

## 2026-12-14 · Post-parity printer · Full-file locations

The reader now certifies contiguous spans in the complete input. Proved
`printed_fetch`, `Views.printed_visible_fetch` and both `printed_object`
theorems for the actual renderer. Module builds, root, Lean tests and corpus
passed with the expected ISO inline rejection and no new axioms.
Next prove local effects of grouped branches, setcc and table offsets.
See `docs/progress/PostParity-printer.md`.

## 2026-12-14 — post-parity binary, direct calls

Built Site, Machine, Run, Call, Caller, Constant and root. An arbitrary
validated call now has file offsets, Rela and destination evidence and an
E8 execution theorem. A two-function family executes through both returns.
New PIE and non-PIE fixture passed in both the projected machine and the
native process. No outstanding build error. The complete execution proof
remains shape-restricted. Next, expose an opt-in command for real artifact
checks. [Details](docs/progress/PostParity-binary.md).

## 2026-12-14 — pipeline, ordered source requests and actual plan execution

The plan fold now has an exact theorem on the list of requested C units in
order. `runPlan_actions` recovers the action sequence and early interpreter
exits. `planned_compilation_correct` derives per-unit simulation and actual
read and emission calls from non-interpreter plan success. Modules, root,
executable and 21 receipts pass. `driver-cli.sh` initially could not find
`../compcert.ini` in the worktree. A temporary copy referencing the original
read-only configuration passed, as did allocation smoke. Next connect the
entrypoint and external command results. Details in
[PostParity-pipeline](docs/progress/PostParity-pipeline.md).

## 2026-12-14 — pipeline, executable main

`LCC.Pipeline.main_correct` now starts at `LCCMain.main` returning zero.
It separates self-test, help, version and interpreter exits, requires target
validation before a plan, and obtains the per-unit simulations through real
file IO. `LCC.Driver.EntryProof` is an explicit build target because a root
import would re-export `main`. Module, root and three new entry receipts pass.
Next characterize successful preprocessor, assembler and linker process
observations. See [PostParity-pipeline](docs/progress/PostParity-pipeline.md).

## 2026-12-14 • Post-parity preprocessing, completeness

`Translates.complete` and `translates_iff` prove completeness of the
restricted checked path with sufficient fuel. New proofs, regression tests
and root build pass. [Lane notes](docs/progress/PostParity-preprocess.md)
record coverage. Next extend the result to validation of candidates.

## 2026-12-14 • Post-parity preprocessing, exact validation

The restricted candidate checker and frontend adapters have proved
sufficient-budget completeness. GCC tests, proof audit and root build pass.
[Lane notes](docs/progress/PostParity-preprocess.md) describe scope. Next
expose a local command for checked source and candidate processing.

## 2026-12-14 • Post-parity preprocessing, local command

The standalone checked command and its direct, GCC and rejection fixtures
pass, as does the root build. [Lane notes](docs/progress/PostParity-preprocess.md)
document explicit input handling. Next exercise more real C examples.

## 2026-12-14 • Post-parity preprocessing, corpus check

The expanded defined-test and alias grammar validates 80 of 84 C corpus
GCC outputs with an explicit test header environment. Four expected
rejections, no mismatches. [Lane notes](docs/progress/PostParity-preprocess.md)
record command and limits. Next isolate non-ASCII comment content.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 4
- Enabled known, pure, register-argument builtins in the validator. Proved
  byte-swap and square-root emitter equations and local simulations.
  The 16-bit rotate requires a zero-extended argument for equivalence.
- All seven modules and root built, and the expanded regressions and 23
  axiom reports passed. See `docs/progress/PostParity-expand.md`.
- Open: external effects, runtime calls, arbitrary bodies and divergence.
  Next address memory operations and alignment.

## 2026-12-14 — post-parity transforms, split-argument correction

Replaced the 256-word StructPassing.loadWords cap by the actual number of
word slots. Lean proves per-index shape, size, byte coverage and agreement
with the classifier. A 1025-byte aggregate program now produces 257 prototype
parameters and 257 actual arguments. Explicit module builds, LCC and
TransformAggregates passed. Next prove evaluation of those word expressions.

## 2026-12-14 — post-parity transforms, split-load semantics

`StructPassing.loadWords_byte` proves every byte survives the generated split
word load and Memdata register encoding. It includes existence and uniqueness
in a bounded, aligned little-endian object model. Explicit StructLoadProof
and root builds (1898 jobs) and TransformAggregates passed. Next verify
Rename's allocation of fresh local names.

## 2026-12-14 • Elab lane • Structured switch preservation

Connected Cabs to the transforms lane's typed switch evaluator and proved
arm linearization, selection, fall-through and break preserve the observation.
Explicit modules and root built. ElabProof regressions and all 21
ElabSwitchProof checks passed. The five new axiom checks used the standard
three. Nested control or declarations in arms remain unsupported.
Next, extend nested block locals. [Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity targets · Memory values

LCC.Target.Memdata now implements byte serialization, opaque pointer fragments
and all eleven memory chunks on indexed values. Same-chunk round trips and
specialization to deployed encoding and decoding are proved. Root and
TargetMemdata checks pass. Next prove nonvacuous 32-bit split accesses.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Permission-checked memory and split accesses

Added LCC.Target.Split and LCC.Target.Memory. The real Mem operations now
support a typed interface with target-specific byte order, alignment,
pointer bounds and split accesses. Checked read-after-write, disjoint load
preservation, specialization and all four split theorems. Root and memory
regressions pass. Next connect target-dependent integer and pointer operators.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Cminor expressions

LCC.Target.Operators and LCC.Target.Cminor support target-width pointer
arithmetic, comparisons, all Cminor expression forms, all unary and binary
operations and memory reads. run_iff and stuck_iff characterize the built
specialization exactly against Cminor.EvalExpr. Root and TargetCminor
regressions passed. Next advance expression lists and Cminor transitions.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — post-parity/helpers, SysV va_list and argument fetch

`VarargLayout` relates backend locations to the expander's register and stack
counts, including the emitted AL fixup, frame alignment and directly
encodable va_start sequence. `Vararg.fetch_correct` proves memory-level
behavior of all four retrieval algorithms and preservation outside va_list.
Both modules and root built (1,894 jobs). Six theorem checks and mixed GP,
FP, overflow and pointer regressions passed. This checkpoint has an
explicit cursor and argument premise and does not assume a vararg builtin.
Next prove the cursor initialization and register-save paths. Details in
[the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity/helpers, va_start execution

`expanded_start_correct` proves that the real eight-instruction SysV
expansion, executed by `Asm.exec_instr`, initializes the writable cursor
at the fixed-argument boundary and preserves the surrounding memory.
`Vararg`, `VarargStart` and root built (1,895 jobs). RuntimeVararg tests and
seven axiom checks passed. Directly encodable stack displacements and
valid writable cursor storage remain explicit premises. Next model the
register-save writes. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity/helpers, register save area

`Vararg.save_correct` proves the six GP writes and conditional eight
SIMD writes, their scalar contents and framing of untouched bytes. Explicit
module and root builds (1,896 jobs), eight axiom checks and memory tests
passed. Upper lanes and narrow integer padding remain unspecified. Next
compose these writes with cursor initialization and retrieval in disjoint
storage. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity AArch64 operation generation

Added physical registers, instruction types, immediate recognition and
operator lowering. Proved both constant loaders against execution and the
operator evaluator with preservation of other machine registers and SP.
Explicit modules, root, both Lean tests and 7670 LLVM/Unicorn cases passed.
See [the AArch64 record](docs/progress/PostParity-aarch64.md). Next implement
Mach program translation and its recursion proof. The full simulation,
assembly printer and driver remain open.

## 2026-12-14 — post-parity AArch64 Mach program translation

Added target frame layout and separation, builtin dispatch, Mach semantics
and assembly generation through full programs. Proved the recursion and
successful function shape, including the code-size guard. Explicit module
builds, root and tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next implement the rest of assembly execution. Semantic preservation for
general Mach programs and driver support remain open.

## 2026-12-14 · ARM32 arithmetic execution

[PostParity-arm](docs/progress/PostParity-arm.md) records 32-bit scalar and
register execution, with proofs for all six immediate-generating functions.
Explicit builds, root and tests pass. These are straight-line execution
results. Next add concrete memory accesses and control flow.

## 2026-12-14 · ARM32 fetched execution and memory

[PostParity-arm](docs/progress/PostParity-arm.md) gives the concrete byte
memory, initial globals and PC fetch proofs and translated-program tests.
Builds and tests pass. Next prove whole-function execution and Mach simulation.

## 2026-12-14 — Typed integer C to PowerPC bytes

Guarded typed Csyntax compilation now reuses four verified frontend passes.
`PowerPC.Compiler.compile_safe` relates interpreted byte results to Csem for
safe source programs. Theorem boundaries and regression commands are in
[PowerPC](docs/progress/PostParity-powerpc.md). All explicit and root builds
passed. 672 Unicorn runs passed after a PPC64 self-OR fix. The production
driver still rejects PPC. Next extend the target-specific backend.

## 2026-12-14 — PowerPC long arithmetic

Added paired EABI long functions, instruction selection, bytes, decoder and
source result theorem. 126 vectors passed independent arithmetic and LLVM.
Unicorn passed 42 split long and 672 word cases. Native long emulation
remains blocked on its rldimi exception. Next implement EREF conditional
selection. [Evidence](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — PowerPC independent execution

The QEMU runner passed 42 long cases each on PPC32, 970 and e5500,
covering the 84 native cases that Unicorn cannot execute. The Ubuntu
package signature and checksums are recorded in the
[PowerPC note](docs/progress/PostParity-powerpc.md). Next test EREF.

## 2026-12-14 — e5500 EREF conditional selection

Verified a three-argument Cminor conditional-return shape through isel on
e5500 and mask selection on PPC32 and PPC64. Six additional cases matched
LLVM and ran under QEMU. Explicit and root builds and all PowerPC tests
pass. Next establish stronger ABI invariants. See [PowerPC](docs/progress/PostParity-powerpc.md).

## 2026-12-14 · Post-parity RISC-V · Assembly and execution

The experimental preprocessed integer C adapter now emits RV32 and RV64
assembly for single-return arithmetic functions. Clang and LLD assembled and
linked the outputs. Unicorn matched 8,160 calls against Clang and checked
preserved registers. The source adapter and printer remain unverified.
Next prove the link between accepted definitions and the Cminor result
theorem. See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Cminor calls and entry points

The value proof now takes Cminor.EvalFuncall directly. The new entry
compiler preserves every terminating Cminor big-step result for an accepted
leaf main, from arbitrary initial register states. This is a source-to-block
result, independent of assembly encoding. Next extend floating-point
coverage. See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Hard-float leaves

Merged Target.Float from b11a9e0. Added single and double arithmetic,
sqrt and fused operations for both widths, using target-specific
Flocq semantics. The source FP expression to scratch-register proof
and both C and non-C extension execution tests pass. The combined
differential suite covers 20,320 calls. Next tackle RV32 split-long
operations. See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Split 64-bit arithmetic

The RV32 adapter now handles homogeneous long long leaves using four
argument pairs and a0/a1 results. Carry, borrow, bit operations, nested
lowering and result-pair agreement are proved. Differential execution
passes 23,520 calls. Next extend split multiplication. See
[the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · RV32 product and Cminor selection

Added a proved two-word product using MULHU and cross products. The
split path now runs from Cminor.Expr and returns a proved pair value.
The root and 24,160 differential calls pass. Next extend split shift
coverage. See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

### 2026-12-14 — Post-parity x86, Cygwin scalar leaves

Added separate Win64 lowering and a Cminor semantic theorem starting after
register homing. Cygwin COFF cross-assembly and native Linux GCC `ms_abi`
differential passed for 5 functions × 4,096 input vectors. Explicit builds
and root passed (1,902 jobs). See [receipt](docs/progress/PostParity-x86.md)
for remaining proof boundaries. Next, expose the restricted leaf compiler
to parsed scalar C without importing LP64 layout assumptions into IA32.

### 2026-12-14 — Post-parity x86, scalar source adapter

`tools/X86Scalar.lean` now accepts preprocessed scalar C and all six x86
targets. The adapter uses Cabs to exclude layout-dependent source before
calling the shared frontend. Csyntax→Cminor forward simulation and recovery
of the real Cminor return steps are proved. Root build 1,904 jobs, six
assembly/object tests and three ABI comparisons against GCC passed. See
[receipt](docs/progress/PostParity-x86.md). Next, a closed main result
theorem relating execution of the scalar IA32 body to Csem behavior.

### 2026-12-14 — Post-parity x86, closed main behavior

`ScalarSource.checkedMain` validates an internal main, memory initialization,
signature and emission. On safe shared Csyntax, the IA32 and Win64 results
are terminating Csem behaviors. Proof endpoints are executable word-stack
models and a text decomposition. Root built (1,905 jobs), eight compile
checks and seven axiom checks passed. The production x86-64 Linux driver
still matched CompCert byte-for-byte and at runtime on six cases. See
[receipt](docs/progress/PostParity-x86.md). Next, unary and conversion support.

## 2026-12-14 — post-parity AArch64 assembly semantics

Implemented upstream instruction and program semantics including the
ABI-specific external-call rules and target NaN policy. Proved determinacy and
a constructive symbolic-address split. Explicit module builds, root and
translated execution tests passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next lift straight-line execution proofs to the assembly step relation.
Mach simulation, expansion and driver support remain open.

## 2026-12-14 — Post-parity C2C, direct statement and function proof

Proved real convertStmt and convertFundef for closed main bodies. Proved
Csem behavior when the result is the last definition installed as main
after functions only. Direct tests and root builds passed. Next cover the
global conversion wrapper. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — pipeline, external process observations

`ToolProof` supplies ordered per-action receipts from `main_correct`,
including actual child spawn and zero exit for the preprocessor, assembler
and linker. Piped output and response files have explicit write witnesses.
Exposed four existing Driveraux helpers for the proofs. Root, executable,
modules, 29 driver and five core receipts pass. No host semantics implied.
Next check mixed modes and failed host tools in a focused regression.
[PostParity-pipeline](docs/progress/PostParity-pipeline.md) records exact scope.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 5
- Added checked source memory builtins, target string moves and low-part
  loads. Proved general forward iteration implements bulk copying, and
  proved a two-instruction simulation for aligned-size large memcpy
  with RSI/RDI inputs. See `docs/progress/PostParity-expand.md`.
- Ten explicit module builds, root, regressions and 29 axiom reports passed.
- Still open: general inline memory proofs, genuine volatile events, runtime
  calls, arbitrary bodies and divergence. Next run real source corpus checks.

## 2026-12-14 — post-parity/helpers, composed variadic argument proof

`Vararg.first_fetch` now proves the local sequence from backend-assigned
incoming argument through saveRegs, emitted va_start and the first va_arg.
Its premises include writable disjoint storage and the values of the
relevant registers at both entry points. It derives both saved contents
and initialized cursor. Explicit module and root builds passed (1,897
jobs), as did ten axiom checks. Next link the vararg algorithms to actual
ELF helper bytes. Details in [the helpers log](docs/progress/PostParity-helpers.md).

* Added token-occurrence extraction with suffix derivations. Identifiers
  and integers have direct spelling and classification corollaries. Words,
  Scan, Extract, LexerProof, LCC (1,903 jobs) and axiom/regression tests pass.
  Next prove the converse of the string-merge specification.
* Proved exact success and idempotence for adjacent literal concatenation.
  MergeComplete, LexerProof, root LCC (1,904 jobs), axiom checks and
  regression tests pass. Next verify character payload encoding against the
  canonical Lean encoder.

## 2026-12-14 — Post-parity parser, malformed words

Kernel-checked a no-timeout theorem for the real LR machine on all token
lists under automatic fuel. The wrapper exposes a genuine LR failure
when the token stage succeeds but parsing fails. Explicit modules, root
(1,898 jobs), regression tests and axiom checks passed. Next, verify the
diagnostic replay index. See [the parser record](docs/progress/PostParity-parser.md).

## 2026-12-14 • Post-parity preprocessing, comment characters

`Translates.ascii_output` holds with expanded comment input. All checks pass
and 81/84 GCC outputs now validate using test fixtures. See
[lane notes](docs/progress/PostParity-preprocess.md). Next review remaining
function macro restrictions.

## 2026-12-14 • Post-parity preprocessing, variadic arguments

Ordinary variadic substitution and bare function macro forwarding now pass
proofs, tests and root build. [Lane notes](docs/progress/PostParity-preprocess.md)
record limits. Next add restricted hash-operator forms.

## 2026-12-14 • Post-parity preprocessing, restricted hash operators

Single-atom stringization and identifier pasting now pass proof and test
checks. 82/84 GCC candidates validate under the explicit
[fixture conditions](docs/progress/PostParity-preprocess.md). Next address
bounded nonnegative arithmetic in conditionals.

## 2026-12-14 · Post-parity printer · Local effects and checkpoint

Added `LCC.X86.PrinterEffects` for immediate-move selection, grouped branch
and setcc effects, comparison flags and representable relative table slots.
Explicit builds of all changed modules and root passed. All 42 axioms
receipts are subsets of the standard three. The checked-printer corpus
reproduces 66/84 strict and 83/84 with low-word layout. Remaining ISO inline,
DWARF and assembler/byte semantics obligations and the exact next step are
recorded in `docs/progress/PostParity-printer.md`. The normal compiler path
is unchanged.

## 2026-12-14 — post-parity transforms, local alpha-renaming proof

`RenameProof` proves decimal suffix freshness, stable prior lookups,
collision-free renamed locals, and preservation of typed integer-expression
evaluation in every store under a stamp-preserving initial environment.
Explicit builds, root build (1899 jobs), TransformRename and axiom checks
passed. Next prove scalar declaration hoisting at processDecl.

## 2026-12-14 — post-parity binary, artifact checker

Added the read-only `tools/CheckBinary.lean` command. `Binary.checkSource_sound`
proves the frontend/compilation path and file-check scope evidence. Strict
mode rejects programs without an execution theorem. Explicit module and
root builds and all binary checks passed. IO and C text semantics stay
outside this result. Next, prove local branch evidence against Asm labels.
[Usage and details](docs/progress/PostParity-binary.md).

## 2026-12-14 • Elab lane • Nested declarations and shadowing

Proved name-stack and stamped-store agreement through nested local declarations,
including shadowing and grouped initializers. Explicit builds and root passed,
as did ElabProof (34 successes, 19 rejections, 7 corruptions) and 21 switch
checks. Theorems use only standard axioms. Next, prove completeness for the
declarative validator fragment. [Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — pipeline, native mode matrix and failed actions

`python3 tests/pipeline-modes.py` passed on the rebuilt executable for 16
instrumentation combinations across two optimization/debug configurations,
three injected tool failures and a long GNU response-file compile/link/run.
See [PostParity-pipeline](docs/progress/PostParity-pipeline.md). Next establish
the GNU response-file round trip and document the upstream boundary for
empty arguments and form feed.

## 2026-12-14 · Integration · Source grammar and executable commands

`compile_returns` and `checkLeaf_returns` identify the unique grammar
result in the expanded machine and the supported linked AMD64 main.
`main_checked` connects per-unit checks to actual successful compiler IO
when its input text agrees with checked preprocessing. The exporter
also has a target-admission proof. Added an opt-in checked source command
and fixed Lake's missing dependency on the executable roots. Explicit
library, entry and executable builds, all 61 Lean test and tool files,
the axiom audits, 84 assembly comparisons, 84 runtime comparisons and
the negative corpus passed. Extended ELF and cross-target checks continue.
General source and binary correctness remain open. Next complete those
checks and merge the next lane checkpoints. See
[the integration notes](docs/progress/PostParity-integration.md).

## 2026-12-14 · Post-parity targets · Cminor transitions

Target.Cminor.prepare executes the silent Cminor rules and exposes pending
external actions. prepare_iff proves equivalence with all 23 deployed Step
rules, with the same trace and successor. runSilent_sound proves a
successful fuel-bounded run reaches the recorded return value and memory.
Root and TargetCminorStep regressions passed. Next connect target-aware
global initialization. See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Cminor programs

Target.Globalenvs initializes all AST programs with target pointer sizes,
byte order and alignment. Target.CminorProgram adds checked program entry,
whole-program semantics and a fuel-bounded interpreter. semantics_built
proves equality with LCC.Cminor.semantics and execute_sound gives a
termination witness across targets. Root and TargetCminorProgram regressions
passed. Next provide checked external memory operations.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · External memory operations

Target.ExternalMemory implements malloc, free and memcpy with target-width
headers and arguments. Proofs cover successful allocation, immediate
deallocation, permission loss and byte-copy agreement across targets, plus
the deployed external-call rules. Root and TargetExternalMemory passed.
Next connect a checked external-call dispatcher to program execution.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — PowerPC argument and machine agreement

Proved disjointness and typing of EABI argument locations for arbitrary
signatures. Checked all nine configurations against the shared C machine
and floating-point policies. The explicit, root and PowerPC test builds
passed. Next connect the integer compiler to target-indexed Cminor.
[Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — PowerPC target-indexed Cminor execution

Proved the word, long and conditional-return leaves against target Cminor
steps. Accepted mains have a successful run of the executable target
interpreter with the same return value as the emitted instructions. Root and explicit builds, C fixtures
and emulation pass. Next implement floating-point leaves.
[Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — post-parity AArch64 execution proofs

Lifted constant materialization to instruction fetch and positive assembly
steps. Added program correspondence, frame execution and proofs for
straight-line Mach code with 26 binary integer operations and 32/64-bit
constants. Explicit modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next compose
whole-program behavior for this fragment. General simulation is still open.

## 2026-12-14 — post-parity AArch64 integer main behavior

The int_main_correct theorem composes actual source and target program
executions through memory initialization, entry, straight-line evaluation,
return and final states. Explicit module, root and tests/AArch64.lean passed.
See [the AArch64 record](docs/progress/PostParity-aarch64.md) for the
assumptions and fragment. Next prove a forward simulation for a syntactic
fragment. General simulation and driver integration remain open.

## 2026-12-14 — post-parity AArch64 first simulation

Proved general Mach receptiveness and forward and backward simulation
for syntactically straight-line integer entry functions, including epilogues
with large offsets. Explicit modules, root and tests/AArch64.lean passed.
See [the AArch64 record](docs/progress/PostParity-aarch64.md). Next
support label-based control flow. The driver remains closed.

## 2026-12-14 · ARM32 call protocol

[PostParity-arm](docs/progress/PostParity-arm.md) records Mach semantics,
initial and final state correspondence and proofs of entry, call, tail call,
return and caller resumption. All builds and tests passed. Next integrate
arithmetic into the step simulation and compose the cases.

## 2026-12-14 · ARM32 finite execution preservation

[PostParity-arm](docs/progress/PostParity-arm.md) records the 48-operation
internal subset theorem and a family of closed compiler and termination
proofs for arbitrary input words. The three new modules, ARM tests and
root build passed. Next extend simulation to explicit memory instructions.

## 2026-12-14 · Post-parity RISC-V · RV32 immediate shifts

The split path proves left, arithmetic-right and logical-right shifts
for counts 0–63. Builds, Lean regressions and 28,000 differential calls
passed across RV32IMAFD, RV32IMAFDC, RV64IMAFD and RV64IMAFDC. The
production driver is unchanged by this lane. Next close the connection
between the RV32 paired expression compiler and whole function calls.
See [the RISC-V receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · RV32 paired calls

The RV32 long long C adapter now goes through Cminor function compilation.
A terminating call with matching input pairs gives E0 and the result in
a0/a1 in the pre-expansion model. Explicit builds and Lean tests passed,
as did 28,000 differential calls. Next connect floating-point arithmetic
to Cminor evaluation. See [the scope and premises](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Hard-float calls

The experimental C path uses Cminor functions for homogeneous FP
arithmetic. The return-value proof allows different NaN payloads and
signs. Sqrt and fused builtins retain their separate expression proof.
Builds, Lean tests and 28,960 emulated calls passed. Next examine
integer comparison expansion. [Details](docs/progress/PostParity-riscv.md).

### 2026-12-14 — Post-parity x86, unary operations and conversions

The model and lowering support 14 unary Cminor operations. The arbitrary
expression theorem and both closed main proofs cover the new cases.
Explicit builds and root passed (1,905 jobs). The shared source test
compares twelve functions × 2,048 vectors per ABI, including signed
and unsigned casts and SSE2 changes of precision. See the
[receipt](docs/progress/PostParity-x86.md). Next, split long arithmetic.

### 2026-12-14 — Post-parity x86, split long arithmetic

Added executable carry and borrow handling and proved 64-bit addition,
subtraction and bitwise operations for the shared IA32/Win64 scalar
backend. The six configurations assembled. Fifteen C functions × 2,048
vectors matched GCC per ABI. Root 1,905 jobs. See the
[receipt](docs/progress/PostParity-x86.md). Next, close the Win64
register-homing proof gap.

### 2026-12-14 — Post-parity x86, Win64 entry to return

`Win64.run_correct` now starts with incoming ABI registers, 32 bytes of
arbitrary shadow space and any extra stack arguments. It proves the
generated MOVQ/MOVSD stores establish the verified body layout and the
return gives the original PC and Cminor value. Root 1,906 jobs, native
comparison, COFF assembly and axiom checks passed. See the
[receipt](docs/progress/PostParity-x86.md). Next, split multiplication.

## 2026-12-14 — post-parity/helpers, variadic byte validation

`Vararg.checked_first_fetch` runs decoded save and retrieval helpers around
the real va_start fragment. The validator checks effective addresses,
transfer widths, both branches, MOVAPS registers and the backward
composite jump. Linked test accepted 16 slices and rejected 20 damaged
ones. Explicit module and root builds (1,898 jobs) and twelve axiom checks
passed. Next connect C2C declarations and expose the precise external
semantics boundary. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity/helpers, declarations and variadic return

`X86.add_helpers` proves C2C emits all seven runtime declarations.
`Vararg.call_correct` proves return and register refinement, and
`Vararg.step_iff` isolates precisely what the supplied external semantics
must establish. Explicit module and root builds (1,900 jobs), both Lean
regressions with 21 axiom checks, and the linked regression passed. Next
check the prologue call to saveregs. See
[the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity binary, local branch semantics

Built Label, Jump and root with the actual `Asm.label_pos` lookup and
`Asm.eval_testcond` correspondence. The projected branch decoder passes
short, backward and near jumps across all 32 flag combinations. Eight
fixtures passed in each link mode plus malformed and unsupported checks.
No build failure. Next, support section-local resolved tail jumps.
[Details](docs/progress/PostParity-binary.md).

## 2026-12-14 — post-parity binary, section-local JMP and memory

Built Code, Label, Tail, PairImage, Check and root. Proved both short and
near section-local tail transfers and constructed the execution memory for
the two-function result. All nine positive fixture pairs passed. Audit of
74 default-options corpus inputs gave 15 accepted and 59 rejected. No
current build failure. Next, extend the integer conversion and byte
instruction grammar. [Details](docs/progress/PostParity-binary.md).

## 2026-12-14 — post-parity binary, integer forms and coverage

Built Encoding and root. Added byte and word operations, register
conversion, SETcc, TEST and CL shifts. Twelve positive PIE/non-PIE
regressions passed. Added a reproducible corpus report with 18 default-
flag successes, including five projected executions. Global data remains
unsupported. Next, RIP-relative loads and PC32 validation.
[Details](docs/progress/PostParity-binary.md).

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 6
- `tests/AsmexpandPrograms.lean --recursion` passed with 20 real C programs
  accepted, and expected rejections for external I/O and an undefined Asm
  result from 19_bitfields.c. All were compiled through the driver frontend
  and real expander. The root build passed. Scope and commands in
  `docs/progress/PostParity-expand.md`. Next cover silent cycles.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 7
- `Cycle.lean` proves backward simulation for silent divergence when each
  execution passes the new positive-period checker. Terminating execution
  now requires RSP at the top of the original stack block.
- All eleven modules and root built, and regression tests and 32 axiom
  checks passed. See `docs/progress/PostParity-expand.md`.
- Open cases include memory-writing loops, arbitrary bodies, external
  calls and observable events. Next establish the stack block invariant.

## 2026-12-14 — Post-parity parser, diagnostic indices

Verified that the diagnostic replay finds the LR failure's actual token
on terminated streams. Explicit builds and `LCC lcc` (2,232 jobs) passed,
alongside 33 guards, 40 axiom checks, both smoke suites, 84/84 native
comparisons and 8/8 rejection checks. Next, connect the result to span
reattachment. See [the parser record](docs/progress/PostParity-parser.md).

* Connected literal scalar payloads to Lean's UTF-8 encoder and the
  arithmetic UTF-16 surrogate formula. Proved all accepted character and
  string codes fit unsigned 64 bits and character literals never use u8.
  Encoding, LexerProof, LCC (1,905 jobs), 51 axiom checks and regression
  tests pass. See docs/progress/PostParity-lexer.md for remaining limits.

## 2026-12-14 • Post-parity preprocessing, conditional expressions

Bounded nonnegative conditional arithmetic now passes soundness, uniqueness
and completeness checks. 83/84 GCC outputs validate with the
[documented fixtures](docs/progress/PostParity-preprocess.md). Root and
regressions pass. Next preserve whitespace for multi-token stringization.

## 2026-12-14 • Post-parity preprocessing, 84 fixture candidates

Whitespace-preserving stringization is proved. All 84 GCC preprocessing
candidates pass with the [explicit test headers](docs/progress/PostParity-preprocess.md).
Root, CLI, GCC mutation tests and proof audit pass. Next run the corresponding
canonical texts through FrontendHook.

## 2026-12-14 • Post-parity preprocessing, fixture frontend

All 84 checked corpus results reach FrontendHook and C2C with no frontend
errors under the [fixture conditions](docs/progress/PostParity-preprocess.md).
Root build passes. Next derive canonical text properties at the lexer boundary.

## 2026-12-14 • Post-parity preprocessing, parser boundary

`Translates.no_splices` rules out both forbidden parser input patterns.
Single-line and ordinary-output results and the root build pass. See
[lane notes](docs/progress/PostParity-preprocess.md) for the cross-branch
composition. Next verify the conditional evaluator's numeric range.

## 2026-12-14 — post-parity transforms, scalar declaration hoisting

`Unblock.processDecl_preserves` proves initialized scalar hoisting preserves
the result for every store and continuation, modulo lookup equality for
normal stores. The direct pass proof also specifies the debug event.
Unblock, UnblockProof and LCC built (1900 jobs). TransformUnblock passed
including axiom checks. Next confirm all regressions against final modules.

## 2026-12-14 — post-parity transforms, raw elaboration buffer

`Cleanup.elab_file_buffer` recovers the exact declaration buffer before
Cleanup, including implicit static `__func__` arrays. If Cleanup's references
omit these arrays, every defined observation of its signed-integer projection
survives the real elaboration action. Every changed module and LCC built
(1901 jobs). All five transformation test files passed, with 35 axiom
checks. The rebuilt x86-64 compiler matched CompCert on assembly and runtime
results across all 84 tests. Next address the coverage of Cleanup references.
See `docs/progress/PostParity-transforms.md`.

## 2026-12-14 • Elab lane • Validator completeness

Built ElabComplete and root. `validate_iff` and `checkedElab_iff` prove
completeness for the specified fragment. `tests/ElabComplete.lean` passed
including all seven standard axiom checks. Next, prove a direct link to
Elab's environment. [Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Direct local introduction proof

Built ElabEnvProof and root. Proved the actual Env lookup and Elab automatic
local introduction equations and fresh-scope preservation under stated
stamp and binding hypotheses. Three executable tests and seven standard
axiom checks passed. Next, strengthen the scanner theorem.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Exact scanner boundary

Built ElabIntProof and root. Proved the real scanner's overflow boundary,
successful-result inversion and a two-way characterization on normalized
input. `tests/ElabIntProof.lean` passed including six standard axiom checks.
Next, direct primary-expression proofs.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — Post-parity C2C, direct singleton program theorem

Proved source return implies actual successful conversion, exact Csem
behavior and validator acceptance for a singleton closed main with an empty
preloaded environment. The general driver remains conditional. Explicit
and root builds passed. Next validate compound local updates. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, compound updates

Validated isolated compound assignments and prefix increments/decrements.
Explicit modules and LCC built, 29 frontend guards and 24 axiom probes
passed. Next cover postfix residuals. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, discarded postfix updates

Validated postfix updates by proving their residual write and comma
reductions. Explicit modules and LCC built, 32 frontend guards and 26
axiom probes passed. Next address preloaded declarations in the direct
theorem. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — pipeline, GNU response-file codec and handoff

`Responsefile.parseGNU_quoted` and `Driveraux.responseFileContents_gnu`
prove the actual GNU writer/reader round trip for nonempty arguments
without form feed. Two regressions document why those exclusions are
necessary. All 31 new driver and five core receipts use standard axioms
only. Explicit module, root and executable builds, the mode matrix and
both smoke suites pass. See
[PostParity-pipeline](docs/progress/PostParity-pipeline.md) for the open
external boundaries and the separate target CLI integration step.

## 2026-12-14 • Post-parity preprocessing, numerical range

Checked conditional range and an independent defined-lookup grammar now
compose into the source proof. Root and targeted checks pass. See the
[consolidated notes](docs/progress/PostParity-preprocess.md). Next run the
combined receipt and hand off the parser bridge.

## 2026-12-14 • Post-parity preprocessing, recovery checkpoint

At 501d253 all 25 preprocessing modules and root passed (1914 jobs), as
did 30 distinct axiom audits, CLI and mutation tests, 84 fixture GCC
checks and 84 frontend translations. No open failures. Next compose
`Translates.no_splices` with the parser lemma after branch integration.
See [the lane handoff](docs/progress/PostParity-preprocess.md) for scope.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 8
- `Stack.lean` proves that every expanded instruction preserves allocation
  and permissions. The original stack block retains exactly its initial
  range of access, and every final RSP points just past that same block.
- Explicit module builds, root, regression tests, 36 axiom reports and the
  strengthened 20-program check passed. See
  `docs/progress/PostParity-expand.md`. Next derive explicit whole-program
  behavior theorems for the two checkers.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 9
- `Behavior.lean` proves exact equality of all `ProgramBehaves` outcomes
  for both checkers, including uniqueness on the full source Asm semantics.
  Proved expanded determinacy, fuel monotonicity and target-run completeness.
- Module and root built. Regressions passed with 45 axiom reports within
  the standard three. See `docs/progress/PostParity-expand.md`.
- Remaining work includes unsupported or observable operations, arbitrary
  divergence and full stack correspondence. A next step would be proving
  frame preservation through memory-writing bodies.

## 2026-12-14 — Post-parity parser, located LR reports

Under explicit lexer contracts, the LR failure report uses the failing
token's byte range and the correct preceding range. Verified alignment
through name classification and string merging. Explicit builds,
`LCC lcc` (2,233 jobs), 40 guards, 49 axiom checks, both smoke tests,
8/8 negative checks and all 84 assembly and run comparisons passed.
Next, verify pre-parser failure cursors. See
[the parser record](docs/progress/PostParity-parser.md).

## 2026-12-14 · Integration · Marker-bearing input through linked main

`checkCandidate_sound` ties a real preprocessor transcript, including line
markers, to the grammar result and checked AMD64 bytes. `main_checked`
recovers the certified emission when the read transcript passes the checks.
The explicit modules, root and binaries built. The transcript test rejected
a changed spelling with an equal value. Separate regressions validated 84
frontend translations and accepted 19 expansion runs with two expected
rejections. General C and executable semantics remain open. Next merge
the remaining branch updates and rerun the full gate. Details in
[the integration notes](docs/progress/PostParity-integration.md).

## 2026-12-14 · Post-parity targets · Cminor effect handling

Target.CminorEffects connects checked memory actions to full program runs.
executeWith_sound proves trace and result agreement for a supplied callback
that handles only valid actions. executeMemory_built needs no extra callback
hypothesis. Root and TargetCminorEffects regressions passed. Next implement
event conversion, annotation and volatile-access handlers.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Cminor events

Target.EventValues checks public symbols, pointer widths and event types.
Target.Volatile and Target.CminorEvents execute annotations and volatile
accesses. eventEffects_built proves the resulting external relation agrees
with LCC, and executeEvents_built yields a ProgramBehaves witness. Root and
TargetCminorEvents passed. Next check known builtin and runtime dispatch.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity RISC-V · Comparisons

Integer comparison expansion now has XLEN-bit semantics and a proof
relative to logical registers. Builds, Lean checks and all 28,960
differential calls passed. Next extend this to complete integer blocks.
[Scope and tests](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Machine registers

The integer path now proves terminating Cminor call and main results
over XLEN-bit registers. Builds, Lean checks and 28,960 differential calls
passed. Text and object interpretation remain open. Next check the
target-indexed Cminor evaluator. [Details](docs/progress/PostParity-riscv.md).

## 2026-12-14 · Post-parity RISC-V · Target Cminor

FP.compileFunction_target constructs silent calls in the selected
RISC-V Cminor semantics and proves exact results, including NaN payloads.
All builds and Lean checks passed. Next connect the integer fragment to
the same semantics. [Details](docs/progress/PostParity-riscv.md).

## 2026-12-14 — post-parity AArch64 loops and jump tables

Extended both simulations to labels, unconditional jumps, eight zero
tests and jump tables, with first-label lookup and PC block preservation.
Explicit modules, root and tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next support stack reads and writes. General simulation remains open.

## 2026-12-14 — post-parity AArch64 stack memory simulation

Extended the forward and backward simulations to stack loads and stores,
including materialized offsets and more-defined target memory. Explicit
modules, root and tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next target general indexed memory instructions. Full simulation remains open.

## 2026-12-14 · ARM32 memory simulation

[PostParity-arm](docs/progress/PostParity-arm.md) records effective address
and fetched execution proofs for all load and store forms, with explicit
stores conditional on a defined source value. Builds and tests passed.
Next connect label lookup and branches.

## 2026-12-14 · ARM32 label lookup and jumps

[PostParity-arm](docs/progress/PostParity-arm.md) records label preservation
for all instructions, existence of call return offsets and simulation of
jumps and jump tables. Explicit builds, root and tests passed. Next prove
condition-code generation and conditional branches.

## 2026-12-14 — PowerPC binary floating operations

Added single and double add, subtract, multiply and divide with a checked
A-form decoder, target Cminor result and FPR preservation. LLVM and QEMU
matched all 360 cases. Explicit, root and integer regressions pass.
Next connect target memory. [Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — PowerPC memory loads

Proved EABI pointer loads with checked signed displacements and agreement
on failed target memory reads. New tests pass for 120 LLVM/QEMU vectors,
including signed-byte lowering. Explicit and root builds pass.
Next implement stores. [Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 — PowerPC stores and caller memory

Verified signed-displacement stores and equality of post-call contents
and access rights on every caller-visible block. LLVM and QEMU now pass
240 load/store tests. Root and explicit builds pass. Next integrate the
leaf shapes. [Details](docs/progress/PostParity-powerpc.md).

### 2026-12-14 — Post-parity x86, split long product and negation

`X86_32.decompose_product` proves the register-order decomposition into
two low IMULs and one unsigned MUL. Split negation uses NEG, ADC and NEG.
Explicit builds through LCC passed (1,907 jobs). Eighteen parsed C functions
× 2,048 vectors matched GCC per ABI. See the
[receipt](docs/progress/PostParity-x86.md). Next, integer comparisons.

### 2026-12-14 — Post-parity x86, comparison flags

Implemented all six signed and unsigned integer comparisons using x86
CMPL/SETcc. Proved the tests against the actual `Asm.compare_ints` flags.
Root 1,908 jobs. Twenty parsed functions × 2,048 vectors agree with GCC
on each ABI. See the [receipt](docs/progress/PostParity-x86.md). Next,
connect the modeled IA32 execution to the emitted Asm instruction list.

### 2026-12-14 — Post-parity x86, IA32 instruction decoder

`compileAsm_correct` and `checked_ia32_refinement` now execute the generated
Asm instruction lists using the IA32 decoder. Explicit and root builds
passed (1,909 jobs), with 40 guards and 14 standard axiom reports across
the code and closed main tests. See the
[receipt](docs/progress/PostParity-x86.md). Next, decode Win64 Asm lists.

### 2026-12-14 — Post-parity x86-64 expansion, checkpoint 10
- `Spill.lean` proves preservation of the frame relation by paired local
  stores for all memory chunks. Six integer, floating-point and register
  save forms now have local spill/reload simulations.
- Explicit builds for all fourteen modules, root, regression tests and
  48 axiom checks passed. Details in `docs/progress/PostParity-expand.md`.
- The results cover aligned slots avoiding the link and return address.
  General bodies and cross-frame pointer translation are still open.

## 2026-12-14 — post-parity/helpers, saveregs prologue and CALL

`Vararg.allocframe` checks the actual eighth helper call emitted by
Asmexpand. The prefix proof derives R10 and preserves the arguments.
`callSave_correct` proves the nested stack push, decoded saves and RET on a
single stack. Explicit module and root builds (1,902 jobs), 25 axiom checks
and linked regressions including stack errors passed. Next execute the
stack-chain suffix. See [the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity/helpers, complete variadic prologue

`Vararg.prologue_correct` now executes the emitted frame list, checked
runtime body and stack-chain store, proving the caller's argument values
are still present. Explicit module and root builds passed (1,903 jobs),
as did 26 axiom checks and linked tests including six complete prologue
runs. Next connect this frame with the first va_arg. Details in
[the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity binary, initialized globals

All binary modules and root built. Validated initialized public integer
objects in writable PT_LOAD ranges, symbol extents and PC32 references
through their effective addresses. Fourteen positive PIE/non-PIE cases
passed, including bubble sort and two writable globals. The updated audit
gave 19/74 default-option PIE cases accepted, five projected. Uninitialized
storage and section symbols remain next. No current build failure.
[Details](docs/progress/PostParity-binary.md).

## 2026-12-14 — Post-parity C2C, builtin prototypes

Proved state and diagnostic behavior of conversion on external prototypes
and checked the actual driver's preload meets the syntax restriction in
the kernel. Explicit and root builds and six tests passed. Next prove
cleanup preserves the supported shape. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, direct production converter

Proved actual builtin preload, cleanup, debug replay, and successful
singleton closed main conversion under arbitrary initial state with entry
name main. Builds and seven tests passed, including 39 axiom probes.
Next extend to the extra external prototype from Unblock. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, closed transformed units

Proved direct conversion after prototype prefixes including the real
Unblock debug declaration, with a source-only syntax predicate. 16
modules, LCC and eight test files passed. Next work on direct local
reads. See docs/progress/PostParity-c2c.md.

## 2026-12-14 • Elab lane • Primary-expression elaboration

Added proof-only primary equations in Elab and directly proved actual
`elab_expr` execution for supported literals and automatic locals under
the environment relation. Built Elab, ElabPrimaryProof, ElabComplete and
root. Two example derivations and four axiom checks passed.
Next, direct recursive arithmetic proofs.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — post-parity transforms, Cleanup direct dependencies

`Cleanup.collectGlob_spec` proves that each global's collector extends the
accumulator by a fixed set of direct dependencies, for real production
budgets and all syntax constructors. `mentioned_iff` connects activation to
all supplied identifiers. Explicit Cleanup and CleanupTraversal builds, LCC
(1902 jobs), TransformCleanup and axiom checks passed. Next use the result
to prove the saturation budget always suffices.

## 2026-12-14 — post-parity transforms, exact Cleanup reachability

`Cleanup.references_iff` and `program_iff_needed` characterize the result by
inductive graph reachability. The production scan bound always suffices.
`dependency_resolution` and `program_idempotent` follow. CleanupReachability,
LCC (1903 jobs), TransformCleanup and the five axiom checks passed. A separate
syntax cutoff can still drop references. A callback pointer declaration with
1,032 int parameters followed by a typedef loses that typedef, while the same
test with 1,000 preceding parameters retains it. Next remove the syntax cutoff.

## 2026-12-14 — post-parity transforms, complete Cleanup type traversal

Removed the syntax fuel cutoffs from Cleanup and used structural recursion.
`Cleanup.addTyp_mem` and `addVars_mem` prove exact type reference collection.
`callback_resolution` preserves every provider of every parameter type name
at arbitrary positions. The 1,032-prefix callback from actual C previously
lost typedef T. It now retains T, produces byte-identical assembly to CompCert
and exits 42. All 21 Cparser modules, LCC and lcc built together (2237 jobs).
Five Lean tests and 47 axiom checks passed. The full suite again matched on
all 84 assembly files and runtime outputs. Remaining general source semantics
and the next proof work are in `docs/progress/PostParity-transforms.md`.

## 2026-12-14 — Post-parity parser, rejection and recovery checkpoint

Every pre-parser failure cursor identifies the original current and
preceding tokens up to name classification. Exhaustive error theorems
cover both text wrappers. All 14 changed parser modules and `LCC lcc`
(2,234 jobs) passed, as did 47 guards, 62 standard-axiom checks, parser
and lexer smoke, 8/8 negative cases and 84/84 assembly and run comparisons.
No outstanding build or test failures. Next, represent C block and
parameter scope frames in the resolution relation. See
[the parser record](docs/progress/PostParity-parser.md).

## 2026-12-14 · Post-parity targets · Known builtins

Target.Builtins indexes platform builtins by target. It adds all nine
PowerPC signatures and semantics and checks target-dependent standard
operations. lookup_built and eval_built relate the deployed target to LCC.
Root and TargetBuiltins passed. Next connect this table to Cminor external
dispatch. See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Standard Cminor calls

Target.CminorBuiltins connects EF_builtin and EF_runtime to the selected
target's tables. standardSemantics_built proves exact agreement with
LCC.Cminor.semantics and executeStandard_built yields the observable trace
and termination behavior. Root and TargetCminorBuiltins passed. Next relate
this execution to the deployed compiler's pre-expansion Asm.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — post-parity AArch64 general memory simulation

Proved both simulations for Mload/Mstore across all accepted chunks and
all six addressing modes, including symbols, extension and fallback sequences.
Explicit modules, root and tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next extend support for immediate arithmetic and pointer-producing operations.

## 2026-12-14 · ARM32 conditional branches

[PostParity-arm](docs/progress/PostParity-arm.md) records the full set of
condition proofs and the taken and untaken conditional branch cases. Tests
and builds passed. Next close the remaining operation cases.

## 2026-12-14 — post-parity/helpers, stack through first va_arg

`Vararg.frame_first_fetch` composes the full expanded prologue and
va_start with checked save and retrieval images on a single stack.
Explicit builds of all 15 modules and root (1,904 jobs), 30 axiom checks
and linked tests (16 accepted, 20 rejected, 28 execution checks) passed.
AL, initial argument placement and the assignment of the cursor pointer
remain explicit. Next extend retrieval to mixed sequences. See
[the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — post-parity/helpers, mixed va_arg sequences

`Vararg.frame_fetches` proves an arbitrary list of checked retrievals on
one evolving cursor after actual frame and va_start expansion. All 16
modules and root built (1,905 jobs). All 32 axiom checks and all 32 linked
execution tests passed, including the truncated overflow slot. Next link
the AL input to the emitted caller fixup. Details in
[the helpers log](docs/progress/PostParity-helpers.md).

## 2026-12-14 — Unified PowerPC leaf backend

`Backend.compile_correct` covers all six supported Cminor leaf families,
return values, visible memory and permissions. Tested all nine target
configurations, 732 QEMU runs, 714 Unicorn runs and 272 independently
assembled bytes. All explicit and root builds passed. Next add guarded
program-level dispatch. [Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 · Post-parity RISC-V · Target integer execution

TargetCall.execute_entry now proves the selected target Cminor result in
XLEN-bit a0. Paired calls construct exact RV32 target executions. Builds
and tests including stuck source programs passed. Next connect these
results to a standalone main through the adapter. [Scope](docs/progress/PostParity-riscv.md).

### 2026-12-14 — Post-parity x86, Win64 instruction decoder

Verified the emitted Win64 Asm sequence, including prologue, stack
pointer width and result epilogue, against the scalar machine. Explicit
and root builds passed (1,910 jobs). All 84 production x86-64 Linux tests
matched CompCert assembly, exit status and stdout. See the
[receipt](docs/progress/PostParity-x86.md). Next, expose checked main in
the scalar source tool.

### 2026-12-14 — Post-parity x86, checked source invocation

Added `tools/X86Scalar.lean --checked-main` for IA32 Linux/BSD and Cygwin.
Successful checked source compilation yields ordinary output and an
identified frontend result whose safe Csyntax admits the modeled return.
Root 1,911 jobs. GCC and both Linux ABI harnesses returned 42. The full
six-configuration scalar regression passed. See the
[receipt](docs/progress/PostParity-x86.md). Next, establish explicit
stack depth bounds for emitted scalar instructions.

## 2026-12-14 — Post-parity C2C, local read relation

Proved direct open-expression conversion and Csem termination under a
source stamp, atom table and memory correspondence. 17 modules, LCC
and nine tests passed. Next prove preservation by local writes. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 • Elab lane • Recursive arithmetic

Directly proved the real elaborator's result for the entire signed-int
expression judgment under lexical scope and a source-derived fuel bound.
Built Elab, ElabArithmeticProof, ElabComplete and root. All nine lane
test files passed with 53 standard axiom checks. Direct whole-file
correctness remains open. Next, expression statements and control flow.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity targets · Checked Cminor backend

Target.Backend.compileFor validates the program target and request before
calling the real backend trace. execute_compiled proves the same terminating
behavior in generated pre-expansion Asm, without any source safety premise
beyond the two successful computations. TargetBackend, both CLI checks and
root passed. Next prove completeness for closed finite event executions.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity RISC-V · Checked standalone main

The experimental --checked-main path proves termination of the generated
target-specific Cminor program and the same result in a0. This excludes
the C adapter and final object semantics. Builds and checks passed,
including 28,964 Clang comparisons and eight rejections. Next address
large RV64 constant emission. [Instructions and receipt](docs/progress/PostParity-riscv.md).

## 2026-12-14 · ARM32 complete operation simulation

[PostParity-arm](docs/progress/PostParity-arm.md) records complete operation
simulation and the extended finite termination results. Builds and tests
passed. Next lift ARM byte accesses to memory extension.

## 2026-12-14 — post-parity/helpers, variadic direct caller

`Vararg.caller_fetches` derives AL, materializes the outer CALL, resolves
the first instruction, executes both emitted fragments and mixed reads,
and proves the outer PC survives. All 17 runtime modules and root built
(1,906 jobs). All 35 axiom checks and linked regressions passed. The
remaining cross-stage work is symbol/image correspondence, stack
simulation and an external-call semantics for va_arg. See
[the helpers log](docs/progress/PostParity-helpers.md).

### 2026-12-14 — Post-parity x86, exact modeled stack use

Bounded IA32 and Win64 interpreters check capacity at every instruction.
The static peak in bytes is necessary and sufficient for a successful
modeled run. Explicit and root builds passed (1,913 jobs). Eleven tests
and seven standard axiom reports passed. See the
[receipt](docs/progress/PostParity-x86.md). Next, prove temporary stack
releases never consume caller words.

## 2026-12-14 • Elab lane • Direct function-body elaboration

Directly proved successful execution, validation and preservation through
Elab's real label scan, branch scopes and signed-int function body for
null statements, pure computations, nested blocks, conditionals and
returns. Lexical environment and recursion bounds are explicit. Built
Elab, ElabArithmeticProof, ElabComplete, ElabBodyProof and root. Ten
test files and 63 axiom checks passed. Next, the main definition wrapper.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity targets · Trace replay

Target.CminorReplay admits repeated volatile reads with different results,
checks every expected event, and proves a termination iff for programs using
only standard actions. Successful replay is sound for any fallback relation
and replay_compiled transfers the trace to Asm. Replay and backend tests and
root passed. Next check target stack offsets in Csharpminor lowering.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — Post-parity C2C, direct local assignments

Proved creation of a concrete matching store, preservation of the local
relation and all-order Csem termination of converted returning bodies.
19 modules, LCC and eleven tests passed. Next discharge the initial
local frame hypothesis. See docs/progress/PostParity-c2c.md.

## 2026-12-14 · ARM32 memory extension

[PostParity-arm](docs/progress/PostParity-arm.md) records removal of the
defined-store restriction for every internal no-builtin Mach program.
Builds and tests passed. Next prove trace preservation for external and
builtin steps under an explicit external relation hypothesis.

## 2026-12-14 — post-parity AArch64 addresses and immediates

Both simulations now support Omove, Olowlong, Oaddrstack, Oaddrsymbol,
Oaddimm and Oaddlimm. Checked all immediate patterns and both relocation
paths. Explicit modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next extend
the simulation past single-function entry programs.

## 2026-12-14 · Post-parity RISC-V · Full-width RV64 constants

The RV64 fallback now emits and proves explicit LUI, ADDI and SLLI
sequences. Builds, Lean checks, 29,444 differential comparisons and
eight rejections passed. Next validate instruction fields and bytes.
[Details](docs/progress/PostParity-riscv.md).

## 2026-12-14 — Packed PowerPC text and program execution

Verified name resolution, completeness, alignment, bounds, disjointness
and invocation for multi-function text. Compiled Csyntax mains now have
a source behavior, selected interpreter and packed-byte theorem.
All modules and root built, 753 QEMU and 714 Unicorn runs passed.
[Details and remaining scope](docs/progress/PostParity-powerpc.md).

### 2026-12-14 · Integration of source checks with IA32 and Win64

The merged tree through `8f9245f` builds in 2,620 jobs. The checked raw
source path now proves IA32 and Win64 model returns and caller stack
restoration. Both host harnesses returned 42. The new closed conversion and
pre-parser error theorems passed, as did the three declaration audits.
Of 74 default-option corpus programs, 31 preprocessing transcripts and two
complete source-to-linked-byte examples pass with no supplied headers.
See [integration notes](docs/progress/PostParity-integration.md) for scope.
Next connect the RV32/RV64 modes and complete the ongoing combined tests.

### 2026-12-14 · Integration through the RV32 and RV64 integer models

`bf07a19` passed the combined suite with 93 Lean files and 84/84 reference
parity. A new raw-source route proves Cminor termination for portable signed
expressions on every target and derives the exact XLEN-wide result for
RV32 and RV64. The module and root built, and four compressed or uncompressed
listings returned −42 matching Clang under Unicorn. Native PowerPC64 long
execution still needs QEMU in this worktree. See the
[integration notes](docs/progress/PostParity-integration.md).
Next merge recent extensions and connect the direct frontend theorems.

## 2026-12-14 — Post-parity C2C, local frame construction

Proved allocation, release, interning and Csem behavior of the actual
converted main with any number of distinct automatic int locals. 22
modules, LCC and fourteen tests passed. Next lift to the real driver
preload. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — Post-parity C2C, direct local programs

Proved actual driver conversion and exact Csem behavior on a syntactic
fragment with integer local declarations, assignments, sequencing,
branches and a defined return. 24 explicit modules, LCC and sixteen tests
passed. Next extend the direct proof to compound effects. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 • Elab lane • C99 main definition

Proved direct success and exact raw emissions of `int main(void)` under
source-only body and budget conditions and explicit freshness premises.
The singleton main projection preserves the return observation. Built
Elab, ElabBodyProof, ElabMainProof and root. Eleven regression files
and 70 axiom checks passed. Next, connect to actual Cleanup and file runs.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Direct file preservation

Proved direct `Elab.elab_file` preservation for the bounded pure C99
main grammar, with no validator or target-shape premise. Kernel reduction
discharges actual builtin freshness. The final diagnostic checks may
abort. Built Cleanup, Elab, ElabMainProof, ElabFileProof, ElabFileSound,
ElabDriverProof and root. Twelve regression files and 76 axiom checks
passed. Skip the Cleanup sync `b4c7450` when merging with transforms
`b6e0c7b`. Next, executable source-only classification.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity targets · Csharpminor stack lowering

Target.Cminorgen checks stack limits at the selected width, proves exact
local address evaluation and aligned subaccess permissions, and executes
the lowered program. Target.CminorgenBackend proves the deployed simulation
from Csharpminor through Asm. Root and TargetCminorgen passed. Next move
target-specific pointer casts and arithmetic up to the Clight boundary.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · External signatures

An audit before Clight lowering caught the old 64-bit EF_malloc signature
in function-pointer lookup. Target.Signature now drives calls, tail calls
and main signature checks. The all-target indirect-allocation regression
and root passed. Next supply typed C layout queries for Clight.
See [the target receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · ARM32 finite trace preservation

[PostParity-arm](docs/progress/PostParity-arm.md) records full finite
Mach-to-assembly execution and trace preservation under compatible external
semantics. Builds and tests passed. Next connect non-stuttering progress
to the common simulation framework.

## 2026-12-14 · ARM32 forward simulation

[PostParity-arm](docs/progress/PostParity-arm.md) records ARM Mach to
assembly forward simulation and safe behavior preservation, including
infinite executions. Common trace and symbol agreement, builds and tests
passed. The pre-expansion assembly and earlier compiler boundaries remain.

## 2026-12-14 — PowerPC scalar C companions

The guarded packed Csyntax path accepts additional pure scalar leaves.
A single C fixture produced five callable functions on every PowerPC
configuration. All modules, root and both regression modes passed,
including 768 QEMU executions. [Details](docs/progress/PostParity-powerpc.md).

## 2026-12-14 · Post-parity RISC-V · Uncompressed integer bytes

The optional byte path round-trips instruction fields in Lean.
308 uncompressed integer bodies matched the assembler byte-for-byte.
Builds, Lean checks, 29,444 execution comparisons and eight rejections
passed. Next prove decoded execution against the machine model.
[Commands and remaining limits](docs/progress/PostParity-riscv.md).

### 2026-12-14 — Post-parity x86, preserve caller stack at every prefix

Proved generated scalar bodies balance temporary reservations, reject
stores or releases without a temporary, and preserve the entry stack as
a suffix throughout execution. Root 1,914 jobs, 18 guards and 13 standard
axiom reports passed. See the [receipt](docs/progress/PostParity-x86.md).
Next, handle ordered and unordered SSE2 comparisons.

### 2026-12-14 — Post-parity x86, ordered and unordered SSE comparisons

Proved single and double comparisons using CompCert x86 flag maps and
actual SETcc combinations. All six targets assembled. Twenty-two functions
× 2,048 vectors per ABI matched GCC, including all pairs of eight IEEE edge
values in each precision. Root 1,915 jobs and production proof boundary
passed. See the [receipt](docs/progress/PostParity-x86.md). Next, expose
the full SysV preprocessed source entry for Linux, BSD and macOS.

### 2026-12-14 — Post-parity x86, ordinary preprocessed SysV source

`tools/X86SysV.lean` exposes the standard frontend for Linux, BSD and macOS
x86-64. `compilePreprocessed_correct` proves exact pipeline output and
Csyntax to pre-expansion Asm backward simulation. Explicit and root
builds passed (1,916 jobs). LP64 structures, pointer traversal, indirect
calls and sizeof cross-assembled and Linux matched GCC. See the
[receipt](docs/progress/PostParity-x86.md). The next cross-cutting step
is a target-dependent C and Cminor memory model for full ILP32.

## 2026-12-14 • Elab lane • Executable direct criterion

Proved `direct_iff` and `direct_elab_file_sound` for a source-only grammar
and recursion-budget checker. ElabDirect and root built. Eighteen new
parser-based cases passed, including 140-deep expression and statement
inputs, with five standard axiom checks. Next, investigate success of
the final diagnostic passes.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — Post-parity C2C, direct local updates

Extended direct whole-program preservation to compound assignments and
discarded prefix/postfix updates. 25 modules, LCC and seventeen tests
passed. Next prove switch dispatch directly. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — post-parity AArch64 calls

Proved forward and backward simulations for supported function bodies
including direct, indirect and external calls. Verified that the saved
link register identifies the translated caller continuation. Explicit
modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next extend
the proof to tail calls and nonterminal returns.

## 2026-12-14 — post-parity AArch64 tail calls

Both simulations cover direct and indirect Mtailcall. Checked arbitrary
code suffixes after Mreturn and Mtailcall and branches skipping these
epilogues, including a large offset. Explicit modules, root and
tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next prove Mbuiltin and Mgetparam.

## 2026-12-14 — post-parity AArch64 builtins

The simulations cover all Mbuiltin arguments, register clobbers, results
and traces under the existing external-call interface. Explicit modules,
root and tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next verify the X15 parent pointer cache for Mgetparam.

## 2026-12-14 · Post-parity targets · Clight operators

Typed layout queries, pointer arithmetic, casts, field accesses and block
copies now use the selected target in the new Cshmgen helpers. The root
build and TargetCshmgenAccess regression passed. Next adapt recursive
expression and statement lowering. See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 • Elab lane • Direct success from syntax alone

Eliminated the file-success premise for the direct grammar. Proved
unchanged diagnostics, exact stamp count and sole removal event,
typing, validator acceptance and return agreement. Checked results
correspond exactly to defined source values when there are no prior
errors. Built Checks, Elab, ElabMainProof, ElabFileProof, ElabFileSound,
ElabDriverProof, ElabDirect and root. Thirteen regression files and 87
axiom checks passed. Next, investigate direct local declaration handling.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 · Post-parity targets · Clight lowering

Target.Cshmgen lowers all Clight syntax after local simplification and
executes the resulting Cminor. The deployed simulation reaches Asm.
The root build and TargetCshmgen passed. Next specialize SimplLocals.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — post-parity AArch64 stack parameters

Proved the X15 cache invariant and Mgetparam for all accepted loads.
Every Mach instruction family now occurs in the simulations, but Mop
and Mcond still have syntax restrictions. Explicit modules, root and
tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next expand the operation and branch language.

## 2026-12-14 · ARM32 physical ABI moves

[PostParity-arm](docs/progress/PostParity-arm.md) records EABI/EABI-HF
argument and result moves, including a bit-level execution proof for
overlapping VFP registers. All checks passed. Frame and builtin expansion,
printing and simulation of the full post-expansion stage remain.

## 2026-12-14 · Post-parity targets · Local simplification

Target.SimplLocals executes Clight through the selected lowerings. Its
guarded compiler agrees with Compiler.transf_clight_program. The root
build and TargetSimplLocals passed. Next specialize SimplExpr.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — Post-parity C2C, direct normalized switches

Proved the actual switch conversion, dispatch, fallthrough and breaks in
the local program theorem. 28 modules, LCC and eighteen tests passed.
Next examine broader top-level shapes and links to earlier transformation
proofs. See docs/progress/PostParity-c2c.md.

### 2026-12-14 · Successful frontend execution and SysV listings

All 18 observed branch tips reached `01dbcc3`. The integration path now
derives successful frontend execution on a restricted grammar, validates
every C-to-C pass, and proves SysV listing identity for all three supported
experimental systems. All 17 new Lean guards and ten axiom reports passed.
The combined build reached 2,665 jobs. See the
[integration notes](docs/progress/PostParity-integration.md) for the
remaining syntax and validation conditions. Next finish the combined
gate and connect checked source to PowerPC execution.

### 2026-12-14 · Checked PowerPC byte generation

Added `PPC.compileBytes_sound`, connecting canonical source UTF-8 directly
to the return register of emitted instruction bytes on the PowerPC leaf
model. The explicit build, both axiom checks, six Lean tests, all 27
emulations over nine configurations and four negative CLI checks passed.
The output has no ELF wrapper or loader semantics. See the
[integration notes](docs/progress/PostParity-integration.md).
Next include this regression in the combined suite and audit new target
and source proofs.

## 2026-12-14 · Post-parity targets · Constant conditions

Target.Conversions and SimplExprOps select cast semantics, constant
branches, volatile accesses and field locations. The root build and
TargetSimplExprOps passed. Next integrate recursive Csyntax lowering.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · ARM32 post-expansion frame execution

[PostParity-arm](docs/progress/PostParity-arm.md) records program
expansion for calls, frames and builtins and the word-stack proofs of
frame setup and teardown. Builds and tests passed. Next print and
assemble output. Full expansion simulation remains open.

## 2026-12-14 — post-parity AArch64 scalar arithmetic

Both simulations cover the target floating-point constants, arithmetic,
precision changes, integer conversions, and the integer divisions and
multiply-add/subtract instructions. Explicit modules, root and
tests/AArch64.lean passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next expand the logical and shift operations.

## 2026-12-14 — post-parity AArch64 shifted and logical operands

Proved all shifted arithmetic and logical operands, integer negation and
complement, and all mask-immediate operations in both simulations.
Explicit modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next cover
bit fields, extended operands and rounded shifts.

## 2026-12-14 · Post-parity targets · Csyntax execution

Target.SimplExpr lowers Csyntax to target Cminor and executes it. At x86-64
Linux, interpreter runs imply a Csem behavior under the ordinary safety
premise without requiring backend success. Guarded compilation agrees with
Compiler.transf_c_program. Root and TargetSimplExpr passed. Next address
ABI-specific initialization. See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — Post-parity C2C, finite structured loops

Proved the actual while, do-while and for statement conversions preserve
finite source runs in every Csem evaluation order. All 32 modules, LCC
and nineteen tests passed. Next lift the loop result to programs. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 • Elab lane • Automatic declarations

Proved direct signed-int local declaration elaboration, including scalar
initializers, self-reference, shadowing and repeated binding insertion.
The direct file grammar remains unchanged. Built Elab, ElabLocalProof,
ElabBodyProof, ElabDirect and root. Fourteen test files and 97 axiom
checks passed, as did the default proof boundary source scan. Next,
declaration groups and block bodies.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 • Elab lane • Direct declaration groups

Proved arbitrary nonempty, distinct signed-int declaration groups through
the actual fold, reverse, ordered initialization and lexical scope
extension. Built ElabLocalProof, ElabGroupProof and root. The two affected
regressions and fourteen axiom checks passed. Next, block-body processing
and debug callbacks.
[Lane note](docs/progress/PostParity-elab.md).

## 2026-12-14 — post-parity AArch64 bitfields and extended arithmetic

Proved all twelve insert/extract operations with width clipping and three
extended operand operations including materialization fallback. Explicit
modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next handle
rounded shifts and condition lowering.

## 2026-12-14 · Post-parity targets · Initializer state

Initializer storage uses the selected pointer size and byte order. New
proofs establish size invariants through overlapping writes. Root and
TargetInitData passed. Next adapt Cop constant expression evaluation.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 — Post-parity C2C, whole-program loops

Proved the debug-aware converter succeeds and all Csem behaviors agree
for recognized programs with a defined finite loop evaluation. All 33
modules, LCC and twenty tests passed. Next verify the native compiler
regressions and record the exact shared semantics dependency. See
docs/progress/PostParity-c2c.md.

## 2026-12-14 · Integration · C source through 39 Cminor interpreters

`Interpret.bytes_sound` proves a common silent Cminor result for every
target when the checked source command accepts. The deployed reference
run is justified by backward simulation. Other layouts use per-program
validation. The module and proof roots built, 12 guards and four axiom
reports passed, and the header example returned 42 for all 39 targets.
This uses a fixed frontend and produces no machine code. Next repeat
the combined audit and native regressions on the final snapshots.
See [the integration record](docs/progress/PostParity-integration.md).

## 2026-12-14 — Post-parity C2C, standalone verification

Recorded the unchanged shared CSemantics dependency. The full native
regression suite matched CompCert byte for byte and at runtime on all 84
cases. Root, lcc, all C2C proofs and the production proof boundary passed.
Remaining work begins with earlier-stage loop preservation and internal
calls. See docs/progress/PostParity-c2c.md.

## 2026-12-14 — post-parity AArch64 rounded shifts

Both simulations cover 32-bit and 64-bit division by powers of two with
rounding toward zero. Explicit modules, root and tests/AArch64.lean
passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next cover condition lowering for comparisons, selects and branches.

## 2026-12-14 · ARM32 linked ELF smoke tests

[PostParity-arm](docs/progress/PostParity-arm.md) records the GNU
printer, emission proof boundary, root and module builds and 256 passing
calls on 32 cross-assembled ARM configurations. Use LLD 19 for the
big-endian tests. Next connect Linear stack layout to ARM Mach.

## 2026-12-14 · Integration · Whole library and compatibility checks

All 18 lane snapshots are merged through `697efd1`. The added
`tools/check-lcc-axioms.sh` now covers the three modules absent from
the library import closure via separate imports and checks each executable
independently. It checked 130,302 declarations across 838 modules. All
axioms were standard. The 472 changed library modules, executable proofs
and binaries built, and the 123 Lean test and tool files passed.

The upstream and interpreter regression scripts now honor
`COMPCERT_ROOT` for the reference checkout and its pinned test submodule.
All 94 selected upstream cases, 45 interpreter cases, 84 debug comparisons,
168 canonical exports, 12 Coq checks and metadata smoke passed. All 84
normal programs matched CompCert assembly, status and stdout. The
[combined receipt](docs/progress/PostParity-integration.md) distinguishes
the deployed x86-64 Linux theorem from the partial checked paths. Next
complete the binary corpus and architecture comparisons for this snapshot.

## 2026-12-14 · Integration · Combined checks complete

The complete `tools/check-post-parity.sh` run passed on the 18 snapshots
at `697efd1` with the added ARM smoke command in `74c614d`. No Lean
source changed between these revisions. The additional recursive
expansion run passed. Strict printing accepted 66 of 84 programs and
the layout-assisted checker accepted 83. The ELF check accepted 19 of
74 default cases with five projected executions. Two passed the entire
source and linked-main check without supplied headers.

The checked source command returned 42 for all 39 Cminor configurations.
RV32 and RV64 passed 29,440 leaf comparisons and four mains. All 256
ARM emulations and 27 PowerPC source-byte emulations passed. Without
QEMU here, 84 PowerPC64 long vectors had LLVM and arithmetic checks only.
The [receipt](docs/progress/PostParity-integration.md) identifies each
snapshot, the independent PowerPC execution evidence and later branch
work outside the combined run.

No new optimization was introduced. Full pipeline formalization remains
open. Next connect declaration groups and finite loop observations
through the direct elaboration and transform results, then extend
the linked execution model beyond the restricted entry frames.

## 2026-12-14 · Post-parity targets · Constant expressions

Coperations and Constval handle target C arithmetic and scalar initializer
constants. Root and TargetConstval passed in the target worktree after
the integration snapshot. Next add aggregate initialization.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Aggregate initialization

The selected initializer translator now handles aggregates and proves
exact storage size and deployed byte agreement. All 41 modules, root,
both executables and 26 Lean regression files passed. This follows the
db3e42b integration snapshot. Next prove initial memory preservation.
See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · Post-parity targets · Global agreement and final checks

Four selected passes preserve initial memory, symbol properties and
signatures. Cminor entry agrees with the Csyntax-level machine check.
Pointer selection now has a width-correct source constructor. All 43
target modules, both executables, root, 27 Lean tests, both CLI tests
and all 84 native differential cases passed in the target worktree.
The integration snapshot is db3e42b. Next define a selected Csem global
environment and entry relation. See [receipt](docs/progress/PostParity-targets.md).

## 2026-12-14 · ARM32 Linear stack packing

[PostParity-arm](docs/progress/PostParity-arm.md) records Linear
translation and checking, stack-bound and label proofs, and concrete
Mach callee-save execution. Root, 141 guards and 288 linked calls
passed. A complete Linear-to-Mach simulation remains open.

## 2026-12-14 · ARM32 Linear stack-step simulation

[PostParity-arm](docs/progress/PostParity-arm.md) records operational
Linear semantics and one-step matching for stack accesses. Explicit ARM
and root builds, 148 guards, 123 axiom queries, source scans and 288
linked calls passed. Complete stack-data pointer injection and full
Linear simulation are still open. These additions follow the integration
checkpoint at `a751c2a`.

## 2026-12-14 — post-parity AArch64 condition flags

Verified all 24 condition forms through actual transl_cond execution and
condition-code tests. Explicit modules, root and tests/AArch64.lean
passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Next combine this proof with the final comparison, select and branch.

## 2026-12-14 — post-parity AArch64 operation coverage

Ocmp and Osel now occur in both simulations. SupportedOp.of_translation
discharges operation syntax for every successful transl_op. Explicit
modules, root and tests/AArch64.lean passed. See
[the AArch64 record](docs/progress/PostParity-aarch64.md). Next remove
the remaining conditional branch restriction.

## 2026-12-14 — post-parity AArch64 whole-program simulation

Asmgen.transf_program_correct and transf_program_backward prove the two
simulation directions from Mach to unexpanded Asm for every successful
translation on either ABI. No additional syntax or program-coverage
premise remains. Explicit modules, root and tests/AArch64.lean passed.
See [the AArch64 record](docs/progress/PostParity-aarch64.md). Next
connect the preceding pipeline and the assembly expansion boundary.

## 2026-12-14 — post-parity AArch64 static return addresses

Asmgen.return_address_exists now supplies the return-address witness
needed by Stacking at every direct and indirect Mach call. Explicit
modules and root, tests/AArch64.lean, and the Linux and Darwin constant
differential passed. See [the AArch64 record](docs/progress/PostParity-aarch64.md).
Connecting Stacking and the earlier pipeline remains open.

## 2026-12-14 · Integration · Final target merges and Cminor entry

Three merges preserve the nine remaining lane commits and the previous
`45bb958` snapshot. Target declarations, ARM Linear support and full
AArch64 Mach instruction coverage are now integrated through `3f56dc8`.
The new `Interpret.bytes_initialized` proof connects the shared globals
and entry theorems to checked source input on all 39 targets. The module
and proof roots built in 2,366 jobs, and 14 guards and six standard-axiom
queries passed. Next run the complete combined checks and PowerPC QEMU
tests on this revision. See the [integration receipt](docs/progress/PostParity-integration.md).

## 2026-12-14 · Integration · All first-round target snapshots tested

`d3c7cca` retains the original `45bb958` checkpoint and all nine later
lane commits. All 18 contributing tips are in its history. Explicitly
building and scanning all 858 local modules passed. The whole-module
audit checked 131,956 declarations and found only standard axioms.
All 126 Lean files and the full combined script passed. The separate
84 debug, 94 upstream, 45 interpreter, 168 export and 12 Coq checks
passed, as did recursive expansion. All 84 normal assembly, status and
stdout comparisons were exact.

AArch64 now has forward and backward simulation for every successfully
translated Mach program on both ABIs. ARM has local Linear stack proofs
and ran 288 linked calls. RV32 and RV64 passed 29,440 leaf comparisons,
four checked mains and four additional raw C runs. PowerPC passed
768 QEMU executions, 714 Unicorn executions and 27 raw-byte emulations.
The verified temporary QEMU extraction was removed after the run.

The [final proof and test record](docs/progress/PostParity-integration.md)
distinguishes these results from a general C-to-executable theorem.
Next discharge ARM frame and call relations, connect AArch64 Stacking,
and extend the source and linked execution results beyond the checked
fragments. New optimization passes remain deferred.

## 2026-12-14 · Round 2 integration · Source checker diagnostics

Reproduced 31 accepted preprocessor transcripts and two full acceptances
on the 74 default-option inputs. Proved the first-failure inspector erases
to the original checker. Explicit module and root built, nine guards and
four standard axiom reports passed. Both requested loops stop at typed
statement validation. Next finish the per-file report and connect the
source, typed loop and projected byte proofs. See
[the integration log](docs/progress/Round2-integration.md).

## 2026-12-14 · Round 2 transforms, block-aware typed loops

Added `CSemantics.TypedLoops` for the pre-Unblock tree. The explicit module
build and seven parser-based guards passed, with a root build launched.
Repeated entry of a declaration is outside this fragment. Next connect a
defined observation to the post-Unblock loop evaluator. See
`docs/progress/Round2-transforms.md`.

## 2026-12-14 · Round 2 transforms, common loop actions

The root build for TypedLoopSemantics passed. Added symbolic action proofs
for source locals, initializers, writes, effects and normalized for clauses.
LoopEffects and LCC built (2365 jobs), with seven parser-based tests and
eight standard axiom checks. Next lift these results to whole loop trees.

## 2026-12-14 • Round 2 Elab • Cabs loop semantics

Added bounded Cabs evaluation for structured loops and scoped declarations.
TypedLoopSemantics, ElabLoopSemantics and root built. Twelve guards, two
standard axiom queries and actual parser runs over fixtures 03 and 04
passed. Next, prove agreement with pre-hoisting typed evaluation.
[Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 • Round 2 Elab • Typed loop validation

Built ElabLoopCheck and root. Its proof-producing checker accepted both
unchanged loop fixtures and passed seventeen other tests. Semantic
agreement was tested at eight budgets. Next, prove it for every fuel.
[Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 · Round 2 C2C, captured loops to expanded Asm

The actual driver execution, a recognized post-transformation program
and successful typed loop evaluation yield the exact Csem and compiled
behavior sets through checked non-debug expansion. The module and root
built. Ten guards passed including unchanged 01–04, with five standard
axiom reports. Next prove budget monotonicity and concrete run recovery.
See docs/progress/Round2-c2c.md.

## 2026-12-14 · Round 2 C2C, finite result and machine executions

Proved uniqueness under independent source and target budget changes
and recovered both concrete Asm runs at the accepted machine budget.
Three modules and the root built. Six guards and eleven standard-axiom
checks passed. Next remove the successful frontend premise via checks
before conversion. See docs/progress/Round2-c2c.md.

## 2026-12-14 · AMD64 loop decoder and integer semantics

Built two [loop modules](docs/progress/Round2-binary.md) and the root
in 2,365 jobs. All 30 decode, arithmetic and rejection guards passed.
The register refinement and condition-code proofs use only standard
axioms. Next prove dynamic execution and connect it to the linked image.

## 2026-12-14 — Round 2 AArch64 Linear and frame proofs

Implemented ABI-specific Linear and Stacking. Proved type preservation,
inferred bounds, frame contents, prologue and epilogue properties. The
eight new modules, both roots and both AArch64 Lean suites passed.
[Recovery notes](docs/progress/Round2-aarch64.md) describe the remaining
operation injection and whole-program simulation work.

- Round 2 integration recorded [all 74 source verdicts](docs/progress/Round2-candidates.tsv).
  The original checker accepted two. Missing headers stopped 43, top-level
  shape stopped 22 and typed statements stopped seven. Run
  `bash tests/binary-corpus.sh --breakdown` to repeat the audit.

## 2026-12-14 • Round 2 Elab • Unique loop observations

Proved source evaluation monotone and successful return values unique
across budgets. Built ElabLoopMonotone and root. Four standard axiom
checks passed. Next, typed loop exit preservation.
[Lane note](docs/progress/Round2-elab.md).

### 2026-12-14 — Round 2 expanded Asm trace
- `LoopLayout` and `LoopTrace` prove checked projection of the actual
  expanded execution to relative PCs in both files. A success gives
  `ProgramBehaves` and a dynamic path with individual ELF instruction sites.
- Both modules, root, seven axiom queries and the PIE/non-PIE trace tests
  passed for unchanged programs 01–04. The loops executed 478 and 575
  non-directive instructions. Next compare with independently decoded
  AMD64 execution. See `docs/progress/Round2-expand.md`.

## 2026-12-14 · AMD64 loop execution through RET

[Loop.evaluate_sound](docs/progress/Round2-binary.md) proves projected
execution of accepted linked integer leaves for arbitrary valid caller
memory, volatile registers and flags. Both new modules and root built in
2,367 jobs. All 40 guards passed, with only standard proof dependencies.
Next add PIE and ET_EXEC differential checks and artifact mutation tests.

## 2026-12-14 · Round 2 transforms, convergence through block flattening

`source_converges` maps successful pre-hoisting control flow to the common
loop language at all sufficiently high fuel. Explicit LoopCode, LoopSource
and LCC builds (2367 jobs), seven guards and ten axiom checks passed. Next
realize the common tree on the actual hoisted syntax.

## 2026-12-14 · Round 2 C2C, frontend success from syntax

Separated real conversion and initial-state existence from termination,
proved the shorter syntax check equivalent to successful capture with
that syntax, and connected the finite observation to actual compilation.
Five modules and LCC built. Fifteen new guards and ten standard-only
probes passed. Next characterize finite loop derivations independently of
budgets. See docs/progress/Round2-c2c.md.

## 2026-12-14 — Round 2 AArch64 Stacking simulation

Proved operation injection, external-call separation and forward
simulation from Linear to Mach. The five new modules, roots and both
AArch64 suites passed. The return-address existence parameter will be
discharged in the next [composition step](docs/progress/Round2-aarch64.md).

- Round 2 integration added a [raw-source loop judgment](docs/progress/Round2-integration.md)
  and proved uniqueness and agreement with all sufficiently large
  observation budgets. The four unchanged programs pass source observation.

## 2026-12-14 • Round 2 Elab • Loop exit preservation

Proved source and typed statements and blocks agree on all exit kinds
and failures at every budget. Built ElabLoopFlow, ElabLoopStmtProof and
root. Seven axiom reports and an uncaught jump corollary passed. Next,
whole-program validator soundness. [Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 — Round 2 AArch64 composition

`LinearBackend.compile` has forward and backward simulations from Linear
to unexpanded assembly, plus equal behavior sets for safe sources.
Explicit module and both root builds and both Lean suites passed.
[Proof scope and next execution checks](docs/progress/Round2-aarch64.md).

## 2026-12-14 · Round 2 transforms, validated real loop pipeline

`transformWithDebug_loop_validated` gives the post-hoisting loop result
from a successful typed execution and checked real driver trace. All seven
modules and LCC (2370 jobs), three focused tests and 17 axiom checks passed.
Unchanged C inputs 01–04 passed the parser, elaborator and five-stage
validator. No production changes. Next make the target fuel bound explicit.
See `docs/progress/Round2-transforms.md` for scope and proof interfaces.

## 2026-12-14 · Real PIE and ET_EXEC loop checks

All ten [linked checks](docs/progress/Round2-binary.md) agreed with native
status. All 336 artifact mutations, missing fuel and malformed frames were
rejected. The original binary suite passed. Next prove uniqueness of the
returning trace from a fixed caller state.

## 2026-12-14 • Round 2 Elab • Checked loop programs

Proved whole-program observation equality for every checked translation
at every budget, plus transport and checked Elab soundness. ElabLoopProof
and root built. Six standard axiom queries, nine guards and parse,
elaboration and revalidation of unchanged 01–04 passed. Next, checker
completeness. [Lane note](docs/progress/Round2-elab.md).

- Round 2 integration proved [source through expanded assembly](docs/progress/Round2-integration.md)
  for accepted structured loops, including the actual marked transcript,
  every C-to-C intermediate and exact assembly readback. The four original
  inputs and a separate do/while loop passed this stage.

## 2026-12-14 · AMD64 returning trace uniqueness

The [witness proof](docs/progress/Round2-binary.md) gives a unique
projected result and trace per compatible loaded entry. The changed
modules and root built in 2,368 jobs. The complete loop tests passed.
Next relate the acceptance threshold to the exact trace length.

## 2026-12-14 · Exact AMD64 loop fuel bound

[Loop.evaluate_fuel](docs/progress/Round2-binary.md) proves rejection for
every insufficient budget and stability for every sufficient one. The
module and root built in 2,369 jobs. All 40 guards and 13 proof checks
passed. Next prove the result robust to per-instruction choices of
undefined flags.

### 2026-12-14 — Round 2 paired Asm and AMD64 execution
- `LoopRefinement.check_sound` transfers the expanded singleton result to
  projected byte execution for all valid entries. The complete dynamic
  byte-PC list agrees. `check_runs` constructs an aligned caller for any
  64-bit return address. See `docs/progress/Round2-expand.md`.
- The three modules and root built. The 13 axiom reports, eight unchanged
  file pairs and negative tests passed. Next prove integer test agreement.

### 2026-12-14 — Round 2 integer conditions
- `LoopFlags` proves signed subtraction overflow and condition agreement for
  CMP, TEST, Jcc and CMOV with agreeing operands. PF is undefined in Asm,
  so parity conditions remain outside this result.
- The module, root, eight regression cases and nine axiom checks passed.
  See `docs/progress/Round2-expand.md`. Next combine uniqueness results.

## 2026-12-14 • Round 2 Elab • Relative completeness

Proved validation equivalent to declarative typing and characterized
successful checked Elab calls by typing, actual runs and source execution.
ElabLoopComplete and root built. Seven axiom reports and two corollaries
passed. Next, unbounded source execution rules.
[Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 · Round 2 transforms, explicit loop fuel bound

Proved the computable additive bound `LoopProof.targetFuel p f` for every
transformation stage. A wide block witnesses the need for extra depth.
The seven explicit module builds, LCC (2370 jobs), all three tests, 21
standard axiom checks and unchanged 01–04 passed. Next examine repeated
entry of a block containing declarations without changing the elab API.

## 2026-12-14 · Round 2 C2C, inductive loop behavior and final validation

Proved independent finite control-flow derivations equivalent to typed
evaluation and to each of the three checked compiler behavior sets.
All seven changed modules, root, lcc, original proof boundary, 31 new
guards, three general examples and 37 standard-axiom probes passed.
Marker-bearing inputs 01–04 matched the native results. All four
native regressions matched CompCert byte for byte and at runtime.
Next compose upstream typed returns and downstream binary execution
on the integration branch. See docs/progress/Round2-c2c.md.

## 2026-12-14 — Round 2 checked AArch64 Linear executions

`LinearBackend.check_correct` identifies every source and generated
assembly behavior from a successful internal Linear run and translation.
The two new modules, roots and both suites passed. Thirteen direct
assembly executions agreed with the checked results. See the
[scope and continuation notes](docs/progress/Round2-aarch64.md).

### 2026-12-14 — Round 2 exact projected return observations
- `LoopAgreement` combines both determinacy proofs and composes the
  resulting equivalence back through checked expansion. Results quantify
  over compatible entries, register banks and flags. See
  `docs/progress/Round2-expand.md`.
- Explicit module and root builds and five standard axiom reports passed.
  Next identify corresponding dynamic visits to each instruction.

## 2026-12-14 • Round 2 Elab • Unbounded source rules

Added big-step Cabs execution rules. Proved declaration splitting preserves
bounded execution. Built ElabLoopExec, ElabLoopGroups and root. Three
standard axiom queries and two examples passed. Next, prove execution
equivalence. [Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 · AMD64 concrete flag choices

The [concrete loop proof](docs/progress/Round2-binary.md) covers arbitrary
choices of each undefined flag at each dynamic step. Module and root built
in 2,370 jobs. Forty loaded-memory replays, 10 original binary comparisons,
336 mutations, 42 guards and 20 proof queries passed. Next integrate the
accepted machine traces with the expanded and source programs.

- Round 2 integration proved [source through linked AMD64 returns](docs/progress/Round2-integration.md)
  on accepted leaves with structured loops. The 01–04 PIEs passed with
  traces of 6, 6, 478 and 575 instructions. All 16 invalid checks rejected.
  The actual command theorem includes the optional transcript check.

## 2026-12-14 — Round 2 AArch64 separate compilation

Proved that independent compilation commutes with program linking and
preserves linked Linear semantics. All 69 AArch64 modules and the root
built. The two suites passed 168 guards and 124 axiom checks, and the
proof-boundary gate and 7670 constant differential cases passed. See
[the final scope and next steps](docs/progress/Round2-aarch64.md).

## 2026-12-14 · Round 2 transforms, repeated block entry

Added lexical block lifetimes in ScopedLoops, with store restriction,
expression and effect proofs. The shared TypedLoops interface is unchanged.
Both modules and LCC (2372 jobs), seven scoped cases and four standard
axiom checks passed. Next lift this relation to the loop driver proof.

## 2026-12-14 • Round 2 Elab • Source adequacy

Proved equivalence and determinism for inductive Cabs execution and
successful evaluator runs. ElabLoopRealize, ElabLoopAdequacy and root
built. Nine standard axiom checks and two examples passed. Next,
compose with validation. [Lane note](docs/progress/Round2-elab.md).

### 2026-12-14 — Round 2 matched dynamic instruction visits
- `LoopVisit` relates each occurrence of each body PC to actual expanded
  and projected decoder steps with matching code bytes and surrounding
  execution traces. See `docs/progress/Round2-expand.md`.
- All six lane modules and root built. The three test modules, 32 axiom
  checks and the eight-artifact comparison rerun passed. General register
  correspondence through arbitrary bodies remains open.

## 2026-12-14 · Round 2 transforms, lexical driver simulation

`transformWithDebug_loop_scoped` transports repeated lexical declarations
using the unchanged checker. All ten modules, LCC (2373 jobs), seven scoped
guards, eight further axiom checks and unchanged inputs 01–04 passed.
This theorem starts from typed C. Next support a separate scoped elaboration
handoff. See `docs/progress/Round2-transforms.md`.

- Round 2 integration added checked CLI fallback with proofs preserving
  all earlier successes. The 74-program profile accepted 31 transcripts
  and 4 complete source-to-image checks. PIE and fixed-address CLI tests
  passed on three loops. See [the receipt](docs/progress/Round2-integration.md).

## 2026-12-14 · Round 2 transforms, exact stage equivalence

`transformWithDebug_loop_stages` proves exact same-fuel agreement for all
checked post-Unblock results. `scoped_typed_agree` proves consistency of
both source evaluators where defined. All 11 modules, LCC (2374 jobs) and
the driver regression on 01–04 passed. The four test files include 34
standard axiom checks. Integration handoff and remaining scope are recorded
in `docs/progress/Round2-transforms.md`.

## 2026-12-14 • Round 2 Elab • Unbounded preservation

Connected the independent derivations to real checked elaboration and
eventual typed results. Built ElabLoopTermination and root. Six standard
axiom queries and two corollaries passed. Next, address repeated lexical
declarations. [Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 • Round 2 Elab • Scoped validation

Added a second checker for local declarations in loop bodies and proved
scope restoration across every exit. Built ElabScopedCheck, ElabScopedFlow,
six typed dependencies and root. Four axiom reports and eleven tests passed.
Next, scoped whole-program agreement. [Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 • Round 2 Elab • Scoped loop agreement

Proved whole-program agreement for scoped loop declarations. Built
ElabScopedStmtProof, ElabScopedProof and root. Nine standard axiom
reports and five real program tests passed at ten budgets. Next, scoped
completeness and transform composition. [Lane note](docs/progress/Round2-elab.md).

## 2026-12-14 • Round 2 Elab • Scoped relative completeness

Built ElabScopedComplete and root. Proved the scoped validator complete
for its typing rules and agreement on the shared fragment. Seven standard
axiom reports and a corollary passed. Next, scoped transform composition.
[Lane note](docs/progress/Round2-elab.md).

- All six round 2 contributor tips landed through `e4bbb26`. The
  [combined checker](docs/progress/Round2-integration.md) now validates
  repeated block locals with lexical scope restoration. Six guards
  passed, including a stale-value rejection. Final gates are underway.

- The scoped CLI accepted both shadowing artifacts and rejected the
  uninitialized second iteration. The all-module audit covered 137,406
  declarations and 69,754 theorem declarations across 928 modules, all
  standard-only. The updated test inventory and target gates continue.

## 2026-12-14 · Round 2 combined gate

All six branch tips were merged by `e4bbb26`. The final scoped source
composition is `d9518f3`, with CLI regressions at `de469ca`. The full
post-parity gate and final proof rerun passed. Explicit builds covered
562 changed modules. All 160 Lean test and tool files passed, along
with the 928-module axiom audit, 84 ordinary and 84 debug comparisons,
94 upstream cases, 45 interpreter cases, 168 exports, 12 Coq checks
and the native target suites. PowerPC ran all 768 QEMU vectors.

The default source checker reached four of 74 files through loaded
AMD64 returns. The two new unchanged inputs returned 83 and 100 on
checked traces of 478 and 575 instructions. The unchanged production
theorem still ends at pre-expansion Asm. Next extend the source grammar
and machine semantics beyond this checked integer fragment, and the
AArch64 backend before Linear and beyond unexpanded Asm. Optimization
remains deferred. See [the full receipt](docs/progress/Round2-integration.md).

## 2026-12-29 · Round 3 integration

Branch `round3/integration` holds four merges of the seven lanes of
round 3 (24 and 29 December). The last has elab 73e1145, c2c 5015943,
machine cfaaab7, aarch64-front 8870291, aarch64-back 0587a8e, arm 47cd732
and typed e0ab996; lane typed's later commits wait for lane c2c's order
proof. On that tree `LCC` and eight executables build (6084 jobs), the
five principal theorems are on the three standard axioms with their
statements unchanged since round 2 (`tests/MachOrigin.lean`), the axiom
inventory covers 1797 library modules and 299,009 declarations,
`tests/run.sh` gives 84 of 84 byte-identical assembly files and equal
runs, and the upstream and interpreter regressions pass 94 of 94 and 45
of 45. `tools/check-post-parity.sh` passes its scan, its builds and 237 Lean
test files on that tree; its run to the end is in the record.

Eight defects of LCC that CompCert 3.17 does not have were fixed with
regression tests; ten suspected defects of CompCert are written down in
`docs/progress/Upstream-findings.md` and not reported. The audit of the
new headline statements, `docs/progress/Round3-audit.md`, has six
entries: the AArch64 compiler theorems hold as summarised, the others
hold with caveats, and the x86-64 theorem from the raw text to the bytes
of the image would be overstated as a statement about the whole process
(the C library is a model, code before `main` is outside, the checker
reads the program's own bytes). Record and numbers:
[Round3-integration.md](docs/progress/Round3-integration.md). Next: lane
c2c follows lane typed's update logs, then typed is merged again; the
audit reads the theorems of 29 December that it did not reach.
