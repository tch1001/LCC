# Wave 134 — Independent readiness audit

Date: 2026-10-08 (Asia/Singapore). Read-only audit of the live integration
tree, not a candidate acceptance receipt. HEAD advanced during the review;
the later observed commit was `9e62010c6ebef53c8434780c54ec6c169d2358e1`.
The release validator, export fix, and upstream regression expansion were
being edited concurrently. The initial assignment owned only this document;
the parent subsequently assigned `tests/allocation-rejection.sh` as well.

## Conclusion

The inspected top compiler theorem is a substantive, reference-shaped
semantic-preservation theorem, not `True`, an assumed simulation, or an
always-failing compiler disguised as correctness. The actual normal, timed,
profiled, and allocation-trace compiler paths retain the allocation checker.
I found no checker bypass or new executable wrong-code example in this review.

The initial review found an actionable scanner failure and semantic-scope and
evidence-label qualifications that must not be hidden by the small axiom
list. The parent subsequently repaired/disclosed those findings; see the
resolution section below. The new invalid-oracle regression passes. No
additional core/oracle-binding blocker was found within this bounded review.
This is not a production acceptance receipt: the parent's final lexer fix,
complete upstream rerun, and clean integrated gates remain its responsibility.
Nothing here requires proving glue that upstream itself leaves unverified.
Public-distribution approvals are not blockers to local engineering acceptance.

## Finding 1: source scanner still fails open on execution errors

**Actionable gate defect; independently reproduced after the parent's
`command -v perl` / `command -v rg` fix.**

In `tools/check-proof-boundary.sh`, the forbidden-token pipeline appears as
the condition of `if matches="$(strip_lean_comments_and_strings ... | rg ...)"`.
Every nonzero status takes the same no-match branch. `set -euo pipefail` does
not turn an error in an `if` condition into a failure of the script.

Read-only fault injection, from the repository root:

```sh
bash -c 'rg() { return 2; }; export -f rg; bash tools/check-proof-boundary.sh --scan-only'
printf 'exit=%s\n' "$?"
bash -c 'perl() { return 2; }; export -f perl; bash tools/check-proof-boundary.sh --scan-only'
printf 'exit=%s\n' "$?"
```

Both runs printed:

```text
proof source boundary: 157 local modules; runtime glue excluded
proof boundary source scan passed (build and axiom query not run)
exit=0
```

The shell functions deliberately simulate executable failure; they satisfy
`command -v` and do not modify any source, executable, or dependency artifact.
Real examples include `rg` regex/IO failure and a failed Perl invocation. This
is not a demonstration of an invalid theorem passing the kernel: the later
five axiom queries still have independent value. It defeats the separate
source-hygiene guarantee, including declarations unused by those theorems.

Recommended repair for the owner: check stripping success separately; treat
only `rg` status 1 as no match, status 0 as a forbidden match, and every other
status as an error. Preserve/check each stage's status rather than treating a
failed stripping stage with status 1 as an ordinary `rg` miss. Add the two
failure-injection cases to gate regression coverage. Do not run an expensive
build to test these cases.

Scanner bytes tested:
`3bc9bacc3b5defe1b23c00c14be2f331fc7c723add246e6cf5d91016c30be0b5`.
The result is scoped to those bytes; it should be retired after the owner
repairs and reruns the repros.

## Finding 2: real argv entry points are outside this closed-program model

**Inherited semantic scope, not a newly found LCC wrong-code bug.**

`LCC/Cfrontend/Csem.lean:660` requires the main definition to have exactly
`.Tfunction [] type_int32s cc_default` and begins with `.Callstate f [] .Kstop`.
Upstream `cfrontend/Csem.v:830` imposes the same no-argument main condition.
`LCC/Common/Behaviors.lean:116` includes `program_goes_initially_wrong` when
there is no initial state.

Consequently the closed-program theorem is not a meaningful specification of
OS-provided `argc`/`argv` for a translated `int main(int argc, char **argv)`.
That Csyntax main has no initial state in this model; behavior improvement
from an initially-wrong source does not constrain actual native startup.
This is a concrete qualification to the nonvacuity question, not evidence that
the whole theorem is vacuous. A normal initialized `int main(void)` is within
the intended model.

The current regression itself supplies a useful witness to the distinction:
`tests/abi-smoke.sh:248` defines `main(int argc, char **argv)` and dispatches on
an argument string. Its native mixed-object results are empirical ABI/startup
evidence, not an application of the no-argument whole-program theorem.

Recommended documentation addition: state the initial-state/main-signature
condition, successful memory initialization, and external-environment laws
alongside the existing undefined-behavior qualification. Retain argv tests;
do not exclude otherwise supported argv programs merely to simplify claims.

## Finding 3: bounded iteration is not exactly reference-identical

**Small totalization discrepancy; no practical failure reproduced. This
corrects my earlier `Wave134-ProofAudit.md` wording.**

`LCC/Lib/Iteration.lean:96` evaluates `step` when its Nat fuel is 1 and stops
at 0. Upstream `lib/Iteration.v:143` stops immediately at positive `xH` (1)
without evaluating `step`. Both name their starting bound `10^12`; therefore
Lean allows one more step, rather than only changing the representation.

The minimal source-level reduction is:

```text
Lean: PrimIter.iter (fun _ : Unit => Sum.inl true) 1 () = some true
Coq:  iter step xH state accessibility_proof = None
```

These follow directly from the inspected defining branches; no new Lean/Coq
build was run for this audit. `PrimIter.iterate_prop` still proves the required
invariant of any successful result, and Kildall consumers use that invariant.
This is not an extra axiom or a demonstrated unsafe accepted allocation. It
does preclude an unqualified claim of exactly identical bounded acceptance
behavior. Either align the count with a focused boundary test, or disclose the
one-step difference. It is not, by itself, a credible practical production
blocker at the `10^12` limit.

The separate allocator parallel-move fuel and mismatched-list totalizations
recorded in `Wave134-ProofAudit.md` remain unchecked oracle-fidelity details.
Their returned candidates still face `Allocation.check_function`; absence of
a fuel-nonexhaustion proof is not permission to claim a checker bypass.

## Finding 4: executable guards are not kernel proof witnesses

**Evidence-label correction, not a forbidden proof escape in the compiler.**

`LCC/Driver/PipelineTest.lean` calls its `#guard` assertions “kernel-checked”.
In the pinned Lean v4.32.1 sources,
`Lean/Elab/Tactic/Guard.lean:155` implements this command using
`unsafe evalExpr (checkMeta := false) Bool ...`. The guards do not introduce
proof terms witnessing successful compilation or source termination.

The hand-built return-42 compilation test is valuable executable evidence;
it must not be described as a kernel-checked semantic nonvacuity witness.
This does not invalidate the genuine five `#print axioms` theorem receipts.
If a formal witness is wanted, add a theorem about a concrete initialized
no-argument main and its successful core compilation, rather than relabelling
the current evaluation guards. No such witness was added or claimed here.

## Finding 5: input provenance is narrower than a frozen toolchain

**Concrete receipt-scope gap; coordinate with Kuhn's active integrity work.**

At review time, `write_external_integrity_manifest` in
`tools/validate-release.sh` includes selected binaries, configuration, runtime
archive, `Clight.vo`, installed `stdarg.h`, and the upstream test checkout.
It does not include all headers selected by the configuration, resolved
preprocessor/assembler/linker executables, or ambient include/tool-selection
environment. `Configuration.Config` stores those commands; preprocessing
actually uses `flags.stdlib_path/include` in
`LCC/Driver/Frontend.lean:145`.

For example, changing the resolved CompCert `include/float.h` or
`include/stddef.h` between checks does not alter any explicitly listed header
in that manifest. Likewise hashing the literal `prepro=gcc` configuration
does not freeze the executable selected by `PATH`. The host `gcc --version`
receipt is not a byte identity for every configured tool or its subordinate
tools. This was established from the manifest construction, not by mutating
shared external inputs.

The current documentation carefully says **major** external inputs, which is
more accurate than claiming a hermetic runner. For credible reproducible
engineering acceptance, freeze the runner image/environment or extend the
before/after inventory to resolved configured tools and runtime/header trees,
recording allowed ambient inputs. This is a provenance requirement, not a
request for a theorem about GCC, libc, or the operating system.

## Positive checks: theorem, imports, checker, and actual path

- `Compiler.transf_c_program_correct` at
  `LCC/Driver/Compiler.lean:763` assumes successful concrete compilation and
  concludes backward simulation. It obtains a composed pass match from
  `transf_c_program_match`, then semantic preservation; it does not assume the
  desired simulation. Upstream `driver/Compiler.v:446` has the same essential
  shape. Separate compilation uses successful logical linking, as upstream.
- `Smallstep.BSimProperties` at `LCC/Common/Smallstep.lean:950` includes
  well-founded stuttering, matching initial/final states, progress, matching
  actual target steps, and public-symbol preservation. `Csem.step` and
  `Asm.Step` are operational relations, not trivially inhabited replacements.
  The refinement corollary additionally requires that source behaviors do not
  go wrong. Axiom counts alone would not establish any of these facts.
- The explicit semantic assumptions are substantive. `ExternalCalls` at
  `LCC/Common/Events.lean:2232` carries external-function and inline-assembly
  relations and `ExtcallProperties`: typing, memory behavior, trace matching,
  receptivity, and determinacy. It is not a checked identification with the
  installed libc or arbitrary inline assembly. `StrategyDecisions` supplies
  decisions, not assertions that the decided propositions always hold.
  Options/printers and seven oracle/heuristic interfaces are additional
  parameters; none appears merely by printing proof axioms.
- A read-only local import traversal found 280 modules for `LCCMain` and 165
  for `ClightgenMain`, with no Mathlib import in either closure. Their external
  imports are Std modules. Some core proof modules import
  `Std.Tactic.BVDecide`; importing it is not invoking `bv_decide`, and is not
  being misreported as such. The canonical source gate excludes its use.
- Two visible code-generation rewrites are actual equality theorems:
  `Pos.ofNat_eq_ofNat2` and `Inlining.posAdd_eq_posAdd2`, tagged `@[csimp]`.
  They are not unchecked `implemented_by` replacements. Correct execution
  still relies on Lean's compiler/runtime and native build toolchain; the
  kernel axiom receipt is not a machine-code verification certificate.
- Pure allocation types the RTL, obtains an oracle candidate, and calls
  `check_function` before returning `.ok`; see
  `LCC/Backend/Allocation.lean:1220`. `CompilerProfile.allocationFunction`
  retains the same type/check ordering for both its default oracle and the
  effectful callback. The checker error is propagated, not logged and ignored.
  Linearization separately checks duplicate/omitted reachable nodes.
- `Pipeline.compileCFile` derives the reserved-register configuration from
  C2C pragma state and supplies it in normal/profile/trace modes. The
  `-dalloctrace` callback returns its candidate into `CompilerProfile`, not
  directly into later passes. No inspected CLI switch skips the checker.
- Pure, trace, and timed source composition preserves the 21 upstream pass
  invocations and option conditions. The timed allocation traversal retains
  definition order and `In function <id>:` error wrapping. This is source
  review, not a new IO outcome theorem; the existing readiness document
  already states that distinction correctly.
- The attribution fix is present: `RegallocProfile.coloring` materializes
  `spill_cost_table`, uses `SpillCosts.get_stats costs`, constructs the
  interference graph, and runs `IRC.coloring` before returning
  `IRC.location_of_var colored`. The old function-valued-cost/late-coloring
  finding must not be carried forward as an unresolved defect.
- `Configuration.validateTarget` rejects non-x86/non-64/non-standard/non-Linux
  or big-endian configurations, consistently with the fixed `Archi` and
  machine-layout definitions. PIC configuration now feeds the initial flags.
  Expansion, assembly printing, atom naming, host object linking, and runtime
  startup remain outside the pre-expansion Asm theorem, just as the declared
  executable boundary says. No demand to verify all such glue is added here.

## Focused regression recommendations

The existing timing smoke compares one small program in normal/timed/profiled
modes. Allocation smoke additionally covers pressure, reserved `rbx`, traced
output, and per-file reset. Those are meaningful tests, but do not exercise
checker rejection through the effectful callback.

The highest-value additions, without claiming an IO theorem, are:

1. Supply an intentionally invalid LTL candidate through both allocator
   interfaces; require the same checker error, no successful later-pass
   result, and no emitted assembly. This protects the mandatory boundary
   against future edits to duplicated effectful composition.
2. Compare normal/pure-trace and timed outcomes over the complete corpus,
   optimization/debug combinations, pragma reservations, spill rounds, and
   deliberate pass failures. Compare exact `Res` errors, typed trace order,
   and successful pre-expansion Asm values; text comparison is secondary.
3. Keep explicit argv/mixed-ABI and post-expansion instruction regressions
   as executable evidence. Do not attribute them to the closed no-argument
   theorem or require an unrelated whole-driver proof before local use.

The parent is already expanding the upstream Makefile/Runtests-complete
regression and strengthening receipt integrity. This audit did not duplicate
those runs or edit their tools.

## Initial read-only validation and provenance

- Read `AGENTS.md`, current readiness/validator code, root entry points,
  relevant proof/executable definitions, local Lean guard implementation,
  upstream CompCert definitions, and existing integration receipts.
- Executed only the two source-scanner fault injections and read-only source,
  import, and hash inspections. No Lake build, native rebuild, fresh axiom
  query, broad regression, or source/dependency artifact substitution occurred.
- `git diff --no-index --check /dev/null
  docs/progress/Wave134-ReadinessAudit.md` emits no whitespace diagnostics
  (status 1 for the added-file comparison).
- Inspected `/tmp/lcc-wave134/proof-boundary-candidate2.log`: successful
  158-job build and the five exact receipts
  `[propext, Classical.choice, Quot.sound]` for monolithic correctness,
  separate correctness, preservation, refinement, and pure trace outcome.
  Receipt SHA-256:
  `5d33443b91cc5fe14e0922bb0df2b09b9bf991177d447e91db01f15d03c80585`.
  This is the parent's earlier receipt, not a fresh check of every live edit.
- The reported 84 ordinary, 84 debug, and 48 generated successes were not
  rerun here. During handoff the parent reported complete-upstream progress
  of 93/94, with the one acknowledged quadratic-lexer timeout under repair,
  superseding the earlier 12-case sample. The parent also reported the export
  fix passing all 168 emissions and 12 real Coq checks. Those statuses are
  parent-reported, not independently rerun here; the lexer rerun and clean
  single-candidate validation remain pending.
- This audit does not declare production readiness, does not count excluded
  GCC aggregate-ABI diagnostics as passes, and does not impose optional
  public-distribution authorization on local engineering work.

## Follow-up resolution and invalid-oracle regression

The parent reported and source reinspection confirmed these responses:

- Source stripping is checked separately; `rg` statuses 0, 1, and errors now
  have distinct branches. `tests/proof-boundary-selftest.sh` covers Perl
  status 1, rg status 2, and a healthy scan. The parent reports those tests
  passing, plus its fresh full-build4/five-axiom receipt. I inspected the
  repaired branches, without duplicating the full proof build. Finding 1 is
  closed for the exercised failure modes, not a claim of a complete Lean
  source parser.
- Provenance now inventories resolved configuration tools, GCC subtools,
  Lean/Lake binaries, all configured runtime/header files, and the allowed
  environment before/after. The documentation expressly excludes a hermetic
  OS/system-header/dynamic-library guarantee. This addresses finding 5 at the
  declared bounded level; no broad provenance test was repeated here.
- Readiness text explicitly qualifies main signature, initial memory,
  external environment, and the one-step iterator delta. The parent also
  corrected executable-guard labels. Findings 2–4 are disclosed/corrected;
  no whole-IO theorem or altered iterator semantics is implied.

On the parent's focused follow-up request I added
`tests/allocation-rejection.sh`. It writes a temporary Lean probe importing
the existing `LCC.Driver.PipelineTest` return-42 Csyntax fixture, and reuses
the actual backend instances plus per-unit atom/oracle configuration. It:

1. Requires ordinary `Compiler.transf_c_program` with the real allocator to
   return `.ok`, preventing an always-failing fixture from passing.
2. Installs a pure `Allocation.RegallocOracle` that returns `.ok` containing
   a deliberately malformed LTL candidate: empty code and an extra signature
   argument. The public core compiler must return `.error`, never `.ok Asm`.
3. Sends that same candidate construction through
   `CompilerProfile.Config.allocationOracle`, leaving the ordinary imported
   allocator as the fallback. The callback must execute exactly once for
   main. Ignoring this callback would run the successful ordinary allocator
   and fail the test.
4. Computes the direct checker error on the actual callback RTL and candidate,
   then deliberately returns the malformed candidate anyway. Both public
   compiler results must equal this observed checker error, including the
   source-function wrapper; no particular checker message is guessed.
5. Requires the effectful typed trace to stop after the pre-allocation RTL
   hook, with no LTL/Mach event.

Validation:

```text
bash -n tests/allocation-rejection.sh
bash tests/allocation-rejection.sh
Build completed successfully (280 jobs).
allocation checker rejected both oracle paths:
  [MSG "In function ", CTX 16, MSG ": ", MSG "At PC ", POS 2,
   MSG ": unmatched block"]
allocation rejection checks passed
```

The error above abbreviates the printed binary-positive constructors as their
numeric values; the test compares original `Errmsg` lists, not rendered text.
The dependency build explicitly targets `LCC.Driver.PipelineTest` and
`LCC.Driver.CompilerProfile` while holding `/tmp/lcc-wave134-build.lock`.
The same lock covers `lake env lean -DwarningAsError=true --run` on the
temporary probe, without writing a shared probe olean or native artifact.
The initial probe elaboration exposed a missing `PTree.empty` type argument
and a local-instance scope issue; both were fixed in the test, and the next
run passed. No compiler, checker, proof, or foundational source was changed.

Script SHA-256 at validation:
`bb604e856eefb75bf17fae6ee77bd3525207e2a95446970249a244c93f4af823`.

This is one executable rejection-path regression, not formal IO equivalence,
not every malformed LTL candidate, and not a full optimization/configuration
matrix. Broader equivalence coverage remains useful but is not silently
claimed by this result.

Changed paths:

- `tests/allocation-rejection.sh`
- `docs/progress/Wave134-ReadinessAudit.md`

## Follow-up: proof-preserving parser buffer cursor

The parent subsequently assigned `LCC/MenhirLib/Interpreter.lean` and necessary
Menhir proof modules for the remaining `floats.c` parser timeout. The parent
owns `Parse.lean`, build resource control, and the end-to-end regression.

### Root cause and implementation

The original buffer was a function stream, and every `tail` constructed
`fun index => previous.buf (index + 1)`. After many shifts, looking up the next
token traversed every preceding closure. The parent's Array-backed input
lookup removes list indexing but does not remove that closure chain. Its
compressed GDB trace reported 13,871 `lean_apply_1` frames below
`Interpreter.step` and `parse_fix`.

The new representation is an extensional quotient of an internal pair:

```text
source : Nat -> token
offset : Nat
equivalent first second :=
  forall index, first.source (first.offset + index)
              = second.source (second.offset + index)
```

`Buffer.ofFn` starts at offset zero; `buf` observes the represented stream;
`tail` increments the offset while retaining the original source. Quotient
elimination is computable. It is not a noncomputable representative choice,
unchecked implementation override, or separate parser bypass.

Raw cursor pairs alone would invalidate extensional equality and
`tail (cons token buffer) = buffer`. Quotienting repairs exactly that issue:
`Buffer.ext`, `head_cons`, `tail_cons`, and `cons_head_tail` are all proved.
`ofFn_buf` and `buf_ofFn` give both directions of the original function-stream
view; `buf_tail` gives pointwise shift preservation.

The original `step`, `parse_fix`, stack invariants, semantic actions, and
correctness/completeness theorem statements are unchanged. The completeness
shift case replaces one former `rfl` with the proved head/ tail equations.
`Main` uses `Buffer.ofFn` in its four constant-stream constructions, updates
the old constructor documentation, and adds a general repeated-tail lookup
theorem, a small kernel reduction example, and an executable 100,000-tail
indexed-token regression. The parent adapted Parse's Array and diagnostic
replay constructors and its pointwise lookup proof separately.

### Completed validation

- A standalone scratch prototype proved the stream laws and arbitrary
  repeated-tail lookup preservation, printing only `propext` and `Quot.sound`
  for those three queried results. One million prototype tails returned the
  expected token in 219 ms. This is a prototype microbenchmark, not a timing
  of the finished compiler.
- Explicit builds of `Interpreter`, `Interpreter_correct`,
  `Interpreter_complete`, and `Main` passed under
  `/tmp/lcc-wave134-build.lock` (12 jobs). The initial completeness `rfl`
  failure was repaired with the actual stream laws.
- Adding the durable indexed-token regression initially exposed typeclass
  inference through its grammar definition; changing that test definition to
  an abbrev fixed it. The later combined build successfully rebuilt `Main`
  (402 ms), executing its 100,000-tail guard, and built the Menhir native
  objects. It did not complete the compiler build, as detailed below.
- Generated current-source C at
  `.lake/build/ir/LCC/MenhirLib/Interpreter.c:216` implements
  `Buffer_tail___redArg` by retaining field 0, incrementing offset field 1,
  and reusing or allocating a two-field constructor. That function has no
  `lean_alloc_closure` or `lean_apply_1`; it does not build a new source
  closure. This is code-generation inspection, not a verified native-cost
  theorem.
- `git diff --check` passed for the three changed Menhir modules. No custom
  axiom, placeholder, native decision tactic, unsafe declaration, generated
  parser edit, or cached-artifact replacement was introduced.

### Incomplete aggregate build and resource handoff

At the parent's request, the next locked build targeted the four Menhir
modules, `LCC.Cparser.Parse`, and `lcc`. Because generated
`Parser_tables1.lean` imports `LCC.MenhirLib.Main`, the changed buffer type
invalidates the entire generated table/validator closure. The combined run
launched more than twenty large validator processes concurrently and thrashed
the host: approximately 59–60 GiB of 62 GiB RAM plus all 2 GiB of swap were
occupied. Two observed validator exits were status 137 before the parent
stopped the exact build process tree, after roughly 1h43m. The new compiler
binary is **not** ready from this run; no `floats.c` speedup or root-build pass
is claimed.

Completed generated-validator receipts before the stop included start-goto,
nullable stability, first stability, and shift-head-symbols; the last took
2,406 seconds under this resource contention. The first observed failed
modules were `Parser_v_is_goto_head_symbs` and
`Parser_v_is_non_terminal_closed_7`. These were process/resource failures,
not reported failures of the changed Menhir proofs.

The parent owns recovery and scheduling. Its single 300-second bounded
`LEAN_NUM_THREADS=2` goto-head-symbols probe passed: approximately 36 seconds
inside Lake, 44.57 seconds elapsed, and 10,647,000 KiB maximum RSS. The parent
then started serial validator priming with 600-second per-target limits,
followed by the root/Menhir/Parse/binary aggregate. Its log is
`/tmp/lcc-wave134/parser-validators-serial-build.log`. This worker did not
relaunch any build. Locally inspected toolchain facts:

- Lean's CLI and `Lean/Shell.lean` document `-j` / `--threads` and `-M` /
  `--memory`. Lake 5.0.0's local help exposes no analogous jobs flag.
- Lake's `Job.async` uses `BaseIO.asTask`; I have not established that merely
  setting the thread environment variable is a hard child-process cap.
- Lake documents `weakLeanArgs`, which can carry Lean resource flags without
  invalidating build traces. Any configuration change is for the parent to
  own, not an edit made here.
- An explicit sequential loop over the 28 validator leaves is a clear
  scheduling bound. Exclude the `Parser_v_is_non_terminal_closed` aggregator
  until its 16 numbered chunks have finished, or it can launch them together.
  Then build the aggregator, Parse, and executable/root targets normally.

For future changes, the generator's `Parser_tables1` import of `Main` is the
avoidable dependency edge: tables and validator facts should depend on the
grammar/automaton/validator interfaces, while the final parser entry module
imports the interpreter proofs. Adjusting that generator is outside this
worker's ownership and would itself require ordinary source-aligned
validation. It is not a justification to replace artifacts with older ones.

With explicit parent permission, a read-only query/microbenchmark then used
the already-built Menhir oleans, without any dependency build or shared
output artifact:

```text
lake env lean -DwarningAsError=true --run /tmp/lcc-wave134/BufferCursorReceipt.lean
Buffer.tail_cons:      [propext, Quot.sound]
Buffer.cons_head_tail: [propext, Quot.sound]
Buffer.ofFn_buf:       [propext, Quot.sound]
Main.parse_correct:    [propext, Quot.sound]
Main.parse_complete:   [propext, Quot.sound]
Main.unambiguity:      [propext, Quot.sound]
actual Buffer: 1000000 tails, head 3000007, 223ms
cons/tail prefix regression passed
```

The complete qualified axiom output is retained in
`/tmp/lcc-wave134/buffer-cursor-proof-receipt.log`. The scratch prefix test
initially needed explicit grammar parameters for numeral type inference;
after that scratch-only fix the whole command exited zero. This query is
about the current imported implementation, unlike the earlier standalone
prototype timing. It is still a small stream-operation benchmark, not the
native `floats.c` compilation measurement.

Remaining required parent evidence: resource-bounded generated-validator
completion, Parse and native `lcc` build, `floats.c` and scaling/negative-input
regressions, and final root integration. These are not represented as passed
by the Menhir theorem or stream benchmark receipts.

Additional paths changed for this performance fix:

- `LCC/MenhirLib/Interpreter.lean`
- `LCC/MenhirLib/Interpreter_complete.lean`
- `LCC/MenhirLib/Main.lean`

The parent's `LCC/Cparser/Parse.lean` changes and resource-control actions are
not attributed to this worker.

## Follow-up: bounded safety-validator proof chunks

Serial scheduling alone was insufficient for the original
`Parser_v_is_goto_past_state` declaration: the parent reports a 40 GiB address
space cap failure after 449 seconds, with approximately 26.5 GiB RSS and
`std::bad_alloc`. Raising the limit, replacing artifacts, and weakening the
validator were not used as remedies.

The new owned module `LCC/MenhirLib/Validator_safe_split.lean` imports the
unchanged `Validator_safe` and `Validator_complete_split` modules. It reuses
`Validator_complete.chain` but does not edit either existing module or change
the original safety definitions. The exported generator API is:

```text
Validator_safe.stateChunk A stateIdx body lower upper
Validator_safe.stateChunkAll A stateIdx body ranges
Validator_safe.gotoPastStateBody A
Validator_safe.shiftPastStateBody A
Validator_safe.reduceOkBody A
Validator_safe.is_goto_past_state_of_chunks A stateIdx bound stateBound ranges covered checked
Validator_safe.is_shift_past_state_of_chunks A stateIdx bound stateBound ranges covered checked
Validator_safe.is_reduce_ok_of_chunks A stateIdx bound stateBound ranges covered checked
```

`stateChunk` runs the exact body over `all_list` states whose indices are in
the half-open range, returning true for the other states. `stateChunkAll`
conjoins these checks. `forallb_state_chunks` proves recovery over a chained
interval, and `stateAll_of_chunks` uses an explicit bound on every state
index to recover the full `List.all`. Neither index injectivity nor a claim
that unchecked states are harmless is assumed.

The three body adapters are definitionally equal to the respective original
outer-state predicates; their `_eq` theorems are `rfl`. Each `_of_chunks`
theorem concludes the **original** `is_* A = true`, not an alternate safety
condition. Empty ranges are permitted, but the chain and global state bound
still require coverage. This preserves the exact premises consumed by the
existing `safe_is_validator` theorem.

Validation performed by this worker:

```text
flock /tmp/lcc-wave134-build.lock env LEAN_NUM_THREADS=2 \
  lake build LCC.MenhirLib.Validator_safe_split
Built LCC.MenhirLib.Validator_safe_split (323ms)
Build completed successfully (10 jobs).

lake env lean -DwarningAsError=true /tmp/lcc-wave134/ValidatorSafeSplitReceipt.lean
```

The second command uses existing oleans and writes no shared output. It
kernel-checks a generated-style two-chunk aggregate on the existing toy
automaton, all three recovery bridges, rejection of missing interval
coverage, and a false state predicate that is skipped only in an empty range
but fails in its covered range. Its initial scratch bound proof needed to
unfold the constant index before `decide +kernel`; after that scratch-only
fix the complete query exited zero.

The general all-states bridge, all three validator bridges, and all three
toy recovered theorems each print exactly `[propext, Quot.sound]`. The raw
seven-query output is `/tmp/lcc-wave134/validator-safe-split-proof-receipt.log`,
SHA-256 `df7789690cb0f79714a0a1b10667125c621119442003a87fd920916c4ee27119`.
The new module has no placeholder, custom axiom, unsafe declaration, native
decision escape, or Mathlib import. Whitespace checks emit no diagnostics.

The parent independently reports the first real generated chunk
`Parser_v_is_goto_past_state_0` passing kernel checking in 10 seconds
(11.04 seconds elapsed, peak RSS 2,432,608 KiB). This validates the exact API
against the generated C automaton and is substantially below the failed
monolithic check's memory use. It is one chunk's resource measurement, not a
universal memory bound or a claim that every chunk has passed.

The parent owns the generator, three aggregators, 48 new safety chunks,
round-trip tests, and the subsequent 73-leaf serial/full-root integration.
This worker built only the new generic module, not all generated validators.
The helper source is frozen at SHA-256
`fb53aa6d8679d3ce4e37ae2932bc38838d1516eefd931eb8e0c6f3b2da031842`;
no late guards or source changes were added after the first chunk build.
Remaining end-to-end `floats.c`, compiler binary, root, and complete-regression
acceptance stays with the parent.

Paths changed for this proof-build fix:

- `LCC/MenhirLib/Validator_safe_split.lean`
- `docs/progress/Wave134-ReadinessAudit.md`
