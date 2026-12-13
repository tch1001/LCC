# Post-parity driver verification

## 2026-12-14 — pure driver paths

* `LCC.Driver.FrontendHookProof` factors successful `FrontendHook.run` into
  the original string check, parse, elaboration in the exact builtin environment,
  cleanup-event replay, debug-aware C-to-C passes, both diagnostic checkpoints
  with zero errors, and conversion with the resulting Unblock events. This is
  a data-flow theorem. It leaves the meaning of each intermediate to the
  corresponding language proofs.
* `LCC.Driver.PipelineProof` specializes compiler simulation to
  `Pipeline.compile_csyntaxTrace`, for all concrete flags, atom tables,
  relocation and inlining policies, and allocator configurations. The only
  remaining typeclass parameter is the external-call semantics. The proof
  uses classical decisions for the two existing strategy propositions locally.
  If all source behaviors are a given silent termination, every behavior of
  this pre-expansion Asm has that same result.
* `Pipeline.compile_csyntax_ok` connects the String result of the pure driver to
  the simulated program, successful expansion, and the exact renderer.
  `finish_translation_ok` splits both rendering paths, including the debug
  expansion state and source list. These facts confer no semantic guarantee
  on assembly strings, binary code or DWARF.
* `lake build LCC.Driver.Pipeline LCC.Driver.PipelineProof LCC.Driver.FrontendHookProof LCC`
  and `lake env lean tests/PipelineProof.lean` pass. All five public checks
  report exactly `[propext, Classical.choice, Quot.sound]`. Both proof modules
  are root imports, outside the original five-theorem closure.
* Next prove equal compiler results through profiling, including the alternate
  allocator and `-dalloctrace`. Then relate normal IO returns to the actual
  front-end result and assembly emission. Filesystem, OS, external tool,
  runtime and hardware fidelity are separate obligations.

## 2026-12-14 — configured, traced and profiled allocation

* `Regalloc.regalloc_with_config_eq` proves that the special empty-config
  dispatch agrees with the uniform implementation. Induction on spill fuel
  in `Regalloc.regalloc_with_trace_result` proves exact equality at both
  trace settings for all functions and reserved-register configurations.
* `LCC.Driver.IOProof` defines partial correctness on Lean's IO states. For
  each normal return of `RegallocProfile.run`, `run_result` proves agreement
  with `Regalloc.regalloc_with_config`. The proof tracks temporary state
  through splitting and spilling, accounts for the decomposed graph building
  and coloring, and preserves even the precise failure result. Clocks and
  observers can throw. No assumptions about their results are needed.
* The verified checker is still required to validate the common candidate.
  Nothing about graph coloring quality or the contents of text dumps follows.
  The runtime definitions are unchanged. Private helper lemmas live alongside
  the private algorithms, avoiding a wider executable API.
* `lake build LCC.Backend.Regalloc LCC.Backend.RegallocProfile LCC.Driver.IOProof LCC`
  and `lake env lean tests/PipelineProof.lean` pass, all eight receipts at
  exactly the same three standard axioms. Next prove full profiled trace
  agreement and specialize to all real driver modes.

## 2026-12-14 — complete compiler profiling and mode selection

* `CompilerProfile.transf_c_program_result` relates every timed pass to
  `CompilerTrace.transf_c_program`. This preserves the ordered program
  payloads and failure prefixes, including the exact contextualized
  allocation errors. Its sole callback agreement requirement applies to
  arbitrary caller-supplied allocator overrides.
* The actual dispatch is now named `Pipeline.compileTranslation` and called
  by `compileCFile`. `Pipeline.compileTranslation_result` proves equality of
  every normal return with the ordinary traced compiler, discharging both
  profiling callbacks via the allocation proofs. No agreement premise
  remains. This covers all combinations of the two profiling controls,
  allocation tracing and compiler flags. `compileTranslation_correct`
  establishes the same pre-expansion simulation. `writeRun_preserves`
  covers the compiler result even on a returned dump failure.
* Explicit module builds of `LCC.Driver.CompilerProfile`, `LCC.Driver.Pipeline`,
  `LCC.Driver.PipelineIOProof`, `LCC` and `lcc` pass. All 13 checks in
  `tests/PipelineProof.lean` depend on the three standard axioms.
  `bash tests/timings-smoke.sh` and `bash tests/allocation-smoke.sh`
  pass on the rebuilt executable, including a reserved-register program.
* Next derive a direct theorem on normal `compileCFile` execution, recovering
  both the external read and final assembly emission. IO exceptions, timing
  measurements themselves, files on disk and execution of machine code are
  independent of the current result.

## 2026-12-14 — `compileCFile` from actual read to actual write

* `Pipeline.timeIO_returns` handles the IO timers and exception branch.
  `parse_c_file_result` recovers the actual frontend success including
  diagnostics and the dump side effects.
* `Pipeline.compileCFile_correct` applies to every normal return with
  `s.frontEnd = defaultFrontEnd`. It recovers the text read by this call,
  its `FrontendHook.run` translation, actual IO transitions for compilation
  and the successful dump receipt, pre-expansion simulation, real debug or
  normal rendering and the successful `emitAssembly` transition ending at
  the final world. The read and write are Lean IO facts, with no claim
  about bytes persisted to a file or the behavior of other processes.
* `Pipeline.compileCFile_plain` supplies the direct expansion and text
  equalities needed for downstream checking when debug mode is off.
  No source validity, semantic correctness of rendering or successful
  execution of the external build tools is presumed.
* `lake build LCC.Driver.CompileFileProof LCC` passes. The 17 declarations in
  `lake env lean tests/PipelineProof.lean` report only the standard three
  axioms or a subset. Next lift to `runPlan` and the planned C units.

## 2026-12-14 — source coverage and ordered execution of the real plan

* Named the existing planning fold step in `Driver.lean` and proved
  `Driver.compilation_plan_sources` by preserving the projected ordered source
  list for each source and linker input. It handles duplicates, assembly
  inputs, headers, and the existing distinct treatment of preprocessed C.
  For non-interpreter modes there are no early interpreter actions.
* `LCC.Driver.RunPlanProof` handles the concrete for-loop, environment survey,
  total timer and finalizers. `runPlan_actions` recovers the ordered
  `ActionsRun` trace with successive IO worlds, including possible early
  interpreter returns. The non-interpreter case covers every scheduled
  action and can only return zero normally. For each C input,
  `planned_compilation_correct` recovers its resolved artifacts, file read,
  actual translation, checked core simulation, expansion and emission.
  The guarantee applies separately to each unit. The semantics of a linked
  executable remains a distinct obligation.
* `lake build LCC.Driver.Driver LCC.Driver.RunPlanProof LCC lcc` and all 21
  receipts in `tests/PipelineProof.lean` pass with standard axioms only.
  `bash tests/driver-cli.sh` failed first because its hard-coded parent path
  lacks `compcert.ini` on the worktree. Ran a temporary copy with only
  `$root/../compcert.ini` changed to `/home/degen2/lcc/compcert.ini` and
  removed that copy. All checks in the adjusted driver CLI script and the
  unmodified allocation smoke suite passed.
* Next prove the executable entrypoint split and bound the claims about
  host command success by actual process return observations.

## 2026-12-14 — executable entrypoint

* `LCC.Driver.EntryProof` imports the actual executable module. It deliberately
  stays out of `LCC.lean`, avoiding export of a global `main` to library
  clients and keeping the executable free of this proof dependency.
* `runDriver_success` and `main_success` account for early returns, reporting
  and exception handling. `Pipeline.main_correct` starts with a zero
  exit of `main argv` in Lean's IO model. Except for the explicit backend
  self-test it recovers the actual response-file expansion, configuration
  read and target validation, initial diagnostics setup and option parse.
  It distinguishes help, version and interpreter exits. Other plans give
  a single session with the actual read, translation, compilation, core
  simulation and emission for each requested unit. A link-only or
  preprocessor-only invocation can request no C translations.
* `lake build LCC.Driver.EntryProof LCC` and
  `lake env lean tests/PipelineEntryProof.lean` pass with exactly the
  standard three axioms on each of the three entrypoint declarations.
* The target contract is still per-unit pre-expansion Asm under
  `ExternalCalls`. Host process, filesystem and executable semantics
  remain separate. Next prove the actual host-tool success observations.

## 2026-12-14 — successful host-tool calls and the ordered plan receipt

* Four existing `Driveraux` helpers are now visible to the proof module.
  Their computations are unchanged. `command_exit` recovers the invoked
  command and child handle, argument array and the child wait code.
  Redirected output gives a pipe read and file write carrying the same
  string. Long commands give a successful response-file write and actual
  invocation with the single replacement argument.
* `preprocess_exit`, `assemble_exit`, and `link_exit` rule out a nonzero exit
  on each normal tool return. `ActionsRun.receipt` lifts these facts into
  `PlanReceipt` in action order, alongside explicit artifact resolution,
  frontend and compiler outcomes and final emission. The successful
  non-interpreter case of `main_correct` now includes such a receipt for
  its single session.
* These are observations of Lean IO calls. They leave open response
  interpretation by tools, filesystem persistence, file aliasing, exact
  bytes fetched in another operation, environment behavior and the
  semantics of preprocessing, assembly and linking.
* `lake build LCC.Driver.Driveraux LCC.Driver.RunPlanProof LCC.Driver.ToolProof LCC.Driver.EntryProof LCC lcc`
  passed. Running `lake env lean` on `tests/PipelineProof.lean`,
  `tests/PipelineEntryProof.lean`, and `tests/ProofBoundary.lean` reports
  only standard axioms on all 26 + 3 + 5 declarations.
* Next exercise mixed instrumentation modes and failed tool invocations.
  Other worktrees may also update the CLI. The integration lane owns the
  corresponding adjustment of the entrypoint theorem.

## 2026-12-14 — native regression matrix

`python3 tests/pipeline-modes.py` uses an isolated configuration and tool
wrappers around the real GCC preprocessor, assembler and linker. At both
`-O0` and `-O3 -g`, every combination of `-timings`, pass profiling and
`-dalloctrace` produces byte-identical text for all 13 typed dumps and the
same assembly after removing the command-line banner. The source includes
a reserved-register pragma. Forcing exit status 27 independently at each of
the three external tools produced compiler status 2 and no later tool call.
A long preprocessor argument list exercised the GNU response file and the
resulting linked executable ran successfully. These are native regressions.
The Lean proofs remain general and do not depend on their results.

Next verify the GNU response codec against this driver's lexer. The port and
CompCert both quote an empty argument as an empty string and leave form
feed unescaped, so any general claim of lossless decoding must account for
these two cases.

## 2026-12-14 — GNU text round trip and final verification

* `Responsefile.parseGNU_quoted` proves the GNU scanner consumes the
  writer's escaped characters and separators in order, with sufficient
  fuel for every Unicode input in the stated domain.
  `Driveraux.responseFileContents_gnu` specializes this to the payload
  actually used in `ToolExit`. The command name is intentionally omitted
  from the payload. Empty strings are lost and form feed can split a word
  under the existing CompCert conventions. Both counterexamples are tested.
  No runtime encoding changed. This is the local text codec, before recursive
  expansion or tool-specific interpretation.
* `lake build LCC.Lib.Responsefile LCC.Driver.ToolProof LCC.Driver.EntryProof LCC lcc`
  passed. The three `lake env lean` invocations on
  `tests/PipelineProof.lean`, `tests/PipelineEntryProof.lean` and
  `tests/ProofBoundary.lean` returned 28 + 3 + 5 kernel receipts.
  `Pipeline.timeIO_returns` depends only on `Classical.choice`. Every other
  declaration reports `[propext, Classical.choice, Quot.sound]`.
  `python3 tests/pipeline-modes.py`, `bash tests/timings-smoke.sh` and
  `bash tests/allocation-smoke.sh` passed on this rebuild.
* This lane's `LCCMain` is the original x86-64 baseline. Merge the separate
  target request checks, including new auxiliary exits, in the integration
  worktree and rerun the explicit entrypoint build and receipts there.
  Whole-source semantics, expanded machine code, object validation and
  linked executable behavior require independent language and toolchain
  proofs. The IO theorems are normal-return observations, with no assumption
  that the host maintains file contents or honors the local codec.
