## Verdict

The executable’s compiler core does use the verified pipeline, but the executable as a whole is not end-to-end verified.

The current source path is:

`LCCMain.runDriver` → `Pipeline.runPlan` → `compileCFile` → `compile_csyntaxTrace` → `CompilerTrace.transf_c_program`.

- [LCCMain.lean:107](/home/degen2/lcc/lean-c-compiler/LCCMain.lean:107)
- [Pipeline.lean:446](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Pipeline.lean:446)
- [Pipeline.lean:191](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Pipeline.lean:191)

`CompilerTrace.transf_c_program_outcome` proves that discarding the trace produces exactly `Compiler.transf_c_program`, not merely a similar pipeline:

- [CompilerTrace.lean:242](/home/degen2/lcc/lean-c-compiler/LCC/Driver/CompilerTrace.lean:242)

`CompilerTraceIO.writeRun` returns `run.outcome` unchanged alongside the dump result:

- [CompilerTraceIO.lean:150](/home/degen2/lcc/lean-c-compiler/LCC/Driver/CompilerTraceIO.lean:150)

The verified compiler itself is the full Csyntax-to-Asm pass composition at [Compiler.lean:148](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Compiler.lean:148), with its successful-compilation theorem at [Compiler.lean:761](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Compiler.lean:761).

## Axiom and escape audit

I ran, through `lean --stdin` without creating a file:

```text
#print axioms LCC.Compiler.transf_c_program_correct
#print axioms LCC.Compiler.separate_transf_c_program_correct
#print axioms LCC.Complements.transf_c_program_preservation
```

All three returned exactly:

```text
[propext, Classical.choice, Quot.sound]
```

I also checked `LCC.CompilerTrace.transf_c_program_outcome`; it has the same axiom set.

A focused declaration scan found no `sorry`, `admit`, custom `axiom`, `unsafe`, `partial def`, `native_decide`, `bv_decide`, or opaque execution hook in the audited compiler, trace, trace-IO, pipeline, complements, main, or current Regalloc sources. Broader non-validator matches were comments only. `LCC/Lib/Axioms.lean` likewise defines compatibility names as theorems, not axioms.

Regalloc’s formerly partial parallel-move recursion is now a total fuel-bounded task interpreter at [Regalloc.lean:1157](/home/degen2/lcc/lean-c-compiler/LCC/Backend/Regalloc.lean:1157). There is no proof that its fuel cannot expire, but this is an executable oracle rather than a proof premise, and every successful allocation is checked by `Allocation.check_function` before acceptance at [Allocation.lean:1220](/home/degen2/lcc/lean-c-compiler/LCC/Backend/Allocation.lean:1220).

## Assumptions versus executable oracles

No `Oracles.lean` exists; the only oracle-named file is the progress inventory. The actual declarations are distributed across `SimplExpr`, `SelectOp`, `Selection`, `RTLgen`, `Inlining`, `Linearize`, and `Allocation`.

Those compiler-oracle classes contain executable functions/data, not assumed propositions. For example:

- `FreshIdentOracle`: [SimplExpr.lean:58](/home/degen2/lcc/lean-c-compiler/LCC/Cfrontend/SimplExpr.lean:58)
- `InliningOracle`: [Inlining.lean:28](/home/degen2/lcc/lean-c-compiler/LCC/Backend/Inlining.lean:28)
- `RegallocOracle`: [Allocation.lean:1214](/home/degen2/lcc/lean-c-compiler/LCC/Backend/Allocation.lean:1214)

The pipeline supplies the per-unit atom, relocation, if-conversion, and inlining implementations at [Pipeline.lean:191](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Pipeline.lean:191); branch layout, enumeration, and allocation come from imported executable implementations. The correctness theorem is polymorphic over these choices, so their heuristic correctness is not postulated.

There are two genuine proof-side interfaces:

- `ExternalCalls` supplies external-call relations plus proofs of `ExtcallProperties`: [Events.lean:2232](/home/degen2/lcc/lean-c-compiler/LCC/Common/Events.lean:2232).
- `Cstrategy.StrategyDecisions` supplies decision procedures for two propositions, not proofs that those propositions hold: [Cstrategy.lean:499](/home/degen2/lcc/lean-c-compiler/LCC/Cfrontend/Cstrategy.lean:499).

These are explicit theorem parameters. `#print axioms` does not list hypotheses or typeclass arguments, so its clean result should not be read as making the theorem unconditional.

## Outside the guarantee

The proof ends at the pre-expansion `Asm.program`.

- `finish_csyntax` subsequently applies unverified `Asmexpand.expand_program` and `PrintAsm.renderProgram`: [Pipeline.lean:207](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Pipeline.lean:207). I found no semantic-preservation theorem for the expander or assembly serializer.
- Preprocessing, parsing/elaboration/C2C integration, diagnostics, command planning, filesystem behavior, response files, and configuration handling are driver/front-end glue. The frontend adapter labels itself unverified at [FrontendHook.lean:1](/home/degen2/lcc/lean-c-compiler/LCC/Driver/FrontendHook.lean:1).
- The configured external preprocessor, assembler, linker, runtime library, and actual hardware are not connected to `Csem`/`Asm.semantics` by this theorem.
- Correctness is conditional on compilation returning `.ok`; it proves neither compiler completeness nor successful termination of all runtime glue.
- The result is backward simulation. Exact target/source behavior equality requires the source not to go wrong, as made explicit by [Complements.lean:49](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Complements.lean:49).
- Separate compilation assumes successful logical `link_list` linkage and proves existence of a logically linked `Asm.program`: [Compiler.lean:774](/home/degen2/lcc/lean-c-compiler/LCC/Driver/Compiler.lean:774). It does not verify the host object-file linker or the executable’s per-file atom/string boundary.
- `Asmexpandaux.Table.toOracle` maps every unknown string to the same next atom. Pipeline currently relies on exactly one undeclared expander name, `__compcert_va_saveregs`, and separately extends the printer table. That invariant is outside the compiler theorem.
- Backend typed dumps are now wired in the live source, but dump IO can add compilation failures; `-dalloctrace` remains unsupported. Dump generation does not alter the compiler result.

## Integration-state caveat

Post-audit parent validation: the live integration subsequently passed
`lake build LCC lcc clightgen` (2,119 jobs), strict checks of the executable
entry point and frontend/pipeline adapters, and renewed checks of all three
top-level theorem axiom lists. CLI, backend, dump-write failure, and debug
assembly smoke checks passed against the freshly rebuilt executable. The
snapshot caveat below describes the earlier audit, not that later validation.

The tree was changing during the audit. The live `Pipeline.lean` trace integration is uncommitted and newer than both the cached `Pipeline.olean` and `.lake/build/bin/lcc`. At the final check:

- current `Pipeline.lean`: 2026-10-06 01:58
- cached `Pipeline.olean`: 2026-10-05 08:49
- executable `lcc`: 2026-10-05 08:49
- `FrontendHook.olean`: missing

Therefore I did not claim the current working-tree integration builds or that the existing binary corresponds to it. The older path directly called `Compiler.transf_c_program`, so it also used the verified compiler core, but the current trace/IO wiring remains unverified integration state until its focused and executable builds complete.

No files were edited, no commits were made, no broad build was run, and parser validators were not built or inspected.
