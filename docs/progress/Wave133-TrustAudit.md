Integration note: this audit was produced before the final Wave133 integration rebuild. A final axiom check is recorded separately in the Wave133 integration receipt.

# Wave 133 compiler trust audit

Date: 2026-10-07 (Asia/Singapore)

Audited repository: `/home/degen2/lcc/lean-c-compiler`

Reference sources: `/home/degen2/lcc/driver/Compiler.v` and
`/home/degen2/lcc/driver/Complements.v`

## Verdict

The Lean compiler core has a genuine kernel-checked Csyntax-to-Asm semantic
preservation theorem. Fresh checks of the live theorem sources found no
project-defined axioms or forbidden proof escapes in the dependency closure
reported by Lean. The three principal theorems each depend on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

This is the project's accepted standard Lean axiom footprint. There is no
`sorryAx`, `native_decide`, `bv_decide`, custom `axiom`, `opaque` proof
constant, `unsafe` declaration, or `partial def` in the audited proof surface.

This does **not** make the produced executable end-to-end verified. The theorem
ends at the pre-expansion `Asm.program`. The live driver then runs the explicitly
unverified `Asmexpand.expand_program`, renders assembly text, invokes external
preprocessing/assembly/linking tools, and runs on hardware. Parsing/elaboration,
driver planning, filesystem/process behavior, debug/dump I/O, and that
post-theorem path are outside the top preservation statement.

## Fresh axiom results

I streamed each current source file to Lean with an appended `#print axioms`,
so the checks did not merely read a stale object for the declaration being
queried. Results:

```text
'LCC.Compiler.transf_c_program_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'LCC.Compiler.separate_transf_c_program_correct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'LCC.Complements.transf_c_program_preservation' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'LCC.CompilerTrace.transf_c_program_outcome' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

The source checks for `LCC/Driver/Compiler.lean` and
`LCC/Driver/Complements.lean` also elaborated cleanly with
`-DwarningAsError=true`. No full build was run.

The trace check required this source-stream method: at audit time,
`CompilerTrace.lean` was newer than its cached `.olean`. The result above is
from the live source, not that older cache.

## The theorem surface

The monolithic theorem is at `LCC/Driver/Compiler.lean:763`:

```text
Compiler.transf_c_program p = .ok tp ->
BackwardSimulation (Csem.semantics p) (Asm.semantics tp)
```

Its direction and successful-compilation premise agree with CompCert's
`driver/Compiler.v:446`. The executable transformation is the full
Csyntax-to-Asm composition beginning at `LCC/Driver/Compiler.lean:209`.

The separate-compilation theorem at `LCC/Driver/Compiler.lean:777` agrees with
the shape of CompCert's `driver/Compiler.v:466`: pairwise successful unit
compilation plus successful logical source linkage yields an `Asm.program`
whose logical linkage succeeds and whose semantics backward-simulates the
linked C program.

The behavior theorem at `LCC/Driver/Complements.lean:40` agrees with
`driver/Complements.v:31`: every target behavior has a source behavior that
improves it. This permits the usual undefined-behavior refinement. Exact target
behavior membership in the source behavior set additionally needs the source
not-going-wrong premise, made explicit by
`transf_c_program_is_refinement` at `Complements.lean:52`.

The trace adapter's key theorem at `LCC/Driver/CompilerTrace.lean:242` proves
that discarding trace events yields exactly `Compiler.transf_c_program`; this
is not merely an observationally similar pipeline. In addition,
`CompilerTraceIO.writeRunWith` stores `run.outcome` unchanged in its returned
`compiler` field (`LCC/Driver/CompilerTraceIO.lean:160-163`). Dump I/O can still
make the driver fail, but it does not silently replace the compiler result.

## Explicit assumptions and trust boundary

`#print axioms` reports constants used by a proof; it does not list parameters
or typeclass arguments in the theorem type. The clean three-axiom result must
therefore be read together with these explicit assumptions:

1. **External-call semantics and laws.** `ExternalCalls` at
   `LCC/Common/Events.lean:2232` supplies relations for genuinely external
   functions and inline assembly, plus proofs of the full `ExtcallProperties`
   contract. Those proof fields are genuine semantic hypotheses: preservation
   is parametric in any external world satisfying them. The theorem does not
   prove that libc, inline assembly, an OS, or real hardware implements a
   chosen instance.

2. **Strategy decisions.** `Cstrategy.StrategyDecisions` at
   `LCC/Cfrontend/Cstrategy.lean:499` supplies `Decidable` instances for two
   proposition families used by the strategy proof. It does not assert those
   propositions; it supplies decisions. It is nevertheless an explicit
   theorem parameter, normally obtainable classically, and is not shown by
   `#print axioms` as a hypothesis.

3. **Compiler configuration and extraction-style inputs.** The theorem is
   parameterized by `CompilerOptions`, `CompilerPrinters`, and seven executable
   oracle/heuristic interfaces: fresh identifiers, symbol relocation, if
   conversion, branch prediction, inlining, block enumeration, and register
   allocation (`Compiler.lean:763-769`). With the exception of proof-bearing
   external-call semantics, these are `Type`-valued data, not propositions
   smuggled in as axioms. The theorem is quantified over them and requires the
   selected compilation to return `.ok`.

4. **Checked untrusted algorithms.** Register allocation is deliberately an
   untrusted `RegallocOracle`, but `Allocation.transf_function` accepts its
   output only after `check_function` succeeds
   (`LCC/Backend/Allocation.lean:1212-1228`). Linearization likewise validates
   uniqueness and reachable-node coverage of an oracle enumeration before
   accepting it (`LCC/Backend/Linearize.lean:31-71`). These implementations can
   cause failure or performance problems without becoming logical axioms.

5. **Target specialization.** Architecture constants are definitions for
   little-endian x86-64 System V/ELF, including `ptr64 := true` and
   `win64 := false` (`LCC/X86/Archi.lean:31-44,92`). This is a fixed target
   choice, not a proved statement about every x86 ABI.

## Boundary of the live executable

The live path is:

```text
LCCMain.runDriver
  -> Pipeline.runPlan / compileCFile
  -> compile_csyntaxTrace
  -> CompilerTrace.transf_c_program
  -> verified Compiler.transf_c_program outcome
```

The verified portion returns `Asm.program`. At
`LCC/Driver/Pipeline.lean:217-231`, `finish_csyntax` then applies
`Asmexpand.expand_program` and `PrintAsm.renderProgram`. The source itself calls
this expander unverified, and the repository contains no semantic-preservation
theorem connecting its output or printed assembly text to the pre-expansion
`Asm.semantics` used by the compiler theorem.

Other exclusions from the theorem are:

- lexer/preparser/parser/elaboration/C2C correctness and source-text fidelity;
- command-line/configuration/response-file behavior and pass-instance wiring;
- dump/debug rendering and filesystem error behavior;
- the host preprocessor, assembler, linker, C runtime, OS, and processor;
- termination or successful compilation (the theorem is conditional on `.ok`);
- host object-file linking in the separate-compilation case (the theorem uses
  logical `link_list`, not the platform linker);
- correctness of emitted debug metadata;
- performance, including exhaustion/timeouts.

The architecture assembly printer also relies on a driver-maintained atom-name
invariant for names interned during expansion. That table plumbing is outside
the compiler theorem even though it is explicit in `Pipeline.lean`.

## Forbidden-escape audit

A final repository-wide scan of all Lean sources covered these tokens and
declaration forms:

```text
sorry, admit, sorryAx, axiom, opaque, unsafe, partial,
native_decide, bv_decide, Lean.ofReduceBool,
@[extern], @[implemented_by], implemented_by
```

No forbidden code occurrence was found. The 31 token matches were all prose in
comments: parser-validator comments saying that `native_decide` is not used,
two Menhir comments describing the ban, and a Mergesort comment describing the
absence of `sorry`/`axiom`. The broad declaration scan had one false positive,
the English phrase “partial evaluation” inside a block comment in
`LCC/Lib/Maps.lean:620`. The code-generation override scan was empty.

`LCC/Lib/Axioms.lean` is not an axiom backdoor: its CompCert compatibility
names are ordinary proved theorems using function extensionality and proof
irrelevance.

## Concurrency and validation caveat

This was a read-only audit during an active 20-worker wave. The final observed
HEAD was `c1d0bdc`, and the working tree contained concurrent changes in files
including `CompilerTrace.lean`, `Pipeline.lean`, and `Regalloc.lean`. I did not
modify or revert them. The final escape scan was rerun after those changes were
visible, and the trace axiom query used the current source. The stable top
theorem files `Compiler.lean` and `Complements.lean` were unchanged.

Because no aggregate build was authorized or run, this report makes no claim
that the entire concurrent Wave 133 working tree builds. It establishes the
live top-theorem statements, their current kernel axiom footprint, the absence
of forbidden proof escapes at scan time, and the formal/runtime boundary
described above.

## Commands used (non-building or focused elaboration only)

```text
lake env lean -DwarningAsError=true LCC/Driver/Compiler.lean
lake env lean -DwarningAsError=true LCC/Driver/Complements.lean
sed '$a #print axioms ...' <live-source> | lake env lean --stdin
rg ... LCC LCC.lean LCCMain.lean ClightgenMain.lean
```

No repository file was edited, no commit was created, and no full build was
run.

