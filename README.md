# LCC — Lean C Compiler

A port of [CompCert](https://compcert.org) — the formally verified C compiler
— from Coq/Rocq to **Lean 4**. The reference CompCert checkout lives one
directory up (`~/lcc`, AbsInt/CompCert master @ `a354849`, CompCert 3.17);
this project ports it file by file, in dependency order, keeping CompCert's
names and structure so the two developments can be compared side by side.

**Start with [`docs/STATE.md`](docs/STATE.md)** — the one-page map: trust
boundary, build/run/test, verification protocol, repository map, known gaps
and history. `PROGRESS.md` is the chronological handover log, `docs/progress/`
holds the per-task receipts, `docs/production-readiness.md` is the acceptance
contract.

**Verified core.** CompCert's top-level correctness theorem

```
transf_c_program p = OK tp →
backward_simulation (Csem.semantics p) (Asm.semantics tp)
```

(`driver/Compiler.v:446`) is restated and proved in Lean as
`LCC.Compiler.transf_c_program_correct` (`LCC/Driver/Compiler.lean:763`),
together with `separate_transf_c_program_correct`,
`LCC.Complements.transf_c_program_preservation` / `_is_refinement` and
`LCC.CompilerTrace.transf_c_program_outcome`, each depending on exactly
`[propext, Classical.choice, Quot.sound]` (`tests/ProofBoundary.lean`).

**Status, 2026-12-29 (round 3, branch `round3/integration`).** The compiler
that is deployed and the five theorems above are as before: their statements
reach nothing that changed since round 2 (`tests/MachOrigin.lean`), and
`tests/run.sh` gives 84 of 84 assembly files byte-identical to `ccomp`.
Beside them there are now optional theorems that go further for the programs
they accept:

- x86-64: from the unchanged text of a C file, read under the system headers,
  to the bytes of the linked image. 54 of the 84 programs of `tests/c` reach
  the bytes of both the `-pie` and the `-no-pie` image with a text that has a
  value, 7 more the expanded Asm, 9 pass every check but have no value under
  the model of the C library, 14 are refused.
- AArch64: a compiler theorem from CompCert C to assembly, and an executable
  file written without assembler and linker. 71 of the 84 programs get a file
  from their text, compiled together with a small C library of the project;
  67 of the files run as the gcc build and none differs.
- 32-bit ARM: a static executable with a theorem that starts at CompCert C
  (the front end before it is not verified for ARM). 72 of the 84 programs
  pass on an emulator against a clang build, 9 are refused.

Read [the audit](docs/progress/Round3-audit.md) before quoting any of these:
it states each theorem in plain words with its premises and a verdict. The
x86-64 theorem to the image holds with caveats and would be overstated as a
statement about the whole process: the C library is a model, code that runs
before `main` is outside unless it leaves the program's variables alone, and
the checker reads the program's own bytes only.
[The record of the branch](docs/progress/Round3-integration.md) has the
merges, the gates with their numbers, eight fixed defects of LCC that
CompCert does not have, and what is open: lane typed's newest commits are
not merged, and `tools/check-post-parity.sh` has not yet run to its end on the merged
branch.

[Round 2 source checks](docs/progress/Round2-integration.md) cover four
unchanged programs through loaded AMD64 execution, including structured
loops. `LCC.Integration.LoopSource.check_returns` equates the checked
trace and unique source return to every projected machine return under
the supported entry conditions. The [per-file audit](docs/progress/Round2-candidates.tsv)
records the original checker on all 74 default-option programs.
The final proof run passed 160 Lean test and tool files. The full
inventory checked 137,406 declarations in 928 local modules. The
[combined regression results](docs/progress/Round2-integration.md#combined-checks)
include the 84-program differential corpus and all six target families.

**Combined snapshot (2026-12-14).** The [stage-by-stage proof record](docs/progress/PostParity-integration.md)
lists the assumptions and remaining work for each optional source,
interpreter and machine-code check. All 84 normal assembly and execution
comparisons, 84 debug cases, 94 selected upstream cases, 45 interpreter
cases, 168 exports and 12 Coq checks passed at `d3c7cca`. The target
tests included 288 ARM calls, 7,670 AArch64 constants, 29,440 RV32 and
RV64 leaf calls and 768 PowerPC QEMU executions. The production compiler
theorem above retains its original scope.

[Target infrastructure](docs/progress/PostParity-targets.md) models 39 CompCert
configurations, including RV32 and RV64. Only x86-64 Linux has a deployed
compiler and preservation theorem. Run `lcc --list-targets` or
`lcc --target-info riscv32-linux` to inspect the distinction. An explicit
`-target` must name a CompCert target matching the selected configuration.
Use `-conf FILE` for custom configuration filenames.

`LCC.Target.Cminor.execute` runs a Cminor program for any of these targets
with a step budget, stopping at pending external actions. A successful run
proves termination in the corresponding Cminor semantics. On x86-64 Linux,
`semantics_built` proves equality with the existing whole-program semantics.
`executeMemory` also handles allocation, release, memory copies and debug
actions. `executeWith` accepts an external callback. Its correctness theorem
requires every completed call to satisfy the selected external semantics.
`executeEvents` handles annotations and volatile accesses. Its input function
supplies volatile read values, subject to type and symbol checks.
`executeStandard` combines these handlers with the target-specific known
builtin and runtime tables. Other calls still need explicit handling.
`replayProgram` checks a requested trace, including repeated volatile reads
with different answers. For programs limited to standard calls, its success
for some step budget is equivalent to the given terminating behavior.
`compileFor` validates the program target, configuration and optional request.
`execute_compiled` carries a successful `executeStandard` result through a
successful `compileFor` to the same trace and return code in pre-expansion
Asm. This backend remains restricted to x86-64 Linux.
`LCC.Target.Cminorgen` also lowers Csharpminor with a target-width stack
check. `LCC.Target.Cshmgen` lowers Clight after local simplification, using
the selected layout and external signatures. `LCC.Target.SimplLocals`
also accepts Clight before this pass. `LCC.Target.SimplExpr` lowers Csyntax
through both passes and runs the resulting Cminor. Input types and
initializers must already match the selected ABI. The separate
`LCC.Target.Initializers.translate` routine builds scalar and aggregate
initializer data from typed expressions and a checked target layout.
Successful lists occupy exactly the target type's size. Across all four
passes, `lower_globals` proves preservation of symbols, external visibility,
volatility, function signatures and the exact initial memory result on
every target. `lower_entry` checks Cminor entry directly on the original
unit. `LCC.Target.Source` supplies width-correct Csyntax builtins for eager
pointer selection. Full lowering simulations are established at the
deployed target. There, `execute_safe` relates a
successful interpreter run to source C semantics under the usual safety
hypothesis, independently of subsequent code generation. Its guarded
`compileFor` agrees with `Compiler.transf_c_program` on matching requests.

The experimental [ARM32 backend](docs/progress/PostParity-arm.md) translates
ARM Mach programs into pre-expansion assembly and executes internal code with
32-bit pointers, ARM or Thumb2 instructions, either endianness and both EABI
variants. Lean proves a forward simulation in the common LCC framework,
including preservation of safe terminating, diverging and reactive behaviors.
Builtins and external calls require compatible external semantics.
The Linear entry point checks stack slots and lowers them to Mach, with
separate proofs of bounds, labels, stack operations and callee-save execution.
Full Linear-to-Mach simulation remains open. A later pass expands frames,
calls and builtins. Separate execution proofs cover the physical ABI
moves and word-stack frame setup and teardown.
The experimental GNU emitter has passed [cross-assembly and emulation
tests](tests/arm-smoke.sh) for all 32 supported configurations. The
whole-program simulation ends at pre-expansion assembly.
The driver and full compiler theorem still cover x86-64 Linux only.

**Additional x86 targets (2026-12-14).** The production driver still
targets x86-64 Linux. Two [experimental tools](docs/progress/PostParity-x86.md)
compile preprocessed C into assembly. Use input preprocessed for the
intended target.

| Invocation | Targets and scope |
| --- | --- |
| `lake env lean --run tools/X86SysV.lean x86_64-macos unit.i > unit.s` | Ordinary frontend and backend for x86-64 Linux, BSD and macOS. The proof runs from Csyntax through pre-expansion Asm. |
| `lake env lean --run tools/X86Scalar.lean x86_32-linux unit.i > unit.s` | Common scalar subset on those three targets plus IA32 Linux, IA32 BSD and x86-64 Cygwin. |

The scalar adapter accepts public functions with one arithmetic return
expression. It supports selected integer casts and comparisons, split
64-bit arithmetic, bitwise operations, SSE2 precision changes and floating
comparisons including unordered NaNs. It excludes pointers, calls, layout
queries and other syntax that depends on the frontend's LP64 layout.

For IA32 or Win64, put `--checked-main` before the target name to require
an internal `int main(void)`, successful initialization and a supported
unit. The models decode the emitted Asm instruction lists and prove that
the returned integer agrees with a terminating behavior of the shared
Csyntax semantics under source safety. Both models prove exact stack
capacity requirements and preservation of the incoming body frame.
The proofs stop before execution of assembly text or machine bytes.

The [AArch64 backend](docs/progress/Round2-aarch64.md) proves
whole-program forward and backward simulations from Linear through Mach
to unexpanded Asm on both Linux and Apple ABIs. Each successful translation
preserves all observable behaviors of safe sources. The proofs use the
external-call interface, symbol choices and a compatible relocation
model. [Asmgen](docs/progress/PostParity-aarch64.md) supplies the required
return-address relation. Separate compilation commutes with CompCert's
program linker when units share the ABI and symbol choices. An optional
internal Linear evaluator proves the exact integer return of accepted
programs in both semantics. Earlier passes, expansion, printing and driver
support remain open.

The experimental [PowerPC backend](docs/progress/PostParity-powerpc.md)
checks integer mains and scalar companions, with packed section layout,
target Cminor execution and selected instruction encodings.

An additional [ELF validation experiment](docs/progress/PostParity-binary.md)
checks a closed integer subset of expanded Asm against actual AMD64 ELF64
function bytes, initialized integer globals, symbol extents, relocations
and linked branch destinations. It also proves local branch and direct-call
steps. Under explicit memory conditions it proves projected execution of
constant-return main frames and a caller that adds one to a constant-return
leaf’s result. The gate runs separately from the ordinary compiler and
leaves the semantic preservation theorem unchanged.
After building `LCC.X86.Binary.Check`, run
`lake env lean --run tools/CheckBinary.lean file.i file.o program`.
Add `--require-execution` before the paths to require a projected return
theorem for the program.

The [loop trace checker](docs/progress/Round2-expand.md) maps every
executed instruction in an accepted single-function expanded Asm run to
its checked position in both ELF files. It omits labels and CFI from the
byte-PC list. `Binary.LoopRefinement.check` additionally executes a
projection of the linked bytes. Success proves the two executions have
the same full sequence of relative PCs and the same integer result. The
entry contract is inhabited for any caller return address. The occurrence
proof pairs each body step with its expanded instruction and the checked
prefix of the bytes fetched at that point.

A separate [integer loop proof](docs/progress/Round2-binary.md) covers
projected execution of register-only AMD64 leaves with a 16-byte frame
through RET. `LCC.Binary.Loop.evaluate` checks both files and returns
the dynamic instruction offsets and low 32 bits of RAX. For each valid
loaded entry the trace and result are unique, even with fresh values for
undefined arithmetic flags at every step. Run `bash tests/binary-loop.sh`
after building `lcc` and `LCC`.

The optional [x86-64 printer checker](docs/progress/PostParity-printer.md)
proves exact recovery of the expanded program from accepted non-debug Linux
ELF assembly and explicit metadata. The strict version accepted 66/84 corpus
files. With metadata for omitted low-word views it accepted 83/84, rejecting
one omitted ISO inline function. The normal executable's verified boundary
remains pre-expansion Asm.

**Checked source path (2026-12-14).** For a restricted signed-int language,
`LCC.Integration.compile_returns` proves that expanded x86-64 behavior is
exactly the silent return of the source grammar's Cabs evaluation. The
preprocessor relation and LR grammar in this statement have no fuel bound.
The checker can reject an input, including on resource exhaustion.

`CheckedSource.emit`, `verify` and `candidate` preserve the original
constant-frame successes and also check terminating signed-int loops on
x86-64 Linux. For the loop route, the raw-source semantics use inductive
Cabs rules, including fresh local declarations on each loop iteration.
The five C-to-C stages are translation-validated, followed by
direct conversion, compiled assembly and expansion proofs. The loaded
function trace must match the expanded program through RET. Checks use
a budget of 1,024 and may reject on exhaustion. See the
[scope and reproduction notes](docs/progress/Round2-integration.md).

For accepted constant-return main frames, `checkLeaf_returns` proves that
the projected AMD64 result of the linked bytes equals the unique source
result. It checks object bytes, mapped image bytes and assembly readback.
The [integration notes](docs/progress/PostParity-integration.md) describe the
entry conditions and limitations. Try the optional checker on x86-64 Linux.

```sh
lake build LCC
printf 'int main(void) { return 40 + 2; }\n' > main.c
lake env lean --run tools/CheckSource.lean emit main.c > main.s
gcc -c main.s -o main.o
gcc main.o -o main
lake env lean --run tools/CheckSource.lean verify main.c main.o main
```

The last command reads the image without executing it. Use `emit-passes`
in place of `emit` to validate every C-to-C stage and require the direct
C2C source grammar. This setting checks a narrower class of inputs.
For accepted programs the emitted assembly is identical in both modes.
The proof `frontend_from_grammar` derives success of the ordinary frontend
on a direct source subset from the grammar, return observation and checks
through the transformed source, before C2C.

To check a saved
preprocessor transcript, use `candidate main.c main.i main.o main` in place
of `verify main.c main.o main`. This checks token spellings and validates
both parsed trees against the actual transcript's typed tree. The usual
compiler continues to use GCC preprocessing and unchecked expansion. General source
and executable behavior, startup, loader and hardware remain open.
The [source checker audit](docs/progress/Round2-integration.md) diagnoses
the first rejected stage. Lean proves that removing the diagnostic gives
exactly the same result as the original `checkCandidate`.

The default profile without supplied headers validates 31 of 74 compiler
preprocessor transcripts and verifies 4 of 74 default-option programs
through linked bytes. The original constant-frame route verifies 2 of 74. The separate 84-program regression checks assembly
and execution against CompCert, with all necessary headers and options.

To check Cminor execution on all 39 target configurations, run
`lake env lean --run tools/CheckSource.lean interpret-all main.c`.
This uses the same restricted frontend, then lowers and interprets its
Csyntax independently with each target layout. The deployed reference run
is justified by simulation. The checker requires a successful silent return
matching that run on every target. `Interpret.bytes_initialized` also
relates the actual Cminor entry memory to the Csyntax machine-signature
check and preserves global symbols and signatures within each layout.
This uses one fixed frontend. It produces no native code and uses no
target-specific host preprocessors or system headers.

For the experimental SysV x86-64 targets, try
`lake env lean --run tools/CheckSource.lean sysv x86_64-macos main.c > main-macos.s`.
The Linux and BSD names are `x86_64-linux` and `x86_64-bsd`. This mode proves
the source result through the expanded instruction model and identifies the
listing produced by the ordinary preprocessed adapter. It excludes nonempty
register reservations. External assembly and linking are separate steps.

For the experimental IA32 and Win64 instruction models, try
`lake env lean --run tools/CheckSource.lean scalar x86_32-linux main.c > main32.s`.
The other accepted targets are `x86_32-bsd` and `x86_64-cygwin`. This mode checks
a raw source program with a single signed integer return expression.
The proofs include the source grammar, frontend and scalar instruction
semantics under the entry stack conditions. Assembling and running the
listing are separate tests.

For the experimental RV32 and RV64 Linux register models, after the build above use
`lake env lean --run tools/CheckSource.lean riscv riscv32-linux main.c > main32.s`
or substitute `riscv64-linux`. This checks a single `int main(void)` with
an expression over signed integer literals, unary signs, complement,
addition, subtraction, multiplication, bitwise operators and comparisons.
The raw source result is proved through target-specific Cminor execution to
the XLEN-wide return register. Assembly text and linked execution are tested
separately. See the [RISC-V notes](docs/progress/PostParity-riscv.md) for
the wider leaf compiler and its distinct semantic boundaries.

For the PowerPC integer leaf model, use
`lake env lean --run tools/PowerPCSource.lean ppc-linux main.c > main.bin`.
This writes a raw big-endian function body, without a file header, linker
or startup code. `PPC.compileBytes_sound` proves the exact input UTF-8
spelling and the value returned by the output bytes in register 3. The
checked direct grammar and the PowerPC scalar restrictions both apply.
All nine modeled PowerPC configurations are selectable by target name.

Run `tools/check-post-parity.sh` with a PCRE2-enabled ripgrep and
`COMPCERT_ROOT` pointing to the reference checkout. Use `--proofs` to
skip native tests. The separate `tools/check-lcc-axioms.sh` audits every
local module including both executable roots and standalone tests. At the
combined snapshot it checked 131,956 declarations in 858 modules. The only
axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`.

A separate [C2C validator](docs/progress/PostParity-c2c.md) certifies
closed integer programs with local reads, assignments and discarded updates
when its source and target checks succeed. Its Lean theorem characterizes every Csem behavior of the actual converted program.
A direct proof covers an `int main(void)` with signed integer arithmetic,
branches, normalized switches, assignments and discarded updates to
distinct automatic int locals, optionally preceded by external prototypes. It handles Unblock's debug declaration,
the driver's builtin environment and debug replay. It requires a defined
source return and an initially regular atom table, including the driver's
empty one. The closed-expression variant also permits arbitrary initial
atom tables. Both require entry name `main`.
The extended whole-program theorem covers terminating while, do-while
and for loops, including continue, break and return. Its separate typed-C
evaluator requires enough fuel for the source run.
The optional [typed loop checker](docs/progress/Round2-c2c.md)
connects the transformed program in a driver capture to the exact Csem,
pre-expansion Asm and checked expanded Asm behaviors. Its syntax check
through transformation guarantees that the actual frontend succeeds.
A finite typed return and independently checked non-debug expansion
suffice for the behavior theorem. Inductive loop rules characterize
these finite returns independently of the execution budget.
The regular command-line path still runs the unrestricted C2C translator.

## Historical release validation (2026-12-05)

LCC is a **working C compiler for x86-64 Linux** (System V ABI): `lake exe lcc`
preprocesses with `gcc -E`, lexes, runs the kernel-verified LR(1) parser,
elaborates, converts to Csyntax, runs the verified compiler to pre-expansion
Asm, expands pseudo-instructions, prints GNU assembly and calls `as`/`ld`;
`lake exe clightgen` exports Clight/Csyntax as Coq source.

The validated **engineering candidate** is commit `d089794` (2026-12-05,
branch `wave-2026-12-05`): all 11 fail-closed gates of
`tools/validate-release.sh` pass in one clean-commit run, with all 29
regression suites; receipt at
`~/.local/share/lcc/receipts/wave1205-d089794-engineering`
(`docs/STATE.md` §3, `docs/production-readiness.md`). From that receipt:

- the five theorems above at the three standard axioms;
- `bash tests/run.sh`: 84/84 programs match `ccomp` in exit status and
  stdout, and all 84 assemblies are byte-identical to `ccomp -S`;
- upstream CompCert-small-tests regression 94/94 and interpreter-mode
  regression 45/45; 84/84 debug cases; 168 canonical exports with 12 real Coq
  checks; installation, ABI, performance and receipt integrity.

Measured outside the validator at the same commit (`docs/STATE.md` §3): the
upstream benchmarks (test/c, raytracer, compression, spass) compile to
assembly byte-identical to `ccomp` on 101/101 units, at about 3x `ccomp`'s
compile time on spass; 542 of 542 judged Csmith programs (default profile)
pass with byte-identical assembly.

Acceptance covers x86-64 Linux. The production driver still rejects all
other targets. [PowerPC work](docs/progress/PostParity-powerpc.md) includes
target parameters, registers and calling conventions for all nine upstream
configurations, plus a separate guarded compiler from typed Csyntax integer
mains to PowerPC instruction bytes. Its result theorem uses local instruction
semantics. Cminor leaves also support paired long arithmetic, binary
floating-point arithmetic, byte/halfword/word loads and stores, and
e5500 conditional selection. A typed integer main and supported scalar
companion functions can share a verified text section with an offset table.
General code generation for the other targets and verification of the
whole source-to-binary path remain open.
CompCert’s licence applies and public distribution remains unauthorized.

**Trust boundary.** Verified: Csyntax → pre-expansion Asm, under the explicit
`ExternalCalls`, `StrategyDecisions` and nine oracle/option class parameters
(instance binders of the theorem, never discharged by stub instances).
The lexer proofs cover successful source tokenization, a single final EOF,
stable bounds, exact raw UTF-8 decoding, agreement between the ordinary
and located scanners, ordered byte spans and maximal string-run merging
(see `docs/progress/PostParity-lexer.md`).
General verification remains open for host preprocessing, lexer diagnostics,
scope resolution, Elab, C-to-C transformations, C2C, oracle implementations,
expansion, printing, DWARF, interpreter runtime, host tools, the runtime
library and operating-system IO. Register allocation uses a verified
checker. See `docs/STATE.md` §2 and §9 for the original parity boundary
and the linked receipts below for subsequent proofs and restrictions.

The [finite parser proofs](docs/progress/PostParity-parser.md) extend the
verified LR grammar results to both public token-list entry points, including
their exact Cabs results, EOF handling and fuel bounds. The pre-parser
preserves the stream up to identifier classes. Every nonbuiltin typedef
use on unclassified input has an earlier typedef keyword and matching name.
Full C scope correctness remains open. Source-text wrapper proofs recover
the actual lexer, pre-parser and literal-merging runs and the corresponding
LR derivation. The two forbidden source infixes have an exact check.
The automatic LR fuel suffices for every derivable
word by a kernel-checked linear bound on the size of all parse trees. A
separate stack bound excludes automatic LR timeouts on malformed words too.
On terminated streams the diagnostic replay index selects the LR failure’s
actual lookahead token. Given the lexer’s token projection and span bounds,
the located error report uses the corresponding byte range, including all
pieces of a merged string literal or an empty range at EOF. Pre-parser
errors preserve both the position and adjacent tokens up to identifier
tags. The text API's rejection cases include the source filter, lexer,
pre-parser, string merging and genuine LR failures.

**Driver verification** (2026-12-14). The normal, profiled and allocation-traced
paths now inherit the core simulation for their concrete options and oracles.
Normal IO returns also agree on the full typed trace and compiler errors. Successful
non-interpreter plans expose the source read, frontend handoffs and assembly
emission for each requested C translation, plus the observed zero exit of
each scheduled host tool. The semantic guarantee ends at pre-expansion Asm.
The entrypoint theorem
`LCC.Pipeline.main_correct` is built with `lake build LCC.Driver.EntryProof`
separately to avoid re-exporting `main`. The two additional proofs
`LCC.Driver.Integration.Command` and `LCC.Driver.Integration.Clightgen`
check target admission on the real executable entries. The command proof
also recovers per-unit compiler simulations and the certified assembly
emission when either the canonical text or a checked preprocessor
transcript agrees with the actual read.
[Driver proof scope and receipts](docs/progress/PostParity-pipeline.md).

The [x86-64 runtime proofs](docs/progress/PostParity-helpers.md) relate
validated bytes of the three unsigned conversion helpers to SysV external
steps under explicit image and call-site assumptions. They also cover
SysV variadic argument placement, direct caller fixup, the emitted frame
prologue, checked register saves, the direct va_start expansion and mixed
va_arg sequences on one writable stack. C2C emits the expected helper
declarations. The variadic retrieval steps still depend on the external-call
model, and the compiler theorem still ends at pre-expansion Asm.

An optional [x86-64 expansion validator](docs/progress/PostParity-expand.md)
proves backward simulation for accepted closed, silently terminating runs
of `Asmexpand.expand_program` with a balanced stack. A second checker
certifies silent divergence through a finite prefix and a repeating
register-only loop. Either check proves that pre-expansion and expanded
programs have the same unique behavior. The CLI still uses the unchecked
expander. All expanded steps preserve the stack block and its exact
permissions. Separate proofs establish the generated frame layout and
local effects of ordinary SysV frame entry, spills, reloads and return
under explicit stack-space, alignment and saved-address conditions. Label relocation is proved for
a non-variadic subset. The validator also models pure byte-swap and
square-root builtins, nonvolatile memory accesses and inline memcpy.
A four-instruction constant-return main is covered
for every 32-bit result without assuming checker success. The proofs stop
at expanded instruction semantics.

The [C-to-C verification notes](docs/progress/PostParity-transforms.md)
cover exact Cleanup graph reachability, a signed-integer translation validator,
declaration hoisting, local name allocation, structured switch normalization,
packed integer initialization and split-argument loads.
A separate [loop validator](docs/progress/Round2-transforms.md) connects
typed blocks, initializers, while, do and for statements to the post-hoisting
loop evaluator, with a proof for each frontend transformation stage.
The lexical variant also covers block-local declarations on repeated loop
iterations, starting at the typed tree.
The full source-language boundary remains open.

An additional [Elab validation proof](docs/progress/PostParity-elab.md)
checks a fragment of signed-int main functions with lexically scoped
locals, assignments, conditionals, structured switches and returns.
Validated Cabs and typed C trees agree on a partial return observation.
This standalone check is outside the production driver. Direct proofs
cover Elab's scanner and kind selection for unsuffixed signed-int literals,
lexical lookup, automatic declaration groups with scalar initializers,
recursive integer expressions and function bodies with pure computations,
nested blocks, conditionals and returns under a lexical scope relation
and recursion budgets. An executable source-only test recognizes this grammar for
a single `int main(void)` with such a body. With the driver's builtin
table, every accepted file provably elaborates successfully, preserves
diagnostics, passes validation and agrees on the partial return
observation after removal of the implicit function-name array.

The separate [loop validator](docs/progress/Round2-elab.md) covers
structured while, do/while and for loops, including break, continue
and scoped for declarations. It checks the full translation, including
unexecuted branches. Source and typed evaluations then agree at every
fuel budget. An inductive semantics on the original Cabs declarations
characterizes successful observations without a fuel parameter. The
scoped variant supports repeated local declarations by retiring their
stamps on block exit. Both checkers need a successful Elab run and
diagnostic checkpoint to certify an actual result.

**Historical size** (measured 2026-11-03): ~344k lines of Lean (~50k of them generated
parser tables and certificates), ~6,500 `theorem`/`lemma` declarations, one
external dependency (Mathlib v4.32.1, for the Flocq real-number layer only).

The [runtime baseline](docs/progress/PostParity-bench.md) measures a
geometric mean LCC/GCC 11.4.0 `-O3` time ratio of 1.404 over 15 primary
programs with ten paired runs each. See the opt-in
[benchmark instructions](tests/benchmarks/RUNTIME.md). General pipeline
verification remains open. No new optimization pass was added.

## What is where

| Area | Lean modules | CompCert source | Status |
|---|---|---|---|
| `LCC/RISCV/` | [RV32 and RV64](docs/progress/PostParity-riscv.md) | `riscV/*.v` | Experimental integer and hard-float C leaves to assembly, with integer calls proved through XLEN-bit registers and basic FP calls through logical registers |
| `LCC/Lib/` | Coqlib, Maps, Integers, Floats (+`_reals`), IEEE754_extra (+reals/odd), Iteration, Parmov, Mergesort, Positive, Lattice, Ordered, UnionFind, Heaps, Intv/IntvSets, FSetAVLplus, Postorder, Wfsimpl, Axioms (as theorems), BoolEqual, Decidableplus, Zbits | `lib/*.v` | verified |
| | Camlcoq, Commandline, Readconfig, Responsefile, Tokenize, Printlines | `lib/*.ml` | glue |
| `LCC/Common/` | AST, Values, Memdata, Memory (incl. `Memtype.v`), Globalenvs, Events, Smallstep, Behaviors, Linking, Separation, Determinism, Subtyping, Switch, Unityping, Builtins, Errors | `common/*.v` | verified |
| | Sections, Switchaux | `common/*.ml` | glue |
| `LCC/Flocq/`, `LCC/Flocq/Reals/` | computable IEEE-754 kernel (Binary, Bits, Round, FloatConv) and Flocq's real theory over Mathlib (Raux … Round_odd, Relative, Calc*, BSN*) | `flocq/` | verified (`docs/flocq-strategy.md`) |
| `LCC/Backend/` | Cminor, CminorSel, RTL, LTL, Linear, Mach and every pass Selection … Stacking with its `*proof`; Registers, Kildall, Liveness, ValueAnalysis, Allocation | `backend/*.v` | verified |
| | Regalloc, IRC, XTL, Splitting, Inliningaux, Selectionaux, RTLgenaux, Linearizeaux, Asmexpandaux, Print{AST,RTL,LTL,Mach,XTL,Cminor,Asm,Asmaux}, AisAnnot, Fileinfo, Machregsnames, Json/JsonAST | `backend/*.ml` | glue (oracles: `docs/progress/Backend-oracles.md`) |
| `LCC/X86/` | Archi, Op, Asm, Asmgen (+proof, incl. `Asmgenproof0`), SelectOp/SelectLong/SelectDiv/SplitLong/CombineOp (+proofs), ConstpropOp, NeedOp, ValueAOp, Machregs, Conventions1, Stacklayout, Builtins1 | `x86/*.v`, `x86_64/Archi.v` | verified |
| | Asmexpand, TargetPrinter, PrintOp, CBuiltins, Machregsaux, AsmToJSON (stub, as upstream) | `x86/*.ml` | glue |
| `LCC/Cfrontend/` | Ctypes, Cop, Csyntax, Csem, Cstrategy, Cexec, Ctyping, Initializers (+proof), Clight, ClightBigstep, Csharpminor, SimplExpr/SimplLocals/Cshmgen/Cminorgen (+spec/proof) | `cfrontend/*.v` | verified |
| | C2C, CPragmas, Atoms, PrintCsyntax, PrintClight | `cfrontend/*.ml` | glue |
| `LCC/MenhirLib/` | Alphabet, Grammar, Automaton, Validator_safe/complete (+`_split`), Interpreter (+correct/complete), Main | `MenhirLib/*.v` | verified |
| `LCC/Cparser/Preprocess/` | [Checked preprocessing](docs/progress/PostParity-preprocess.md) | ASCII C11 subset with soundness and sufficient-fuel completeness, candidate validation and FrontendHook adapters | separate checked path |
| `LCC/Cparser/` | Cabs, `Parser_*` (86 modules generated by `tools/translate_parser.py`, kernel-validated) | `cparser/Cabs.v`, `Parser.v` | verified |
| | LexerProof | `cparser/Lexer.mll` | successful source lexing and string merging |
| | Lexer, Preparser, Parse, Elab, Cutil, Ceval, Env, Diagnostics, Machine, C, Cabshelper, ErrorReports, PreParserMessages, DeLexer, GCC, ExtendedAsm, Cprint, Unblock, SwitchNorm, PackedStructs, StructPassing, Rename, Cleanup, Cflow, Checks, Transform | `cparser/*.ml{,l,y}` | glue |
| `LCC/Driver/` | Compiler, Complements, CompilerTrace, Compopts | `driver/*.v` | verified (the top theorems) |
| | Clflags, Driver, CommonOptions, Configuration, Frontend, Assembler, Linker, Driveraux, DebugInit, Interp, InterpRuntime, Pipeline, PipelineTest, FrontendHook, CompilerProfile, Timing, Version | `driver/*.ml` | glue |
| `LCC/Debug/` | Debug, DebugInformation (+Adapter), DebugTypes, DwarfTypes, DwarfUtil, Dwarfgen, DwarfPrinter, PrintAsmAdapter, DebugToAsm, Runtime | `debug/*.ml` | glue |
| `LCC/Export/` | Ctypesdefs, Csyntaxdefs, Clightdefs; ExportBase/Ctypes/Csyntax/Clight, Clightnorm, ExportDriver, Runtime | `export/*.v`, `export/*.ml` | `.v` verified; `.ml` glue |
| `LCCMain.lean`, `ClightgenMain.lean` | the `lcc` and `clightgen` executables | `driver/Driver.ml`, `export/Clightgen.ml` | glue |

### Coverage: CompCert `.v` files with no same-named Lean module

| `.v` | where it went |
|---|---|
| `common/Memtype.v` | merged into `LCC/Common/Memory.lean` |
| `backend/Asmgenproof0.v` | merged into `LCC/X86/Asmgenproof.lean` |
| `x86_64/Archi.v` | `LCC/X86/Archi.lean` (split out of `AST.lean` on 2026-09-05) |
| `x86/extractionMachdep.v`, `flocq/Core/Core.v` | extraction directives / re-export only — nothing to port |
| `flocq/Core/FIX.v`, `FLX.v` | inside `LCC/Flocq/Reals/FLT.lean` |
| `flocq/Core/FTZ.v`, `Calc/Plus.v`, `Prop/{Div_sqrt,Mult,Plus}_error.v`, `Double_rounding.v` | unused by CompCert and by the Flocq files it uses — not ported |
| `flocq/Calc/Div.v`, `Sqrt.v` | `LCC/Flocq/Reals/CalcDiv.lean`, `CalcSqrt.lean` |
| `flocq/IEEE754/BinarySingleNaN.v` | `LCC/Flocq/Reals/BSN*.lean` (the computable kernel is `LCC/Flocq/Binary.lean` + `Round.lean`) |
| `flocq/Prop/Sterbenz.v` | its one use (`ZofB_minus`) has a private `sterbenz_aux` in `IEEE754_extra_reals2.lean` — not ported as a file |

## Building

```sh
bash tools/build.sh          # release wrapper (parser leaves serially, then LCC lcc clightgen); or:
lake build                   # the library root (all proofs; imports Mathlib) — 1,888 jobs today
lake build lcc clightgen     # the executables (Mathlib-free closure)
```

The wrapper checks the large generated parser-validator proofs one module at
a time before building `LCC`, `lcc`, and `clightgen`. Ordinary unrestricted
parallel rebuilding of those proofs can exhaust memory: individual retained
checks have reached about 22 GiB resident memory, before host overhead. The
wrapper defaults to two Lean threads and a 40 GiB per-process virtual-memory
cap; that cap is not a total host-memory guarantee. See `tools/build.sh --help`
for overrides and `docs/STATE.md` §4 for the two build rules (never rebuild
the parser closure with default parallelism; keep the executables' closure
Mathlib-free). The pinned toolchain is in `lean-toolchain`. Scheduling and
resource bounds do not replace proof checking.

One external dependency: **Mathlib** (tag `v4.32.1`, matching the pinned
toolchain), allowed by user decision on 2026-08-23 after the flocq-reals work
genuinely needed a real-number layer. Ground rules: Mathlib supplies the ℝ
substrate (analysis, ordered fields, `Int.log`) for `LCC/Flocq/Reals/`; its
own floating-point theory (`Mathlib.Data.FP.Basic`) stays unused (see
`docs/flocq-strategy.md` §2.1); existing modules do not retroactively grow
Mathlib imports without need — `by_contra`/`push_neg`-style conveniences are
not a reason — and nothing in the executables' import closure may import it.

## Running and testing

```sh
lcc -S file.c                                          # assembly (preprocess, parse, verified compile, print)
lcc file.c -o prog -L/home/degen2/lcc/runtime          # link against libcompcert.a
lcc -interp -quiet -interp-fuel 10000 -interp-string-limit 4096 file.c   # reference interpreter
bash tests/run.sh                                      # 84-program differential corpus vs ccomp
bash tools/check-proof-boundary.sh                     # escape scan + the five #print axioms receipts
UPSTREAM_TEST_DIR=... bash tests/upstream-regression.sh  # the 94 pinned upstream cases
tools/validate-release.sh                              # every acceptance gate, fail-closed, writes a receipt
```

`docs/STATE.md` §5–§7 describe the option families, all 29 test scripts and
the verification protocol.

### Opt-in checked preprocessing

After `lake build LCC`, run the C11 subset with ASCII tokens on a local
source file. Supply included files explicitly. Add `--candidate FILE.i` to
check external token spellings before emitting canonical output.

```sh
lake env lean --run tools/check-preprocess.lean -D__COMPCERT__ \
  --quote constants.h tests/preprocess/constants.h tests/preprocess/check.c
bash tests/preprocess-checked.sh
lake env lean --run tests/PreprocessCorpus.lean --frontend  # set CCOMP_INCLUDE if runtime/include is elsewhere
```

The [proof notes](docs/progress/PostParity-preprocess.md) detail supported
directives, explicit header fixtures and rejected cases. The validator
checks all 84 corpus outputs from GCC with those test headers. The
standard `lcc` driver still uses GCC.

## Resolved design questions (history in `docs/` and `PROGRESS.md`)

- **Floating point**: computable kernel first, then Flocq's real theory over
  Mathlib (`docs/flocq-strategy.md`, `docs/progress/Flocq-*.md`).
- **Parser**: MenhirLib ported in full; the generated automaton is validated
  by kernel reduction, one certificate per validator conjunct or state-range
  chunk (`docs/progress/Parser-translation.md`).
- **OCaml glue**: ported to Lean rather than extracted (Phase 2, 2026-09-06),
  with explicit state instead of OCaml globals; the executables stop at the
  same trust boundary CompCert's do (`docs/progress/Pipeline.md`,
  `Frontend-e2e.md`).
- **License**: CompCert is dual-licensed (INRIA non-commercial / AbsInt
  commercial); most of `lib/` and `common/` carry LGPL/dual headers — resolve
  before any public release (`tools/package.sh` requires
  `--accept-compcert-license`).

## Conventions

- One Lean module per CompCert `.v`/`.ml` file, same name where possible;
  every def/theorem carries a doc comment naming its Coq or OCaml counterpart.
- CompCert's tactic proofs are re-proved with Lean tactics (`omega`, `simp`,
  `grind`, `decide`, `fun_induction`) — proof *scripts* are not translated
  mechanically, only statements are.
- `sorry`, custom axioms, `native_decide` and `bv_decide` are forbidden
  everywhere; glue may use `partial def`, because it stays outside the proof
  closure that `tools/check-proof-boundary.sh` enforces.
- Glue files say "Port of `<X>.ml` (OCaml, unverified in CompCert too)";
  mutable OCaml state becomes explicit `StateM`/`Except` state.
