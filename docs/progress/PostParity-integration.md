# Post-parity integration

## 2026-12-14 · Final target integration

The tested revision is `d3c7cca`. It retains `45bb958` as an ancestor.
The three merges below include the remaining nine commits from the first
round. All 18 contributing branch tips were ancestors of the tested
revision. The other 15 branch tips are unchanged from the earlier receipt.

| Branch | Earlier tip | Tested tip | Merge |
|---|---|---|---|
| Shared targets | `db3e42b` | `3003275` | `b1c6286` |
| ARM | `a751c2a` | `b837c17` | `493f48a` |
| AArch64 | `1a052cc` | `6a95b33` | `3f56dc8` |

### Proof boundaries after the merges

**AArch64.** The principal results
`LCC.AArch64.Asmgen.transf_program_correct` and `transf_program_backward`
prove whole-program forward and backward simulation from Mach to
unexpanded Asm on Linux AAPCS64 and Apple. Successful translation
`transf_program syms p = .ok tp` suffices. The coverage proof handles
all Mach instructions including `Mcond`, comparisons and conditional
selection. Translation can still fail. For example, it rejects
`Omakelong` and `Ohighlong`. The older syntax predicates now follow
from successful translation and impose no additional premise.

These results use the external-call interface, symbol-placement choices,
a relocation model whose high and low parts add to the symbol address,
and the Mach return-address relation derived from translated suffixes.
`return_address_exists` supplies the static offset witness at every
call site. For a successfully translated function it corresponds to
the actual prefix length. The relation imposes no constraint if function
translation fails. Earlier passes including Stacking, expansion, rendering,
binary execution and production driver integration remain open.
See the [AArch64 proof record](PostParity-aarch64.md).

**ARM.** The Linear entry point checks stack slots and emits Mach.
The added proofs cover bounds, labels, callee saves, overlapping slots
and local Linear-to-Mach steps for stack reads and writes on matching
frames. A full simulation still needs memory injections for shifted stack
data and pointers, frame entry and exit and preservation across calls.
The existing ARM Mach-to-unexpanded-Asm simulation has a different
starting point. See the [ARM results](PostParity-arm.md).

**Shared targets.** The checked layout determines initializer size,
pointer width and offsets. The deployed layout also has an initializer
byte-agreement theorem. `Target.SimplExpr.lower_globals` gives exact
global agreement through four passes on any target, and `lower_entry`
identifies Cminor entry memory from the original Csyntax program.
`Interpret.bytes_initialized` connects the actual checked source input
to that agreement, a successful initial state and a silent Cminor result
on every one of the 39 configurations. This relates memories within each
target. Source preprocessing and elaboration still use one fixed frontend.
Csem-level type checks, target-specific source environments and full
non-deployed simulations remain separate work.
See the [shared target record](PostParity-targets.md).

The deployed compiler still targets x86-64 Linux. Its production theorem
covers Csyntax through pre-expansion Asm under the existing assumptions.
The optional source, expansion and linked execution results retain the
restrictions in the stage matrix below. No optimization was added while
those obligations remain outstanding.

### Proof audit

The combined run built the 492 changed library modules, entry proofs
and executables in 2,714 jobs. It passed the original 157-module closure,
five-theorem check, scanner self-test and 503 additional source checks.
The changed-module and parser audit inspected 53,690 declarations and the
two executable audits inspected 55 and 39. All 126 Lean test and tool
files passed. The AArch64 test includes 120 guards and 90 axiom queries,
including the two simulations and `return_address_exists`. ARM includes
148 guards and 123 queries. The target initializer, constant and global
agreement files test all 39 target descriptions.

A second run explicitly requested all 858 local library, test and
executable modules and passed all 2,368 build jobs. The same set of
sources passed the scanner. The whole-module dependency audit found
only `propext`, `Classical.choice` and `Quot.sound` or subsets.
It includes private and generated declarations.

| Group | Modules | Declarations | Theorem declarations |
|---|---:|---:|---:|
| Library | 850 | 131,673 | 66,475 |
| Standalone and test | 3 | 189 | 22 |
| Compiler entry | 3 | 55 | 23 |
| Exporter entry | 2 | 39 | 7 |
| Total | 858 | 131,956 | 66,527 |

For the normal checks use the [reproduction commands](#reproducing-the-combined-checks)
below. Make both QEMU executables available on PATH for PowerPC. To repeat
the additional explicit build and scan in a clean checkout, run this Bash
block with the same ripgrep setup and use the shared host wrapper on both
build commands when applicable.

```bash
mapfile -d '' -t files < <(git ls-files -z LCC.lean LCCMain.lean ClightgenMain.lean 'LCC/*.lean')
modules=()
for file in "${files[@]}"; do
  mod=${file%.lean}
  modules+=("${mod//\//.}")
done
lake build "${modules[@]}"
bash tools/check-proof-boundary.sh --extra-sources "${files[@]}"
```

### Native and target regressions

The complete `tools/check-post-parity.sh` run exited successfully with
both QEMU executables available. The 84 normal programs matched CompCert
assembly, status and stdout
exactly. The 84 debug cases passed with independent metadata checks.
The pinned upstream regression passed all 94 selected cases and the
interpreter passed all 45. The exporter produced 168 canonical files
and passed 12 Coq typechecks. The longer expansion run accepted
`08_recursion` in addition to the 19 ordinary cases and rejected both
unsupported examples. These are regression results. The historical
release-validation receipt remains at its original revision.

The binary corpus again accepted 19 of 74 structural candidates and
five projected executions. The source checker accepted 31 transcripts
without supplied headers and proved two linked-main results. With the
explicit fixture headers the preprocessing and frontend suites each
accepted all 84 candidates. Strict assembly readback accepted 66 of 84
and low-word metadata allowed 83 of 84. The omitted ISO inline function
remained unsupported. The checked source example returned 42 at
all 39 Cminor layouts. All 16 instrumentation combinations, 3 forced
tool failures and the response-file link passed. The runtime checks
accepted 16 helper images, rejected 20 damaged copies and passed all
32 execution checks.

ARM ran nine calls on each of 32 linked ARM and Thumb variants, 288
calls in total. The Linux and Darwin encoders agreed on 7,670 AArch64
integer constants. The RV32 and RV64 suites passed 29,440 leaf calls,
four checked mains and eight rejections. Four additional raw C listings
returned −42 in agreement with Clang. All six x86 formats assembled.
IA32, SysV and Win64 agreed with GCC on 2,048 scalar input vectors.

The PowerPC suite passed all **768 QEMU executions** and **714 Unicorn
executions**. QEMU ran 256 vectors each on PPC32, PPC64-970 and e5500.
That includes the 84 native long cases that Unicorn could not run.
The counts cover the suite once. A separate raw source-byte test passed
27 emulations across all nine configurations and four rejection cases.
The 64-bit Linux harness selects the
processor model. Its test functions still use CompCert's high/low integer
pairs. This does not validate a general PPC64 ELF ABI.

For this rerun, `gpgv` checked the local Jammy updates InRelease file
against the installed Ubuntu archive keyring. The signing fingerprint
was `F6ECB3762474EDA9D21B7022871920D1991BC93C`. The uncompressed
universe/amd64 Packages index matched SHA256
`97130e38158669b2b71f159dbf25e70cba237733f24aedb939eed4e7a525db3d`.
The Ubuntu `qemu-user` package version `1:6.2+dfsg-2ubuntu6.32` matched
the indexed SHA256
`8d9c717bfc6e3151e6e12a8ecfd838d2876fd7bd43a2a74d5382e48508c70972`.
Only `qemu-ppc` and `qemu-ppc64` were extracted, under an ignored
worktree directory, and made visible on the test process PATH.
The temporary package and binaries were removed after the tests.
No system packages were installed.

## 2026-12-14 · First combined proof boundary at 45bb958

The combined library and executables at `697efd1` include the following
18 snapshots. The earlier sections below are historical receipts. The
combined test command includes the added ARM cross-assembly and execution
test. The subsequent shell changes also let the two upstream regression
suites locate a reference checkout outside the parent directory.

```text
aarch64 1a052cc
arm a751c2a
bench 7b2f290
binary f87e59d
c2c e5c0a74
elab c9a6ddb
expand da6b153
helpers d6ed5fc
lexer 6671eac
parser 8d78074
pipeline 4a53c08
powerpc 332abc1
preprocess 1f2fdca
printer 00f1582
riscv 79ccec1
targets db3e42b
transforms b6e0c7b
x86 3177585
```

**What the executable proofs establish.** The production correctness
theorem still starts with Csyntax and ends at pre-expansion Asm on x86-64
Linux. Optional validators connect longer paths for smaller languages.
In particular, `checkCandidate_sound` connects raw source and a saved
preprocessor transcript to the semantics of a projected linked main.
Acceptance requires the restricted grammar, every intervening validation
and a supported constant-return frame. The result is the source
observation in EAX, for a compatible entry stack and loaded bytes.
`ByteExecution.runs` constructs such a state for every 64-bit return
address. The six AMD64 instructions do not model process startup.

| Stage | Checked result at this snapshot | Remaining work |
|---|---|---|
| Source bytes and preprocessing | Canonical UTF-8, deterministic preprocessing for the supported directives, macros and supplied headers, agreement with accepted external transcripts | Host header search, dynamic builtins, all macro forms, general expressions and location preservation |
| Lexer and parser | Exact successful token streams, EOF, merged literals, byte spans, typedef provenance, LR grammar and automatic fuel, parser failure indices | General lexical completeness, lexer error correctness and full C scope rules |
| Elaboration | `direct_run` derives successful elaboration of bounded pure integer mains. Separate direct declaration-group proofs and a wider validator cover scoped locals and updates. | Integrate declaration groups into the direct file grammar and cover general types, memory and calls |
| Typed rewrites | Cleanup reachability and idempotence, per-pass validation across Unblock, SwitchNorm, PackedStructs, StructPassing and Rename on signed-int observations | Full memory effects, control flow, aggregate layouts and ABI preservation |
| C2C | Actual conversion of the direct integer grammar, local assignments, switches and a separate finite-loop program theorem. `frontend_from_grammar` derives real frontend success for the direct file grammar with pre-conversion checks. | Connect loops through source typing and transforms, then calls, pointers and arbitrary programs |
| Driver and core | Target admission, actual plan and file transitions, profiled and traced compilation, backward simulation from Csem through pre-expansion Asm. `main_checked` identifies certified emissions under transcript and checker premises. | Full external and oracle implementations, persistence of writes, host tool behavior and interpreter runtime |
| x86-64 expansion | Checked silent termination or periodic divergence, plus local frame, stack, spill, copy and builtin results. Source integration uses the terminating validator. | General stack and pointer agreement, external interactions, unsupported instructions, unrestricted divergence and debug |
| Printing and binary | Accepted non-debug Linux assembly is recoverable with metadata. ELF checks cover selected bytes, symbols, mappings and relocations. Two restricted frame families have projected machine proofs. | Omitted inline bodies, DWARF, general assembler, linker, loader, machine and OS semantics |
| SysV helpers | Three conversion helpers, argument placement, variadic saves and retrieval under stated image and external assumptions | Loaded-image correspondence, shared stack model, lawful external semantics and remaining runtime library |
| Shared targets | `Interpret.bytes_sound` relates one checked C frontend to a common Cminor result on all 39 configurations. The deployed run uses simulation and the others use per-program execution checks. | Per-target source environments, program-wide lowering simulations beyond x86-64 Linux and general machine code generation |

### Target coverage at 45bb958

| Model | Experimental scope beyond the shared interpreter |
|---|---|
| x86 | Ordinary preprocessed SysV x86-64 Linux, BSD and macOS adapters. IA32 Linux, BSD and Win64 scalar leaves. Only x86-64 Linux is deployed. |
| RV32 and RV64 | Checked raw integer expression mains through XLEN registers. Wider Cminor leaf and hard-float proofs, split longs and separate integer encoding checks. General memory, control flow and backend lowering remain open. |
| PowerPC | Nine target configurations. `PPC.compileBytes_sound` connects raw UTF-8 integer mains to the exact emitted function bytes, register 3 and preservation outside scratch registers. Other leaf families and packed sections have separate proofs. |
| ARM | ARM-specific Mach through pre-expansion Asm with a simulation for successful lowering. Additional frame, argument, expansion and printing facts. The 32 emulation variants include ARM and Thumb mode choices across the 20 ARM target descriptions. |
| AArch64 | Mach instruction-sequence simulations including calls, stack arguments, shifts, bit fields, logical immediates and rounded division. The later `6a95b33` snapshot above discharges the earlier condition and coverage restrictions. Earlier passes, expansion, printer and driver remain open. |

The [runtime measurements](PostParity-bench.md) describe the baseline
compiler. Across 15 primary programs the paired median CPU time ratios
had geometric mean 1.404 relative to GCC 11.4.0 `-O3`. The integration checks
did not repeat the timed runs. General pipeline verification is incomplete, so no
new optimization pass was added. The next source integration step is to
thread scoped declarations and finite loop observations through the
whole-file grammar and the typed rewrites before reusing the direct
loop conversion theorem.

### Reproducing the combined checks

Use the pinned Lean toolchain, a PCRE2 build of ripgrep, the reference
compiler with its runtime and test submodule, GCC, Clang, LLD 19, Python
with Unicorn 2 and pyelftools, and the other utilities named in the
individual test scripts. On the shared host prefix both `tools/` commands with
`../lean-job`. The remaining scripts use the built executables. Use a
writable location for their temporary artifacts.

```sh
export COMPCERT_ROOT=/path/to/compcert
export CCOMP="$COMPCERT_ROOT/ccomp" RUNTIME="$COMPCERT_ROOT/runtime"
export COMPCERT_CONFIG="$COMPCERT_ROOT/compcert.ini"
bash tools/check-post-parity.sh
bash tools/check-lcc-axioms.sh
bash tests/upstream-regression.sh
bash tests/interpreter-regression.sh
bash tests/debug-corpus.sh
bash tests/export-corpus.sh
bash tests/export-smoke.sh
bash tests/debug-info-smoke.sh
```

### Lean and compatibility checks

The combined build explicitly requested 472 changed library modules, the
three separate proof modules, both executable roots and binaries. All
2,694 build jobs completed. The original 157-module and five-theorem
checks, scanner self-test and the 483 additional source paths passed.
The changed-module and parser audit checked 52,036 declarations, plus
55 compiler and 39 exporter declarations. All 123 Lean test and tool
files passed.

The separate `tools/check-lcc-axioms.sh` inventories tracked and untracked
local Lean modules. Initially requesting every module through the single
library root exposed three modules outside its import closure. They are
the executable's hand-built test program, the plan utility and the Flocq
tests. The script now builds and imports them separately. Attempting to
audit `LCC.Driver.PipelineTest` through the library alone still fails as
expected. Each executable has its own `main`, so the two are audited
in separate Lean processes as well.

| Checked group | Modules | Declarations | Theorem declarations |
|---|---:|---:|---:|
| Library root and imports | 830 | 130,019 | 65,459 |
| Standalone and test modules | 3 | 189 | 22 |
| Compiler and entry proofs | 3 | 55 | 23 |
| Exporter and entry proof | 2 | 39 | 7 |
| All local modules | 838 | 130,302 | 65,511 |

Every declaration, including private and generated declarations, had
dependencies within `propext`, `Classical.choice` and `Quot.sound`.
The audit uses Lean's `collectAxioms` on compiled modules and rejects
unsupported partial or unsafe declarations apart from compiler-generated
recursive implementation helpers. It does not independently replay the
kernel, audit native binaries, or discharge theorem premises.

The normal 84-program suite matched CompCert byte-for-byte on assembly
and exactly on status and stdout. The separate GNU debug corpus passed
all 84 cases. GNU metadata and debugger smoke checks also passed.
The pinned upstream suite passed all 94 selected cases, retaining the one
upstream exclusion, and the interpreter passed all 45. Each stability
check passed. Both export modes generated canonical output for 84 sources,
168 files in total. Twelve separate Coq typechecks passed. These are
engineering regressions. The historical full release validator receipt
still belongs to the earlier commit identified in the README.

### Execution and coverage at the same snapshot

The full `tools/check-post-parity.sh` run completed successfully. Its
tests exercise different boundaries. Their denominators are specific
to each experiment.

| Check | Result |
|---|---|
| Preprocessing with explicit headers | 84 GCC transcripts and 84 frontend translations accepted. Fixture headers supply a restricted environment. |
| Ordinary default-option ELF corpus | 10 nondefault cases excluded, 19 of 74 objects and images accepted structurally, 5 with a projected execution |
| Default profile without supplied headers | 31 of 74 transcripts accepted. Two complete source-to-linked-main checks, `01_return42.c` returning 42 and `02_arith.c` returning 30 |
| Printer | 66 of 84 strict recoveries and 83 with omitted low-word views supplied. `63_bool_inline.c` omits an ISO inline body. |
| Expansion | 19 checked returns, plus `08_recursion` in the longer run. The external interaction and undefined bitfield result were both rejected. |
| Driver and runtime | 16 instrumentation combinations, 3 tool failures and GNU response-file link passed. 16 valid runtime images, 20 damaged rejections and 32 execution checks passed. |
| Shared Cminor execution | A raw source file using a supplied header and an automatic local returned 42 under all 39 target layouts. |
| x86 | The three SysV listings assembled. The Linux executable and the checked IA32 and Win64 ABI harnesses returned 42. The separate IA32 and Win64 native comparisons each exercised five functions on 4,096 vectors. |
| Portable x86 expressions | All six object formats assembled. IA32 Linux, SysV and Win64 calling conventions agreed with GCC on 2,048 vectors. |
| ARM and AArch64 | Eight ARM calls on each of 32 cross-linked variants. 7,670 AArch64 integer constants passed the Linux and Darwin encoding comparison. |
| RV32 and RV64 | 29,440 leaf-call comparisons, four checked mains and eight rejections. Four additional raw C runs returned −42 with and without the compressed instruction extension, matching Clang. |
| PowerPC | LLVM matched the 272-byte section, 126 EABI long vectors, 360 floating vectors and 120 each of loads and stores. Unicorn completed 672 ordinary runs and 42 long runs. |

The raw PowerPC command returned 42 in 27 additional emulations across
all nine configurations and rejected four invalid inputs or requests.
QEMU PowerPC was unavailable for this first snapshot. The 84
PowerPC64 long vectors were compared against LLVM and arithmetic but did
not run here. The [PowerPC receipt](PostParity-powerpc.md) separately
records QEMU execution on that branch. To repeat the recursive expansion
check, append `--recursion` to
`lake env lean --run tests/AsmexpandPrograms.lean`. On the shared host
use the same `../lean-job` prefix as above.

This first run predates ARM Linear lowering, complete AArch64 operation
coverage and selected-target C constant evaluation. The final run at
`d3c7cca` includes and audits all three additions.

## 2026-12-14 · Traced compiler through checked expansion

The integration branch merges the 18 lanes from the x86-64 Linux checkpoint
`4813629`. Lane-specific notes record each result at the revision tested there.
A successful build does not turn these independent lemmas into a theorem for
the whole production pipeline.

`LCC.Driver.Integration.Expanded` uses the frontend's actual Csyntax program,
atom tables, per-unit options and pragma-reserved registers. Its
`compileExpanded_iff` characterizes successful compilation, non-debug expansion
and the bounded check on the exact two programs. `compileExpanded_correct`
composes the traced compiler simulation with the expansion simulation for
any `[ExternalCalls]`. The checker covers silent closed runs that terminate
within fuel in both machines and return the same integer with a balanced stack.
The conclusion is an unbounded backward simulation from Csem to the expanded
x86 model. `compileExpanded_returns` proves a two-way behavior result given
a unique silent return in Csem, using behavior existence to show the reverse.
`compileExpanded_render` identifies the exact program consumed by the
driver's renderer. It does not interpret text, bytes or hardware.

### Boundaries at the first combined checkpoint

| Stage | Integrated result | Still required |
|---|---|---|
| Source | ASCII physical phases, preprocessing tokenization and a macro fragment | Directives, headers, remaining macros, actual preprocessor agreement |
| Tokens and parser | String merging and finite Menhir token API correctness | Scanner and classification coverage and their composition |
| Elaboration | Checked signed-int expressions, typed-C observations | Declarations, scopes and statement/program agreement |
| C-to-C | Cleanup exports and debug effects | Observational equivalence across the transforms |
| C2C | Csem termination proof principle and pure expression steps | Full translation validation for programs |
| Driver and backend | Actual frontend factorization, trace oracles and checked expansion | Cross-stage semantics, debug, profiling, external effects and unchecked runs |
| Output | Register spellings and labels, ELF symbol and mapping validation | Text interpretation, encoding, relocation, linking and loader semantics |
| Runtime | Three SysV helper arithmetic proofs | Connection to complete runtime binaries |
| Targets | 39 configurations and experimental ISA and ABI modules | Only x86-64 Linux has an enabled compiler and whole-core theorem |

No new optimization is enabled. The production command line still uses the
unchecked expander. GCC preprocessing, system tools, the OS and hardware
remain outside the theorem.

### Repeatable checks

From a worktree with a PCRE2-enabled `rg` first in PATH, use
`COMPCERT_ROOT=/path/to/compcert ../lean-job bash tools/check-post-parity.sh`
on the shared build host. Elsewhere omit the `../lean-job` wrapper.
`--proofs` skips the runtime regressions. The script explicitly builds every
changed library module since `4813629` including untracked additions, the
root and both executables. It runs the original 157-module import and
five-theorem checks plus an independent source scan of the changes.
`tests/integration/Axioms.lean` checks that the library root imports the
changed modules, inspects every declaration in them and in the parser module
using Lean's `collectAxioms`, and rejects dependencies outside propext,
Classical.choice and Quot.sound. This includes generated declarations.
Lean's own generated recursive implementation helpers still have their axiom
sets checked. Main modules are built as executables and source scanned only.
This is a regression check in the pinned Lean environment. It does not
independently replay the kernel or check the external toolchain.

At combined head `d4f49dd` plus the expansion integration the full script
passed. There were 58 explicit library modules, 2,292 build jobs,
60 additional scanned sources, 8,720 inspected declarations including
3,795 generated and user theorem declarations, and 22 new Lean test files.
The corpus gave 84/84 matching runs and byte-identical assemblies. Negative
corpus, PIE/non-PIE ELF validation and target selection passed. The proof
boundary fault-injection suite and six benchmark harness tests passed
separately. No open build failure. Next join the actual frontend inputs
to the per-stage validators. No release receipt is claimed.

## 2026-12-14 · Source to expanded x86-64

`Integration.capture_iff` proves that replay recovers the exact Cabs and
typed trees used by the production frontend. `capture_complete` excludes
losing any successful translation to that replay. The state witnesses include
the debug replay, both diagnostic checkpoints and the original C2C conversion.
`Execution.grammar` derives the finite Menhir tree on the parser's canonical
input word.

`Integration.compile` runs the separate checked preprocessor, the real pure
frontend with replay, Elab and transform validators, checked C2C, the traced
compiler and expansion validator. `compile_sound` exposes one connected
derivation and the same integer observation at all boundaries. In particular
it applies to every evaluation order of Csem. `compile_behavior` proves,
under the existing external-call semantics, that for **any accepted compile**
the set of expanded program behaviors is exactly the silent return observed
on the parsed syntax. The source observation uses only preprocessing,
parsing and the Cabs evaluator. It is independent of the validators and the
compiled code, and represents the supported LCC dialect.

The syntax fragment is the intersection of all validators. At this checkpoint
that includes selected closed `int main` programs with pure expressions,
conditionals and defined 32-bit operations. It is incomplete even for
terminating programs. A rejected check returns no code. Source text uses the
explicit freestanding header and macro environment. GCC preprocessing,
general classification correctness, unsupported C constructs, assembly text
meaning, linked executable behavior and unrestricted CLI correctness are open.

Explicit builds of Capture, Typed, Source and LCC passed (1,996 jobs).
`lake env lean -DwarningAsError=true tests/integration/Source.lean` passed all
15 guards including header and conditional expansion, invalid operations,
uninitialized locals, missing headers, parse errors and exhausted fuel.
All nine axiom queries use only the three standard axioms. No unresolved
build failures. Next integrate the lexer soundness and EOF proofs and
check actual ELF outputs against the exact compiled program.

## 2026-12-14 · Lexer derivations and artifact identity

`Execution.parsed` and `compile_derivation` now use the lexer's soundness
and EOF theorems, the pre-parser's classification result, string merging
and the parser's exact-word grammar derivation. The proof needs no assumption
that the lexer appended EOF, and the parser's derivation consumes the full
merged word. The classification result alone still allows ambiguity among
identifier classes.

`compileUnit` retains the original atoms, frontend trees and the expanded
program. `compile` projects its code. `checkFiles_sound` supplies the source
derivation, exact signed result, both Csem and expanded outcomes, simulation,
driver rendering and ELF validation of the same expanded program. File
validation is structural here. It proves neither execution nor correct CPU
delivery of main.

`tools/check-post-parity.sh --proofs` passed on `63612ce` plus this checkpoint,
with 137 library targets, 139 extra sources, 19,820 declarations, 36 Lean
test files, root and both executables. `tests/integration/artifacts.sh`
compiled raw source with a header, conditional, local and assignment,
assembled the actual rendered text, checked the object and both PIE and
non-PIE outputs, rejected mutations, truncation and a different source,
then observed both executables return 42. CLI, pipeline, lexer, parser
diagnostics, external preprocessing candidates, runtime bytes, IA32
differential execution, PowerPC LLVM bytes, BSD/macOS assembly and the ten
benchmark consistency tests passed independently. The CLI and pipeline
smokes now use COMPCERT_ROOT when set in a detached worktree.
No remaining build failure. Next compose the ELF execution theorem, printer
readback and observable driver IO.

## 2026-12-14 · Checked source through a linked constant-return main

`LCC.Integration.checkLeaf_sound` adds the printer round trip and the
projected AMD64 byte execution theorem to `Verified`. A successful run of
`checkLeaf` checks the exact shape of the expanded main. It never compares
the instruction literal to the source result. Instead, the proof runs the
expanded seven-instruction main symbolically, constructs its terminating
behavior and uses the unique-result proof to identify its literal with the
Cabs observation. Exact encoding, relocation and symbol facts then imply
the return value of the actual linked bytes.

`ByteExecution` holds for **every** load bias, return address, stack,
initial accumulator and memory satisfying `Binary.Machine.Entry`. The
projected decoder executes six instructions because CFI emits no bytes. It
returns to the caller with the source result zero-extended in RAX, advances
RSP by eight and writes just the specified scratch slot.
`checkLeaf_runs` rules out an impossible entry condition by constructing
aligned, disjoint, file-backed memory at zero bias for any 64-bit caller
return address. The machine omits permissions, faults, other registers,
OS startup, the loader and hardware. This is a semantic byte-level result
for the supported 23-byte main shape, including programs optimized by
the existing compiler into that shape. It does not cover general functions.

`compileCFile_leaf` also establishes that if the real file driver returns
normally with its default frontend and reads the canonical checked
preprocessing output, the same assembly was supplied to its successful
`emitAssembly` call. It makes no assumption that the source's ordinary GCC
output is canonical, and does not supply filesystem or host-tool semantics.
`checkLeaf_sound` itself does not require a successful IO call.

The explicit Execution and FileIO builds and root passed (2,034 jobs).
`tests/integration/artifacts.sh` passed both link modes including printer
readback, actual byte machine execution, emitted native program status 42
and rejection tests. All nine axiom reports had only standard dependencies.
The earlier `577c54e` compiler also passed 84/84 matches, 84/84 byte-identical
assemblies, the negative corpus and the extended ELF tests for five
programs and one rejection. No current failures. Next continue integrating
the frontend extensions and target code, then recheck combined changes.

## 2026-12-14 · Grammar, executable entries and source checker

`LCC.Driver.Integration.Language` defines `SourceReturns` in terms of
freestanding preprocessing, the real token-producing stages, a full
translation-unit grammar tree, and evaluation on the resulting Cabs tree.
There is no LR interpreter or preprocessing fuel in this relation.
`SourceReturns.unique` uses deterministic preprocessing and unique grammar
semantics. `sourceReturns_iff` identifies the relation with a successful
source observation for some preprocessing budget. Every sufficiently large
budget works. This is completeness for the source observer alone.
`SourceReturns.resolution` derives lexical and literal-merge witnesses,
a full typedef classification trace, one terminal EOF and a declaration
origin for every nonbuiltin typedef use. It leaves full C scope rules open.

`compile_returns` gives a two-way theorem between this relation and
expanded program behavior. `checkLeaf_returns` identifies a mapped main
and proves that for every compatible entry and every candidate Int32
result, returning the candidate value and specified stack effect in
the projected AMD64 machine is equivalent to the source relation.
`checkLeaf_runs` still supplies actual compatible memory.

`LCC.Driver.Integration.Command` imports the real compiler entry.
`main_checked` covers a normal exit with status zero. Target queries, the
backend test, help, version and interpretation have separate cases.
After response expansion the selected compiler target must be the built
target and any requested spelling must agree with it. The ordinary
compilation case retains the plan, external action receipt and per-unit
pre-expansion simulations. When a unit's actual IO read equals the canonical
checked preprocessing and its compilation certificate succeeds, the same
translation is observed, the certified text goes to the actual emission
action and the expanded semantics returns the unique grammar value.
The ELF conclusion additionally requires checking the supplied files.
No premise identifies the externally produced object or executable with
a later file read. The model does not supply filesystem persistence.

`LCC.Driver.Integration.Clightgen` proves target admission for a normal
zero exit of the exporter. Apart from help or version requests, it
recovers a successful call to the export action. This says nothing about
the semantics of the resulting Coq file. The parser and diagnostic
initialization helpers were made visible for this proof. Both executable
proofs remain separate from the root `LCC` import to avoid exposing
competing `main` declarations.

The command proofs exposed a dependency race. Previously Lake could start
checking `EntryProof` before `PipelineTest.olean` existed because the imported
`LCCMain` was known only as an executable. Listing both entry modules as
local library roots gives Lake the explicit dependencies, including
`LCCMain` and `PipelineTest` in the generated setup for `EntryProof`.
The audit builds the entry proofs explicitly and inspects each executable
in its own Lean environment. A separate library audit still requires
every other changed library module in the root import closure.

### Running the checked source command

Build `LCC.Driver.Integration.Emit` and follow the README example.
`tools/CheckSource.lean` accepts zero or more
`--header '"local.h"' file.h` or `--header '<local.h>' file.h` pairs
before `emit` or `verify`. It never searches host include directories.
`withSourceBytes_iff` characterizes decoding by exact canonical UTF-8.
The command uses the default freestanding preprocessing environment,
default compiler options and 1,024 expansion steps. Argument handling and
file IO are ordinary glue. It never launches a host tool or runs an image.

`prepareLeaf_sound` supplies the source and listing guarantees before
assembly. By `checkLeaf_iff`, verification succeeds exactly when the same
preparation succeeds and binary validation accepts the supplied files.
The restricted source language, checked silent execution, instruction
shape, supported ELF mappings and caller layout all still matter.
The independent `tools/CheckBinary.lean` accepts a wider set of
preprocessed units with different conclusions.

### Combined verification at 095305d plus this checkpoint

The full gate built 253 changed library modules, the executable proofs,
both executable roots and both binaries in 2,479 jobs. The extra source
scan covered 262 paths. The original five preservation receipts passed.
The three Lean audits inspected 34,460 library declarations, 55 compiler
entry declarations and 39 exporter entry declarations. They included
17,420, 23 and 7 theorem declarations respectively, including generated
theorems. No dependency outside `propext`, `Classical.choice` and
`Quot.sound` appeared. All 61 Lean test and tool files passed. The native
regressions matched all 84 reference assembly files and all 84 status and
stdout pairs. The negative corpus passed.

The first combined executable proof needed two integration repairs.
The target-aware driver uses `validateRequest` and two standalone target
queries, accounted for by `AuxiliarySuccess` and the effective request in
`DriverSuccess`. The direct C2C discarded-expression proof needed
`ClosedInt.lowerEffect` after the introduction of compound assignment
semantics. Both were rebuilt against the actual merged definitions.
The baseline driver accepts only x86-64 Linux. Other target modules and
their tests remain experimental. No new optimization has been introduced.
Next finish the extended native and cross-target suite, integrate new
peer checkpoints and repeat the complete gate.

## 2026-12-14 · Actual marker-bearing preprocessor transcripts

The extended suite at `bb61460` passed through the source checker, generated
assembly and linked binaries. It covered both the checked emitter and actual
`lcc` on canonical input, non-UTF-8 input, stale files and duplicate headers.
It also passed 16 driver mode combinations, three failing tools, the long
response-file link, runtime helper and benchmark harness tests, the six x86
object configurations, 7,670 AArch64 constants, 24,160 RV32/RV64 calls and
672 common plus 42 split-long PowerPC executions. This integration host's
PATH did not include PowerPC QEMU. The 84 additional native long vectors
were checked against independent arithmetic and LLVM here. The PowerPC
lane reports separate QEMU executions.

The earlier command theorem required the actual read to equal canonical
preprocessing. `checkCandidate` now also takes a transcript containing
line markers. It validates the transcript spellings against the source
derivation, independently parses the canonical text, and executes the
actual frontend on the transcript itself. Both parsed programs must
type-check against the same elaborated tree. This extra check avoids
assuming that equal preprocessing tokens force identical source positions
or parser results. The checker never compares the candidate return value
to an expected answer.

`checkCandidate_sound` supplies both typing judgments, the unique source
result, actual execution, two-way behavior theorems for Csem and expanded
Asm, assembly readback, both ELF validations and projected byte execution.
`CandidateResult.pre_expansion` also recovers the unique pre-expansion Asm
behavior. `checkCandidate_runs` constructs a compatible entry for every
64-bit return address. `main_checked` now includes this alternative for
the actual text read by each compilation action. The ELF claims still
apply to supplied files only. The normal compiler does not require these
checks and the optional checked language remains restricted.

The source relation is equivalent to evaluation after the public
preprocessed-text parser by `sourceReturns_parse_iff`. This proof uses the
new exclusion of line splices for canonical preprocessor output.
`parse_failure` discharges the lexer and alignment prerequisites of the
located LR report theorem for a successfully produced stream. It recovers
the actual diagnostic and an in-bounds failing-token span. Token production
failures are outside this theorem.

The build after `e8f6acb` checked the changed modules, root and executable
entries in 2,532 jobs. All 19 integration command and nine artifact axiom
reports used only the standard three axioms. The command tests include
compound assignments, nested local shadowing, switches and negative
machine return values. The external transcript test checked a real
`lcc -E` transcript, its compiled object and linked image. A changed
transcript spelling with the same arithmetic value was rejected.
The separate preprocessing regression validated 84/84 GCC transcripts
and ran all 84 through the frontend with explicit fixture headers.
The expansion test accepted 19 closed runs and rejected the two expected
unsupported computations. These are stage-specific counts. Next integrate
outstanding branch tips and repeat the full gate.

## 2026-12-14 · Raw C through IA32 and Win64 and measured ELF coverage

`Scalar.compile` preprocesses the source and checks actual elaboration,
transformation and conversion before using the scalar driver. The agreement
proof identifies the successful frontend run of that driver with the
checked translation. Csem safety then follows from the validation theorem.
`Scalar.ia32` and `Scalar.win64` identify the emitted function in the listing
and prove the unique source result for decoded instruction lists on their
entry stacks. Win64 returns to the supplied 64-bit PC for arbitrary incoming
physical registers. Neither theorem interprets the listing or assembled
bytes. The deployed compiler continues to target x86-64 Linux only.

`Execution.closed_conversion` supplies C2C validation for the actual
builtin and debug route on a suitable transformed closed source.
`closed_compilation` proves checker acceptance for sufficiently large
preprocessing budgets given a source return, matching declarative typing,
a successful frontend execution with the normal main name, a validated
transformation, the closed shape and a successful checked backend.
The latter hypotheses are real restrictions. The checker still handles a
larger class of programs than this partial completeness theorem.
`preparser_failure` further identifies actual diagnostics after successful
tokenization when classification fails, including the implicit end case.

After `8f9245f` the explicit build completed 2,620 jobs. The scanner
self-test passed. Auditing 398 changed library modules and both executable
entry closures inspected 46,990, 55 and 39 declarations with only the
standard axioms. The 22 command and three scalar axiom checks passed.
`tests/x86-checked-main.sh --source` assembled listings for IA32 Linux,
FreeBSD and x86-64 Cygwin. Both host ABI harnesses returned 42 on the
macro-based raw source. The 74 default-option triples from the earlier
coverage run were checked again. With no supplied headers, 31 preprocessing
transcripts matched and two source-to-linked-image checks succeeded,
`01_return42.c` (42) and `02_arith.c` (30). The script
`tests/binary-corpus.sh --source` regenerates the triples and repeats both
the independent binary check and the full-source check.
Next connect checked source expressions to the RISC-V modes and finish the
combined tests. General pipeline coverage and optimizations remain open.

## 2026-12-14 · Checked raw C through RV32 and RV64

The combined run at `bf07a19` completed. The build of all explicit targets,
entry proofs and executable roots took 2,621 jobs. The scanner included 407
extra paths. All 93 Lean test and tool files passed. Native assembly equality
and stdout and exit status equality were both 84/84. Of 74 default-option
triples the independent object validator accepted 19, with five projected
executions. The two raw-source results above were reproduced on freshly
generated triples. The preprocessing suite with fixture headers validated
all 84 frontend translations. Runtime checks tested 16 linked leaves, 20
damaged variants and 32 executions. The driver, failures and response-file
checks passed. Cross-target tests included 29,440 RISC-V differential calls
plus four checked mains and 714 PowerPC Unicorn runs. QEMU was unavailable
in this environment. LLVM checked encodings including 84 native long vectors,
360 floating vectors, 120 loads and 120 stores.

The RISC-V source extension uses the real `IntegerC.expr` and
`CheckedMain.lower` on a checked signed integer subset. Only literal
translation compares the independent spelling evaluator and compiler.
Operation proofs are by induction, independent of symbols, stack, local
bindings and memory. `RiscV.lower_sound` proves successful initialization,
allocation, execution and return of the translated Cminor unit in two steps
on every configured target. This is a statement about portable Cminor
expressions. The RISC-V code proof remains specific to RV32 and RV64.
`RiscV.sound` recovers a unique source grammar result, the actual frontend
and lowering, a terminating Cminor behavior and the XLEN-wide sign-extended
result for every initial physical register bank. Text emission is identified.
No assembly-language semantics, linker or hardware proof is implied.

After the full run this module, both entry proof closures and the library
rebuilt in 2,274 jobs. Four axiom reports used only the three standard
axioms. Eleven positive and negative Lean guards and the command typecheck
passed. `lake env python3 -B tests/integration/riscv.py` used Clang, LLD
and Unicorn to compare both XLENs with and without compressed instructions
and tested the rejection of `sizeof(long)`. All four listings and their
Clang references returned −42 in the entry register. The combined script
now includes that test. Next merge the latest proof extensions and extend
the direct frontend composition before repeating the proof gate.

## 2026-12-14 · Deriving frontend success and checking individual passes

Merged all 18 branch tips observed at 04:58 SGT into `01dbcc3`, preserving
the individual histories. The target-specific `cminorSig` lookup required
one adjustment to the internal-entry proof in `PowerPC.MainTargetproof`.
The revised proof specializes that signature at the actual target.

`frontend_from_grammar` starts at a preprocessing derivation, the real token
stream and a grammar tree. It requires the direct signed-int source grammar,
a defined return, the default main name and `ready`. This last check replays
elaboration, checks each actual transformation and tests the final typed
source against the local C2C syntax. The proof establishes success of
elaboration on the direct syntax with unchanged diagnostics. It derives
the real frontend run and the exact Csem behavior, without an LR success
assumption or any check on the result of conversion. General C expressions,
declarations and arbitrary transformations remain open.

`prepareByPass` uses the same individual transform checks and the local
C2C theorem. For local declarations it falls back to translation validation
of elaboration. `Execution.passes_sound` recovers the exact five-stage trace,
including the Unblock events and equal observations after each pass.
`prepareByPass_refines` proves acceptance by the previous checker on the
identical output. `prepareByPass_sound` derives the source result, Csem and
expanded Asm behaviors, printer recovery and projected byte execution if
the supplied ELF files validate. Try `emit-passes` with the same arguments
as `emit`. Unsupported programs remain rejected.

`compileSysV_sound` relates the actual preprocessed x86-64 Linux, BSD and
macOS adapter to the checked source and expanded simulation. The proof
uses the target configuration in both the frontend and compiler and
requires the default allocator. This mode identifies the emitted listing.
Interpreting the text and executing an object remain separate boundaries.

The modules, library and executable proof roots built in 2,317 jobs.
Seventeen guards and ten standard axiom reports passed. The combined
rerun explicitly built 443 changed modules, both executable roots, three
entry proof modules and both binaries in 2,665 jobs. Next complete that
suite and extend the connection from checked source to the PowerPC model.

## 2026-12-14 · Source bytes to modeled PowerPC execution

The previous checkpoint `0e1d0fd` passed the additional 453-path scan and
audited 50,177 library declarations, 55 compiler entry declarations and
39 exporter entry declarations. Only the permitted three axioms occurred.
The 112 Lean test and tool files and all 84 native comparisons passed.
The SysV test assembled all three platform listings and ran the Linux
binary. The per-pass and endpoint modes returned identical assembly.

`LCC.Driver.Integration.PowerPC` instantiates the actual integer backend with
the standard compiler options and the unit's fresh-name oracle. It checks
the direct Cabs grammar and transformation prefixes before lowering. The
program must have a defined observation. No target result comparison is
part of the checker. `PPC.sound` recovers a real frontend execution,
the source result, all Csem behaviors, a successful target Cminor run and
the result in GPR3 for every incoming register file. It also preserves
registers outside the designated work set. `PPC.compileBytes_sound`
identifies the canonical UTF-8 input and uses the exact output byte array in
the PowerPC decoder. The guarantee applies to a raw integer leaf and the
modeled instruction semantics. Host IO, assembly formats, the external
return environment, a platform loader and arbitrary C remain outside.

The module and the three proof roots built in 2,318 jobs. Two axiom reports
used only standard axioms. Six Lean checks and the command typecheck passed.
`lake env python3 -B tests/integration/powerpc.py` emitted raw bytes from a
macro expression on each of the nine configurations, ran them under
Unicorn on the corresponding processors with three initial register files
each, and rejected four unsupported targets or inputs. The 27 runs returned
42. Next incorporate this test in the combined gate and repeat the audit
after the remaining architecture checkpoints.

## 2026-12-14 · Checked target Cminor interpreters

`LCC.Driver.Integration.Interpret` combines the target-indexed lowering
introduced in `32de0a0` with the actual captured Csyntax, fresh-identifier
oracle and signed-int source semantics. It checks elaboration and each
C-to-C stage, requires the direct local C2C grammar and a defined source
evaluation, then runs the deployed Cminor interpreter. The value of the
source evaluation is never used to test interpreter output.
`Interpret.reference` recovers that value from the deployed backward
simulation and the unique behavior of the converted main. Each other
target is checked against this reference value. The `Target.all_complete`
proof turns those finite checks into a theorem quantified over every
target. `Interpret.bytes_sound` links the canonical UTF-8 input to the
source grammar, actual frontend run, lowered programs and their silent
termination under the standard target semantics. The result is an
existence theorem for the Cminor behaviors. It makes no claim that
every Cminor behavior is that result.

Try `lake env lean --run tools/CheckSource.lean interpret-all main.c`.
The mode uses one fixed frontend and 1,024 units of interpreter fuel.
Unsupported programs, errors, fuel exhaustion, visible traces and
disagreement all fail closed. It checks each target layout after Csyntax.
A target-specific source environment, arbitrary C semantics and machine
code remain separate obligations.

After integrating the direct loop program proof `4bc3d28` and target
initializer facts `db3e42b`, the module and three proof roots built in
2,342 jobs. Twelve guards and four standard axiom queries passed. A source
using a supplied header and a local update returned 42 across all 39
configurations. The combined gate now also invokes the PowerPC byte
emulator and the 84-program assembly printer checker.

## 2026-12-14 · Checked source and target entry memory

Merged `3003275`, `b837c17` and `6a95b33` into the previous tested
`45bb958` history. All nine original commits remain reachable. The
explicit changed-module builds, root and entry proof builds passed,
as did the changed tests for those merges.

`Interpret.Runs.initialized` extracts a successful initial Cminor state
from an actual completed interpreter run. The new target-indexed
`SimplExpr.lower_globals` identifies global symbols, signatures and
the exact initialization result of this same lowered program.
`SimplExpr.lower_entry` gives the corresponding Csyntax machine-signature
check on the original unit. `Interpret.bytes_initialized` composes these
results with the existing byte-input proof. Every target has such a state
and a silent return of the source result. Memories can differ between
targets. A matching machine signature alone does not give a target-specific
Csem typing or behavior theorem.

The explicit module and proof roots built in 2,366 jobs. All 14 guards
and six standard axiom reports passed. The two additional test strings
initially lacked the final newline required by this preprocessor. With
complete source lines, both checks traversed every target and confirmed
that main yields an entry state and a helper without main does not.
The [final run](#2026-12-14--final-target-integration) repeated the full
regression suite with both PowerPC QEMU runners available.
