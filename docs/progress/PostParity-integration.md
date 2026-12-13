# Post-parity integration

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
