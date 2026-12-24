# Round 3: AArch64 from C to assembly

Branch `round3/aarch64-front`. The verified AArch64 compiler starts at CompCert
C and has every pass of `driver/Compiler.v`. With the front end proofs of the
lanes typed, elab and c2c the theorems start at the raw C text, and with the
machine code of lane aarch64-back they end at a Linux process that runs an
ELF file. Everything is in `LCC/AArch64`; the x86-64 compiler and its theorems
are unchanged.

## What is proved

For the Linux (AAPCS64) and Apple ABIs, with the theorem names of CompCert:

| theorem | statement |
|---|---|
| `Compiler.transf_c_program_correct` (`LCC/AArch64/Compiler.lean`) | if `transf_c_program syms p = .ok tp`, every behavior of the assembly program `tp` is one that the C semantics `Csem.semantics p` allows (backward simulation) |
| `Compiler.separate_transf_c_program_correct` | units compiled one by one link, and the result is correct for the linked C program |
| `ExpandedCompiler.transf_c_program_correct` (`ExpandedCompiler.lean`) | the same down to expanded assembly in a stack of `N` bytes, when the static checks of lane aarch64-back succeed |
| `ExpandedCompiler.compile_correct` | the same for programs without a static stack bound, with the premise `FitsStack` |
| `ExpandedCompiler.transf_c_units_correct`, `separate_compile_correct` (`ExpandedLink.lean`) | separate compilation to expanded assembly; the stack bound is checked, or assumed, for the linked program |
| `Complements.*` (`Complements.lean`) | `driver/Complements.v` for both assembly languages: preservation and refinement of behaviors, specifications, initial traces, and preservation in both directions for the evaluation order of the compiler |

The passes compose from the back. Each language on the way is an entry point
with the same theorems, so they can be used alone:

| module | from | passes in front of the next module |
|---|---|---|
| `Compiler` | CompCert C | SimplExpr, SimplLocals, Cshmgen, Cminorgen |
| `CminorBackend` | Cminor | Selection |
| `SelBackend` | CminorSel | RTLgen |
| `OptBackend` | RTL | Tailcall, Inlining, Renumber, Constprop, Renumber, CSE, Deadcode, Unusedglob, with upstream's options and order |
| `RtlBackend` | RTL | Allocation |
| `LtlBackend` | LTL | Tunneling, Linearize, CleanupLabels, Debugvar |
| `LinearBackend` | Linear | Stacking, Asmgen (round 2) |

Each has `lower` (to Linear) with `lower_sound`, `compile` (to Asm) with
`compile_forward` and `compile_backward`, and `separate_correct`. Until
Allocation a pass commutes with linking, so `separate_correct` gives the
compilation of the linked program. Inlining and Unusedglob look at the whole
unit; from there on it says that the compiled units link and that the result
simulates the linked source.

Semantic proofs: all passes above, for every input on which they succeed.
Translation validation with a proved validator: Allocation (any answer of the
allocator), Linearize (any block order), and the stack bound of
`ExpandedCompiler`. The heuristics (inlining, if-conversion, branch
prediction, fresh names, register allocation) are parameters of the theorems.

Premises that remain:

* `ExternalCalls`: a semantics for external functions and inline assembly that
  satisfies CompCert's `extcall_properties`, as in `Events.v`;
* `Asm.Relocation`: how the linker splits a symbol address in high and low part,
  as in `Asm.v`;
* `syms`, the symbol placement (`SelectOp.symbol_is_relocatable` and alignment);
* `Cstrategy.StrategyDecisions` in `Compiler` and `ExpandedCompiler`: excluded
  middle for two predicates of Cstrategy.v, as for x86-64. `Complements` takes
  it from Lean's library instead;
* all units use the same ABI.

The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`.

## From the raw C text

The front end of `lcc-aarch64` is not proved for all inputs. It is checked for
each unit: the output of the external preprocessor against the text, the
program that Elab produces against the Cabs tree, each C-to-C pass, and C2C's
output. If the checks succeed, the unit's meaning is that of the text
(`Returns (linked X temps) env name source (r, t)`: the semantics on Cabs trees
gives the exit value `r` and the events `t`). The rest is the compiler of the
previous section, with the options and heuristics of the driver
(`PipelineProof.lean`).

| theorem in `LCC/AArch64/Integration` | what the checks give |
|---|---|
| `SourceText.lean`, `compile_correct`, `compileWith_correct`, `compileCalls_correct` | the text returns `r` with events `t`, and the expanded assembly has this one behavior, for a stack of `N` bytes with a static bound; closed units, units with external functions, and units with calls like `printf("%d", x)` |
| `compileRun_correct` | the same for programs without a static bound; a run of the Mach program with a verified evaluator (`StackRun.lean`) shows that `N` bytes are enough |
| `compileAsm_correct`, `compileCallsAsm_correct` | up to assembly before expansion, for builtin functions without an expansion proof |
| `translate_correct` | without running the text: whenever it returns `r` with events `t`, the expanded assembly has only this behavior |
| `SourceExecutable.lean`, `compileExecutable_correct` | the text writes `bytes` and exits with `status`, and so does each process that Linux starts from the ELF file (`Runs`) |
| `translateExecutable_correct` | the same file without running the text; whatever the text writes and returns, the process does the same |
| `SourceOverflow.lean`, `translateAny_correct` | without a bound for the stack: the process does the same as the text, or it does the beginning of it and faults where it needs more stack than it has (`RunsAny`) |
| `SourceHeap.lean`, `translateHeap_correct`, `compileHeapRun_correct` | `translate` and `compileRun` for texts that declare `malloc` and `free` without a definition |
| `SourceHeapExecutable.lean`, `translateHeapExecutable_correct`, `compileHeapExecutable_correct` | the ELF file has code for `malloc` and `free` and an arena of one gigabyte; the process does the same as the text, or the beginning of it up to a call of `malloc` that finds no room (`RunsHeap`) |
| `SourceHeapOverflow.lean`, `translateHeapAny_correct` | the same without a bound for the stack (`RunsHeapAny`) |
| `AnyStack.lean` (lane aarch64-back), `translateAny_every`, `translateAny_linux`, `translateHeapAny_linux` | the two rows without a bound for every size of the stack at once, and with the rights to memory that Linux gives page by page |

So each accepted text has a theorem from its characters to the process. In the
semantics of the text `malloc` always succeeds, as in CompCert. That it does
not in the process is the second case of the conclusion, not a premise, and
so is a stack that is too small.

Premises: `compileWith`, `compileCalls`, `compileRun`, `translate` and
`translateHeap` speak about any `ExternalCalls` and any model `X` of the
external functions with `Agrees X` (and `Plain X` for calls with additional
arguments); `compileConsole_correct` has the functions of `Console.library`,
builtins included, and no premise left. The executable files use `putchar`,
`exit`, `malloc`, `free` and builtin functions. They need no premise, unless
`Enough.assumed` is chosen, which the drivers do not need any more. For the
process, trusted are the model of the instructions (`Machine.exec`), of the
kernel (`Machine.Kernel`, here one that writes each byte), of the state in
which Linux starts a file (`Elf.Started`; `Elf.started_exists` shows that such a
state exists) and of its rights to memory: at least those of the file, and
none just below the stack or at address 0 (`Executable.Rights`). They are of
lane aarch64-back. Trusted as well are the preprocessor semantics and the
grammar of lane elab. All external functions are in one unit's program;
several texts are not linked here. `getchar` has no meaning in the semantics
of texts, whose functions depend on their arguments and the memory only.

The option `temps` allows functions that take or return structures, compound
literals and the other constructs for which the C-to-C passes make new
variables. Refused are texts outside of the fragments of the lanes typed, elab
and c2c: definitions of variadic functions, volatile variables, packed
structures, inline assembly, compound literals in static initializers,
`_Generic` in some forms, and GNU extensions. The preprocessor refuses what C
leaves undefined, characters beyond ASCII outside of comments, macro names
left open at the end of a text, and unevaluated divisions by zero in
conditions. A text must end in a newline.

For Apple, arguments beyond the parameters go on the stack. An import for such
a call records in its type how many parameters the function declares, so that
its code is the code of the call itself.

`memcpy` and volatile accesses are specified in expanded assembly, not
executed: a mark in front of the instruction sequence has the effect of the
external call, and the machine code proof replaces it by the sequence
(`memcpy`; volatile accesses stop at expanded assembly).

## Specialised copies

CompCert has one copy of `backend/*.v` and `cfrontend/*.v` and compiles it
against the `Archi`, `Op`, `Machregs`, `Conventions1` and `Builtins1` of the
configured architecture. LCC/Backend and LCC/Cfrontend are that copy, fixed to
x86-64. There were two ways to get the AArch64 one.

* **Parameterise the shared passes** over an architecture class. This changes
  the definitions behind `LCC.Compiler.transf_c_program_correct`, 100,000 lines
  of proofs that rely on case analysis over the concrete `Operation`, `Mreg`
  and `Addressing` types, and the compiled code of the production driver. The
  rule that the production compiler and its theorem stay as they are excludes it.
* **Specialised copies**, as CompCert's configure step makes them. This is
  what is done here, by a script instead of by hand.

`tools/specialise.py aarch64` writes `LCC/AArch64/<Module>.lean` from the
x86-64 source: namespace, imports, the ABI argument of `loc_arguments`, and the
edits listed with their reasons in `tools/specialise_aarch64.py`. Each edit
must match an exact number of times. `--check` fails if a committed file
differs from the output, so the copies cannot drift from the source unnoticed.
The script is not trusted: the results are ordinary Lean files and the kernel
checks every proof again.

Written by hand, from `aarch64/*.v` and `*.vp`: `SelectOp`, `SelectLong`,
`SelectDiv`, `ValueAOp`, `NeedOp`, `ConstpropOp`, `CombineOp` with their
proofs, `Conventions` and `OpCompat`, the builtins and `Cparser/Machine.lean`.

What a third target reuses:

* the script, with a `tools/specialise_<target>.py`. The generated modules ask
  for the hand-written ones above, under the same names;
* `LCC/Target/VerifiedPass.lean`: a `VerifiedPass` is a relation between
  programs with a proof that it commutes with linking and gives a forward
  simulation, a `SoundTranslation` a function whose result simulates the
  source also after linking. `bind`, `optional` and `ofPass` compose them;
  backward simulation, behavior preservation and separate compilation follow
  once for all compositions;
* `StackRun.lean`, whose idea does not depend on the target: follow the only
  execution of the program before the stack is made of one block, without
  checking its steps, and record the largest stack;
* `LCC/Target/Evaluator.lean`: a bounded evaluator for the silent programs of
  any small-step semantics, whose result is proved to be the only behavior.

A 32-bit target cannot use the shared `Values` and `Events`, which fix 64-bit
pointers; see the note of the arm lane.

A name that is missing in `LCC.AArch64` may silently resolve to the x86-64 one.
`tests/AArch64Boundary.lean` therefore follows every definition that the
statements depend on, and every definition that the executable compiler runs,
and fails if one belongs to x86-64, apart from the data model (equal by `rfl`)
and the default NaNs of `Float.neg` and `Float.abs` (proved unused). It found
two such leaks: the builtin table of x86-64 in the first generated RTL
modules, and x86-64 NaNs in constant initializers (`double x = 0.0/0.0;`).

## The compiler

`lake build lcc-aarch64` builds a driver with the command line of `ccomp`
(`AArch64Main.lean`, `Pipeline.lean`): `-c`, `-S`, `-E`, linking, warnings,
code generation options, `-interp`, and a `compcert.ini` with `arch=aarch64`,
for Linux or macOS. It does not run the checks of the C front end, which is a
copy for the target's data model, builtins and structure passing. Not
verified: the printer and the external tools. Not available: `-g`, the dump options. The interpreter executes `Cexec.do_step`,
which is proved sound and complete for `Csem` as in Cexec.v (copied with its
proof); its external functions and output are not verified.

Four defects of the shared code were found on the way. The AArch64 copies
have the fixes, as listed edits; the x86-64 sources still have the defects:

* `Elab.lean`: a call of an undeclared function is replaced by the function's
  name. As a statement it disappears without an error.
* `ExtendedAsm.lean`: `%[name]` in an asm statement is not replaced.
* `Interp.lean`, `InterpRuntime.lean`: `printf` in the interpreter counts and
  prints the bytes from 128 on as two bytes each, in UTF-8.
* `StructPassing.lean` (found by lane elab): the pass numbers its new
  variables from 1. With `-fstruct-passing` a new `_res` can be taken for a
  global variable `_res`, which gives wrong code.

`Val.sign_ext` and `zero_ext` with a width of 0 or less give 0 in LCC, where
CompCert's `sign_ext` behaves as for width 1. The smart constructors never
produce such widths.

## Tests

All of them compile C or RTL programs and run or compare the results.

* `tests/aarch64-c-compare.sh linux|macos`: assembly text and messages of
  `lcc-aarch64` against upstream `ccomp` built for AArch64, byte for byte, with
  the same command line from the C file, on tests/c, tests/aarch64-upstream/c
  and CompCert's own test directory (c, compression, raytracer, regression,
  spass).
* `tests/aarch64-c.sh`: tests/c, compiled and executed in the semantics of
  `Asm.v` for both ABIs (`tests/AArch64C.lean`), against native binaries.
* `tests/aarch64-csmith.sh linux|macos`: the same for programs that Csmith
  makes.
* `tests/aarch64-source.sh`: the unedited files of tests/c from the text to
  expanded assembly, for both ABIs. `tests/aarch64-source.txt` records which
  theorem covers each file or why it is refused. Output and status that the
  theorem gives are compared with a native build.
* `tests/aarch64-executable.sh`: C files to ELF files, which run in the emulator
  Unicorn. Output and status are compared with those of the theorem and with
  a native build. The programs in `long` are compiled without a run of the text.
  With `LIBRARY=1` the texts have the C library of `tests/aarch64-elf/include` in
  front, and with `MALLOC=1` its memory comes from the verified `malloc`.
  Programs without a static bound for the stack run with 4 and 64 KB too, and
  must do the beginning of their output and fault where the theorem says.
* `tests/aarch64-csmith-source.sh FIRST LAST`: the same for the raw text of
  programs that Csmith makes, with Csmith's headers.
* `SOURCE=1 tests/aarch64-elf-upstream.sh`: the same for CompCert's own test
  programs, or others.
* `tests/aarch64-interp.sh linux|macos`: `-interp` against upstream, output,
  messages and status.
* `tests/aarch64-run.py` (lane aarch64-back): the assembly text, assembled,
  linked and executed in an AArch64 CPU emulator.
* `tests/AArch64Rtl.lean`, `tests/AArch64Ltl.lean`: programs written in RTL and
  LTL, executed before and after each part of the pipeline by the verified
  evaluators, and compared with an independent interpreter for the generated
  assembly. The allocation validator must refuse seven kinds of changed
  allocations.
* `tests/AArch64Boundary.lean`: dependencies and axioms, see above.

Results of 2026-12-24:

| test | Linux | macOS |
|---|---|---|
| comparison with upstream, 301 C files | 296 identical, 1 corrected prologue, 4 rejected by both | 294 identical, 3 corrected prologues, 4 rejected by both |
| the same with `-O0`, `-Os` and 6 other sets of options | no other difference | no other difference |
| Csmith, 440 programs for Linux, 400 for macOS | all identical | 93 identical, 307 with the corrected prologue |
| emulator, 91 programs | all agree with a reference | all agree with a reference |
| `-interp`, 187 programs | 146 agree, 41 undefined for both | the same |
| execution in `Asm.v`, 80 programs | 72 pass, 8 skipped | the same |

The corrected prologue is lane aarch64-back's deliberate deviation. Left out:
12 programs for which upstream's interpreter takes more than 5 seconds; 4 with
more than 150 million instructions in the semantics of `Asm.v`, which run in
the emulator. Skipped there: 4 programs that use `va_start`, which has no
semantics before expansion, and 4 whose behavior is undefined according to
`ccomp -interp`.

`aarch64-run linux -coverage FILE.i` tells whether `ExpandedCompiler` accepts a
program: of 190 C files (tests/c, CompCert's c, compression, raytracer and
spass) 182 are covered and 131 of these have a static stack bound. The others
use `va_start` (5) or builtins without a semantics (3).

From the raw text to a process, with Linux's ABI. Accepted means that all checks
succeed, so that one of the theorems above speaks about the ELF file. The files
ran in the emulator, with the C library of the tests and the proved `malloc`:

| programs | accepted | result of the accepted ones |
|---|---|---|
| tests/aarch64-executable | 10 of 10 | all agree with gcc |
| tests/c | 71 of 84 | 67 agree with gcc, 2 with CompCert for x86-64 where gcc does not compile them, 2 not compared (conversions that C leaves undefined) |
| CompCert's test/c and test/regression | 69 of 105 | 68 agree with CompCert for x86-64; `NaNs` prints the sign of default NaNs, in which the processors differ |
| c-testsuite, 220 programs | 187 | all agree with gcc |
| GCC's `gcc.c-torture/execute`, 1702 files | 736 | 727 agree with gcc, 1 with CompCert; 7 are undefined in C and do what CompCert for x86-64 does; `980709-1` needs a better `pow` than that of the test library |
| Csmith, seeds 200-259 and 300-499 without 37 that do not end within a second or two | 223 of 223 | all agree with gcc |

With stacks of 4 and 64 KB no program without a static bound differs from the
theorem: it gives the same result, or the beginning of the output and a fault.
`tests/aarch64-source.sh` (tests/c to expanded assembly, both ABIs, with a run
of the text): 110 of 152 accepted, and the results agree with a native build.

Commands (Lean ones through `lean-job`):

    python3 tools/specialise.py aarch64 --check
    lake build LCC.AArch64 lcc-aarch64 aarch64-run
    lake env lean tests/AArch64Boundary.lean        # also Rtl, Ltl, Stacking
    lake build aarch64-source && tests/aarch64-source.sh && tests/aarch64-executable.sh
    MALLOC=1 LIBRARY=1 tests/aarch64-executable.sh [FILE.c ...]
    SOURCE=1 MALLOC=1 COMPCERT_ROOT=<compcert> tests/aarch64-elf-upstream.sh
    tests/aarch64-csmith-source.sh 200 259
    UPSTREAM=<dir> COMPCERT_ROOT=<compcert> tests/aarch64-c-compare.sh linux
    CCOMP=<x86-64 ccomp> RUNTIME=<its runtime> tests/aarch64-c.sh
