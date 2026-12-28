# Round 3: audit of the headline statements

Lane `integration`, written on 2026-12-29 for the tree at the second merge
(`round3/integration` 83c84de: all lanes of 24 December, without lane typed's 45fd79e).

Each entry says in plain words what a theorem states, lists every hypothesis and typeclass
parameter with the instance that exists for it, shows one unchanged C file going through,
and says what the conclusion is worth if one reads the definitions it mentions. The
statements were read from the Lean sources and checked by elaboration; the lanes' notes
were treated as claims to test.

A verdict is one of: **holds as summarised**, **holds with caveats** (listed), **overstated**.

## How it was checked

| What | Where | Result |
| --- | --- | --- |
| Axioms of 29 theorems; closed forms of the x86-64 and AArch64 theorems; a proof that the ARM start state exists | `tests/Round3Audit.lean` (`lake env lean tests/Round3Audit.lean`) | elaborates; every theorem depends on `propext`, `Classical.choice`, `Quot.sound` only |
| One unchanged C file end to end for each target, and the cases in which an accepted program does something else | `tests/round3-audit.sh`, programs in `tests/audit/` | output quoted in the entries |
| Changed copies of accepted x86-64 images | `tests/audit-mutants.sh`, `tests/audit-mutants.py` | table in entry 2 |

"Closed form" means: the theorem again, with every premise discharged that the library can
discharge. What is left is what a user must still provide. If a closed form stops
elaborating, this audit is out of date.

## Verdicts

| # | Theorems | Verdict |
| --- | --- | --- |
| 1 | x86-64, raw text to expanded Asm: `Source.translateText_correct`, `translateRaw_correct`, `translateHeap_correct` | holds with caveats |
| 2 | x86-64, raw text to the bytes of a linked image: `Source.translateImage_correct`, `translateImageRaw_correct`, the `_performs` forms | holds with caveats; overstated if read as a statement about the whole process |
| 3 | AArch64, CompCert C to Asm and expanded Asm: `AArch64.Compiler.transf_c_program_correct`, `AArch64.ExpandedCompiler.*` | holds as summarised |
| 4 | AArch64, raw text to a Linux process: `process_exact`, `process_linux`, `Source.compileExecutable_correct`, `translateExecutable_correct`, `translateAny_linux`, `translateHeapAny_linux` | holds with caveats |
| 5 | ARM, CompCert C to a Linux process: `ARM.ExpandedC.build_backward`, `ARM.Pipeline.executable_correct`, `hosted_correct` | holds with caveats |

## 1. x86-64: from the raw text to expanded Asm

`LCC.Integration.Source.translateText_correct` (`LCC/Driver/Integration/ObjectText.lean:37`),
`translateRaw_correct` (same file, line 113), `translateHeap_correct`
(`LCC/Driver/Integration/HeapText.lean:60`). The three differ in the units they take: the
second also takes units that copy small structures, the third units that call `malloc` and
`free`. Their shape is the same.

**Statement.** Let `source` be the text of a C file, `env` the headers and predefined macros,
and `candidate` what `gcc -E` printed for it. If

1. the function `translateText opts env name source candidate temps` returns `some (c, q', q)`,
2. the library `L` is `Honest` and `L.model` is `Plain`,
3. the text returns: `Returns (linked L.model temps) env name source (r, t)`,

then the expanded Asm program `q'` has exactly one behaviour, termination with the events `t`
and the result `r`, and `q` is the Asm that the production pipeline makes for the file: `q'`
is `q` with its imported functions declared.

There are no typeclass parameters.

**The hypotheses.**

| Hypothesis | What it is | Can it be met |
| --- | --- | --- |
| `translate… = some …` | a computation: the checked preprocessor accepts `candidate` as the translation of `source`, the parser parses it, LCC's second elaboration of the tree agrees with the production elaborator (`validate`), and the back end's checkers accept | yes, by running it: `tests/integration/TextCorpus.lean` |
| `Honest L` | `L` gives the builtin functions CompCert's meaning and gives none to `malloc` and `free` | proved for the library of the tests: `honest_console` (`ObjectWide.lean:215`), and `Honest.builtins` for any library extended by the builtins |
| `Plain L.model` | the meaning of a library function does not depend on the declared types of its parameters | proved: `plain_console` (`ObjectWide.lean:205`), `plain_console_builtins` (line 210) |
| `Returns …` | there are a preprocessed text, a parse tree and a budget `n` with which LCC's evaluator of parse trees gives `(r, t)` | yes, by running the evaluator: `observe` computes it, `observe_sound` (`SourceLanguage.lean:84`) |

`tests/Round3Audit.lean` has the closed form `LCC.Audit.X86.text`: with the library `console`
(`write`, `strlen`, `puts`, `putchar`, `printf` and the builtins) the premises left are two
computations, `translateRaw … = some …` and `observe … = some (r, t)`.

**A real program.** `tests/round3-audit.sh x86` runs the compiled `TextCorpus` on
`tests/c/13_globals_init.c`, `15_printf.c`, `05_switch.c` and `18_float.c` as they are in the
repository, under the headers of the installed system. All four are accepted without a run
of the text or of the code (the line `NAME accepted`), and the evaluator gives each a value.

**What the definitions are.**

- The source semantics is LCC's own. `Returns` (`SourceLanguage.lean:36`) is: the relation
  `Preprocess.Translates`, the grammar (`Parse.Accepts`, not the parser function), and
  `ElabProof.Objects.behave`, an evaluator that works on the parse tree and does not call the
  production elaborator. It is not CompCert's `Csem`, and nothing relates it to the C standard
  except tests. So the theorem says: the compiler agrees with this second, independent reading
  of the text. An error that both readings share is not excluded.
- Only texts that end are covered. `Returns` has a value only if `main` returns within some
  budget. For a text that loops, goes wrong, or uses a construct outside of the evaluator, the
  theorem has no case; the `_behaviors` forms (`TextBehaviors.lean`) say so in their header.
- The target semantics is CompCert's Asm after expansion (`AsmexpandProof.Open.semantics`,
  `Raw.semantics`, `Heap.semantics`), with memory in blocks. It is not machine code; entry 2
  is about bytes.
- `Honest` and `Plain` do not hide work: they are properties of the library that is passed
  in, and both are proved for the library that the tests use. They do exclude a library whose
  `printf` would look at the declared type of an argument.
- The conclusion is not empty if a definition were trivial: an evaluator that never returns
  would make premise 3 false, not the conclusion true, and the conclusion is an equivalence
  about all behaviours of `q'`, which has `Terminates t r` among them.

**Tried to break it.** At this level the function gets only the text and the transcript of
`gcc -E`; the Asm is computed, not given. A wrong transcript was not tried here. The
experiments with changed texts and changed images are in entry 2.

**Verdict: holds with caveats.**

1. "The C text" means LCC's evaluator of parse trees with LCC's preprocessor relation.
2. Only terminating texts; nothing about texts that loop or go wrong.
3. External functions are those of the library given (`console`), with the meaning that LCC's
   model gives them, not with that of an existing C library (entry 2 shows where they differ).
4. The end is expanded Asm, a semantics with abstract memory.

## 2. x86-64: from the raw text to the bytes of a linked image

`LCC.Integration.Source.translateImage_correct` (`LCC/Driver/Integration/ObjectText.lean:165`),
`translateImageRaw_correct` (line 208), the forms with `malloc` and `free`
(`HeapImage.lean:88`, `116`, `146`), and the forms without a premise about the library,
`translateImageRaw_performs` and its two companions (`TextPerforms.lean:34`, `43`, `54`).

**Statement.** `exe` is an ELF file that somebody linked: in the tests, `lcc` with the
system's linker, start-up files and C library. If

1. `translateImageRaw opts env name source candidate exe temps = some i`,
2. `Honest L` and `Plain L.model`,
3. the text returns `(r, t)` as in entry 1,

then `i.exe = exe`, and there is a list of addresses `pcs` with
`Answers (meaning L) i.parts stackDepth pcs t r`. `Answers`
(`LCC/X86/Binary/Calls/Environment.lean:264`) says: for every load address, for every
machine state that is a `Caller`, for every region `D` of memory that belongs to the
external functions and is apart from the program, for every choice of the undefined flags,
and for all external functions that obey the contract `Obeys` of the library `L`: the
processor model, fetching bytes from memory, executes exactly the instructions at `pcs`,
calls the external functions so that the events are `t`, and returns to the caller's return
address with `r`; or a call of `malloc` returned null before that. `stackDepth` is
8,388,600 bytes.

There are no typeclass parameters.

**The hypotheses**, beyond those of entry 1.

| Hypothesis | What it is | Can it be met |
| --- | --- | --- |
| `translateImageRaw … = some i` | the checks of entry 1, then `checkImageRaw` (`Calls/ImageExternal.lean:78`): the file is decoded, every function and variable of the Asm program is found by its symbol inside a loadable segment, the bytes of each function decode to the instructions of the Asm, initial data and relocations agree, calls of imported functions go through linkage stubs that are checked | yes, by running it |
| `Caller` (inside `Answers`) | the state at the first instruction of `main`: the functions and the initial values of the variables are in memory, the stack has room and meets neither code nor data (`Calls/Caller.lean:28`) | a state exists for every accepted image: `checkImageRaw_inhabited` (`ImageExternal.lean:148`) |
| `Obeys` (inside `Answers`) | every imported function keeps the calling convention, changes no memory of the program, and returns the value and the event that the model `L` gives | functions that obey exist: `Answers.console` (`Calls/Functions.lean:685`), `Answers.allocator` (`Calls/Allocator.lean:195`); the `_performs` theorems use them, with one more computed premise on the imports (`shareable`) |

`tests/Round3Audit.lean` has the closed form `LCC.Audit.X86.image`: for the library `console`
the premises left are `translateImageRaw … = some i` and `observe … = some (r, t)`.

**A real program.** `tests/round3-audit.sh x86`: the four unchanged files of entry 1, each
linked by `lcc -pie` and `lcc -no-pie`, are accepted without a run, and each of the eight
processes writes the bytes and returns the status that the evaluator gives the text.

    ok     13_globals_init.c -pie: accepted; the process does what the text does (exit 68 )
    ok     15_printf.c -no-pie: accepted; the process does what the text does (int -17 hex ff str abc char Q …)
    ok     05_switch.c -pie: accepted; the process does what the text does (exit 83 )
    ok     18_float.c -no-pie: accepted; the process does what the text does (exit 99 )

**Can the checker accept a wrong image?** Inside the program it was not caught doing so.

- `tests/round3-audit.sh text`: ten texts that differ from `13_globals_init.c` in one place
  (a constant, an operator, an index, an initial value, the length of an array). The image
  of the unchanged text is refused for all ten, and each is accepted with its own image.
- `tests/audit-mutants.sh`: copies of the accepted images with one place changed. The
  table is at the end of this entry. No accepted copy that was changed inside a function
  or a variable of the program runs differently. The few accepted copies of that kind are
  right to be accepted: in a position-independent image the stored bytes of a pointer
  variable are replaced by the dynamic linker (changes in `msg` and `gp`), and one changed
  bit in `main` turned the prefix `44` of `mov 0x2ec6(%rip),%r9d` into `45`, which is the
  same instruction.

**What the conclusion does not cover.** The theorem starts at the first instruction of
`main` and ends when `main` returns. What runs before and after, and what the imported
functions really do, are premises (`Caller`, `Obeys`), not conclusions. Each of the
following is an accepted image whose process does something else than the text; all are
reproduced by `tests/round3-audit.sh library start` and by the table.

| Case | The text gives | The process does | Premise that fails |
| --- | --- | --- | --- |
| `tests/audit/short.c`: `printf("%hhd %hd\n", 300, 70000)` | `300 70000` | `44 4464` | `Obeys`: the model of `printf` ignores `hh` and `h`, as CompCert's interpreter does; the C library does not |
| `tests/audit/order.c`: `printf("first ")`, then `write(1, "second\n", 7)` | `first second` | `second`, then `first ` | the events are calls, not bytes on the descriptor: the C library keeps the bytes of `printf` until the process ends |
| `tests/audit/count.c` with `/dev/full` as standard output | `x`, status 0 | nothing, status 1 | `Obeys`: the model of `write` always writes all bytes |
| `printf("%#-10.3o|", 5)`, before commit 5f1473c | `0005` | `005` | `Obeys`; here LCC's model was wrong and CompCert's interpreter is right (see below) |
| `13_globals_init.c` linked with `tests/audit/before.c`, a function that runs before `main` and stores into `g1` | status 68 | status 54 | `Caller`: the variables have their initial values when `main` starts |
| the entry address of the file set to `main` | as the text | another status | `Caller`: the C library is not set up |
| one bit changed in `.dynamic`, `.rela.dyn`, `.gnu.version_r`, the headers, or code of the start-up files (some of these copies) | as the text | another output or status | `Caller` |
| the writable segment of `15_printf` made read-only | as the text | another status | `Caller`; the program has no writable variable of its own, so the check on rights does not apply |

Of 39 other calls of `printf` with flags, widths, precisions, all integer lengths and all
floating-point conversions (`tests/audit/formats.txt`, one call per program), 37 print in
the process what the model prints, and for 2 the text has no value in the model, so
nothing is claimed.

**A defect of LCC found here.** `format_printf_value` (`LCC/Driver/Interp.lean`, function
`formatUnsignedInteger`) prints the alternate form of an octal number as a `0` in front of
the digits even when the precision already gives a leading zero: `%#.3o` of 5 is `0005`,
and `%#.0o` of 0 is empty. glibc and `ccomp -interp` print `005` and `0`. CompCert does
not have this defect; it affects `lcc -interp` and the model of `printf` in these
theorems. It is fixed in commit 5f1473c (the zero is added only when the digits do not
begin with one), with the case `octal` in `tests/frontend-defects.sh`; the row of the
table is the state before that commit.

**The changed images.** `RANDOM_COPIES=60 tests/audit-mutants.sh`, seed 1: the images of
`13_globals_init.c`, `15_printf.c`, `05_switch.c` and `18_float.c`, each `-pie` and
`-no-pie`, 1,023 copies in all. Each accepted copy ran in `bwrap` and was compared with the
evaluator's result for the text.

| change | refused | accepted, runs as before | accepted, runs differently |
| --- | --- | --- | --- |
| one bit in a function or variable of the program, at random | 470 | 10 | 0 |
| a byte in the middle of `main` | 8 | 0 | 0 |
| a byte in the middle of another function of the program | 4 | 0 | 0 |
| the first byte of a variable of the program | 18 | 2 | 0 |
| a letter in the name of an imported function | 2 | 0 | 0 |
| a byte of the linkage stub of an imported function | 2 | 3 | 0 |
| the writable segment made read-only | 2 | 0 | 6 |
| a byte of `_start` | 0 | 8 | 0 |
| the entry address set to `main` | 0 | 0 | 8 |
| one bit in a header or a section, at random | 41 | 417 | 22 |

The 12 accepted copies that were changed inside the program: 4 in the stored bytes of the
pointer variables `msg` and `gp` of a position-independent image, which the dynamic linker
replaces; 8 in an instruction of `main`, all of them another encoding of the same
instruction (a prefix bit that the instruction ignores: `48 83 ec 18` to `4a 83 ec 18`,
`44 8b 0d …` to `45 8b 0d …`; a scale without an index: `48 89 04 24` to `48 89 04 64`).
The three accepted stubs are in images of programs that import no function. The 36
accepted copies that run differently were all changed outside of the program: the entry
address (8), the rights of the writable segment (6), and at random `.dynamic` (7),
`.rela.dyn` (5), `.gnu.version_r` (3), `.dynstr` (1) and code of the start-up files (6).

**What the definitions are.**

- The machine is LCC's model of the processor (`Machine.step`), for the instructions that
  the compiler emits. It is not compared with a processor here; lane `machine` has tests.
- `Honest` and `Plain`: as in entry 1.
- `Performs` (`Calls/Perform.lean:17`) says that for every caller and every arena of free
  memory *there are* functions that obey the contract and with them the bytes return. That
  shows that the premise `Obeys` can be met. It does not say that the C library of the
  system obeys it, and the first four rows of the table show that glibc does not in all
  cases. The functions that exist are functions on machine states, not machine code.
- The result `r` is the value in `EAX` when `main` returns. The exit status of the process
  is its low byte, by the C library.

**Verdict: holds with caveats.** The statement about the bytes of the program's own
functions and variables is strong and was not broken by 10 changed texts and the changed
images. Read as "the linked executable does what the C text does", it is overstated:

1. it covers `main` from its first instruction to its return; the loader, the start-up
   code, constructors and the code after `main` are assumed (`Caller`);
2. imported functions are assumed to behave like LCC's model (`Obeys`); for `printf` with
   `hh`/`h` and for `write` that is not what glibc does, and the order of bytes on the
   descriptor is not that of the events when `printf` and `write` are mixed;
3. a failing `malloc` ends the claim (`Starved`);
4. the caveats of entry 1 about the source.

## 3. AArch64: from CompCert C to Asm and to expanded Asm

`LCC.AArch64.Compiler.transf_c_program_correct` (`LCC/AArch64/Compiler.lean:83`),
`separate_transf_c_program_correct` (line 90);
`LCC.AArch64.ExpandedCompiler.transf_c_program_correct` (`LCC/AArch64/ExpandedCompiler.lean:29`),
`compile_correct` (line 38); `separate_compile_correct` and `transf_c_units_correct`
(`LCC/AArch64/ExpandedLink.lean:147`, `165`).

**Statement.** These are CompCert's theorems for the AArch64 port. If
`Compiler.transf_c_program syms p = .ok tp`, there is a backward simulation from
`Csem.semantics p`, CompCert's semantics of the CompCert C program `p`, to
`Asm.semantics abi.kind rel tp`: every behaviour of the assembly program is one that the C
program has, or continues one in which the C program goes wrong. The `Expanded` forms end
at the instructions that are printed, with a stack of `N` bytes; the `separate` and `units`
forms are for several files compiled one by one and linked.

**The hypotheses and parameters.**

| Parameter | What it is | Instance |
| --- | --- | --- |
| `[ABI]`, `[CompilerOptions]` | Linux or macOS; flags | data only; `Pipeline.withOracles` (`LCC/AArch64/Pipeline.lean:58`) builds them from the command line |
| `[FreshIdentOracle]`, `[IfConversionHeuristic]`, `[BranchPredictionOracle]`, `[InliningOracle]`, `[EnumerationOracle]`, `[RegallocOracle]` | the untrusted parts of the compiler, as functions without any law | data only; the theorem holds for every choice, so also for those of `withOracles` |
| `[ExternalCalls]` | the meaning of external functions and inline assembly, with CompCert's `extcall_properties` | `SystemCalls.externalCalls` (`LCC/AArch64/SystemCalls.lean:200`), `Library.calls` (`LCC/AArch64/Cparser/ObjectModel.lean:457`) |
| `[StrategyDecisions (globalenv p)]` | decidability of two propositions of the C semantics, used to go from one evaluation order to all | `Complements.strategyDecisions` (`LCC/AArch64/Complements.lean:12`), classical, for every program |
| `rel : Asm.Relocation` | how an address splits into a high and a low part, with the law that they add up | `Asm.Relocation.ofLow` for every choice of the low part |
| `[Caller]` (expanded forms) | the return address of `main`, a number | `Caller.null`, `Machine.Elf.caller` |
| `transf_c_program … = .ok tp` | a computation | yes |
| `compile_correct` only: `N % 16 = 0`, `0 ≤ N`, `N ≤ max_unsigned`, and `FitsStack` | `FitsStack` (`LCC/AArch64/ExpandedBackend.lean:83`): no execution of the Mach program needs more than `N` bytes of stack, less the part kept for library functions | a real premise. It is not needed in `transf_c_program_correct`, where the compiler has checked a static bound from the call graph, nor in `transf_c_units_correct` |

`tests/Round3Audit.lean`, section 6, applies the theorems of `LCC/AArch64/PipelineProof.lean`
(`compile_refines`, line 134, and `expanded_refines`, line 139) with
`SystemCalls.externalCalls`, `Machine.Elf.caller` and `Relocation.ofLow fun _ _ _ => 0`: for
the compiler that `lcc-aarch64` runs, with its real oracles, the only premise left is that
the compilation succeeds.

**A real program.** The theorems start at a CompCert C program, so `gcc -E`, the parser and
the elaborator stand in front of them, unverified in this entry (entry 4 covers them for
part of C). `tests/aarch64-coverage.sh`, run here on all 84 programs of `tests/c` with the
small C library of `tests/aarch64-elf/include/start.h` in front: 80 get a file whose
theorem starts at CompCert C or earlier, 4 are refused (`a builtin function has no
expansion proof`: the four programs that define variadic functions).

**What the definitions are.** `Csem.semantics` is the port of CompCert's `Csem`, and
`Asm.semantics` that of `aarch64/Asm.v`; a backward simulation requires that the target has
an initial state when the source has one and that it does not get stuck, so a trivial
target semantics would not satisfy it. `FitsStack` does not hide the difficulty: it appears
only in the theorem that says so in its comment, and the two other ways are theorems of
their own (a static bound here, a run or a weaker conclusion in entry 4).

**Verdict: holds as summarised.** The usual limits of a CompCert statement apply and are
not hidden: it starts at CompCert C, it ends at a semantics of assembly with abstract
memory, and a C program that goes wrong is not constrained.

## 4. AArch64: from the raw text to a process on Linux

`LCC.AArch64.Integration.process_exact` (`LCC/AArch64/Integration/Process.lean:328`),
`process_linux` (`ProcessOverflow.lean:401`),
`Source.compileExecutable_correct` and `translateExecutable_correct`
(`SourceExecutable.lean:186`, `206`), `Source.translateAny_linux` and
`translateHeapAny_linux` (`AnyStack.lean:201`, `212`).

**Statement.** The compiler writes a static ELF file itself, without assembler, linker or C
library; the file contains `bl main` and the system call that ends the process.

- `compileExecutable_correct`: if `compileExecutable opts argv fuel N how env name source
  candidate temps = some (c, f, bytes, status)`, then the text returns some `(r, t)` whose
  outcome is "writes `bytes`, ends with `status`", and `Runs f N bytes status`
  (`SourceExecutable.lean:164`): a start state of the file `f` exists, and for every start
  state and all rights that include those of the file and `N` bytes of stack, the
  behaviours of the process that are possible with a kernel that writes every byte are
  exactly one: it writes `bytes`, one system call for each, and ends with `status`.
- `translateExecutable_correct`: the same without evaluating the text; the premise is then
  that the text returns.
- `translateAny_linux`: for texts without a static bound on the stack. For every page size
  and every `N`, if the file can be started with `N` bytes of stack, the margin `G` and a
  page (`Elf.startable`, a computation on the file), then every process writes `bytes` and
  ends with `status`, or writes the beginning of `bytes` and then faults below its stack.
  `translateHeapAny_linux` adds `malloc` and `free`, whose code is part of the file; the
  process may also end where the arena of one gigabyte is full.
- `process_exact` and `process_linux` are the same statements one level lower, for an
  expanded Asm program with exactly one behaviour.

**The hypotheses and parameters.**

| Hypothesis | What it is | Can it be met |
| --- | --- | --- |
| `[ABI]` | Linux or macOS conventions; the file is for Linux | data only |
| `compileExecutable … = some …` | a computation: the checks of entry 1 on the text, the evaluation of the text, the compiler of entry 3, the loader, the ELF writer, and a parse of the finished file | yes, by running `aarch64-source` |
| `how = .assumed → FitsStack …` | the stack premise of entry 3 | empty for `how = .bound` (a static bound) and `how = .run steps` (a run of the program before the stack is laid out); `tests/Round3Audit.lean` has the closed form `LCC.Audit.AArch64.executable` with no premise but the computation |
| `Elf.Started f N s` (inside `Runs`) | what the kernel has done when the process starts: the segments of the file are in memory, the program counter is the entry point, the stack pointer is a multiple of 16 with `N` bytes above every segment | `Runs.starts` is part of the conclusion (`Elf.started_exists`, `SourceExecutable.lean:49`); on the real files below `Elf.startable` evaluates to true |
| `Returns …`, `outcome r t = some (bytes, status)` (the forms without a run) | as entry 1; the events must be calls of `putchar` and at most one final `exit` | yes, by `observe` |

**A real program.** `tests/round3-audit.sh aarch64`:

    13_globals_init.elf: a start state exists with 65552 bytes of stack
    ok     13_globals_init.c: executable 65552, proved status 68; 1 executable files agree with gcc
    08_recursion.elf: a start state exists with 8388608 bytes of stack
    ok     08_recursion.c: executable 8388608, proved status 85; 1 executable files agree with gcc
    ok     hello.c: executable 65568, proved status 0; 1 executable files agree with gcc

`tests/c/13_globals_init.c` and `08_recursion.c` are unchanged files of the corpus; the file
for the first is 587 bytes. The emulator is Unicorn with the lane's set-up of a process
(`tests/aarch64-elf.py`), and the reference is a native build by gcc.

For all 84 programs, run here on this tree (`tests/aarch64-coverage.sh`, then `LIBRARY=1
MALLOC=1 tests/aarch64-executable.sh`): 61 are accepted from the raw text with a static
bound, 10 more for any stack (`translateAny`, 2 of them with `malloc`), 9 only from
CompCert C, 4 not at all. Of the 71 files from the raw text, 67 do in the emulator what the
native program does, 2 what CompCert's x86-64 code does, and 2 (47, 57) convert numbers
that do not fit and are not compared; none differs.

**What the definitions are.**

- The source: as entry 1, LCC's evaluator. For the corpus the text is not the program
  alone: it is `#include "start.h"` and then the program, where `start.h`
  (`tests/aarch64-elf/include`) is a small C library written in C on top of `putchar`. So
  `printf` is compiled and proved with the program, which is stronger than entry 2, where
  it is assumed; but the theorem is about the lane's `printf`, not that of a C library.
- External functions are `putchar` and `exit` only, and `malloc`/`free` in the heap forms.
- The process (`running`) is LCC's model: the decoder and `Machine.exec` for the
  instructions that the compiler emits, memory with rights, and three system calls. It was
  compared by the lane with Unicorn and with four Linux kernels in QEMU; here only the
  Unicorn runs above were repeated.
- "With a kernel that writes every byte" is in the statement (`possible_behavior writing`):
  a behaviour in which `write` fails is not described. There is one system call for each
  byte and no buffer, so the order of the bytes is that of the events.
- `outcome` cuts the events at the first `exit`, but `Returns` still asks the evaluation to
  end if `exit` returned. A text that calls `exit` and would not end after it has no case.
- There is no checker that accepts a file from elsewhere, so there is no image to change:
  the theorem is about the bytes that the compiler returns.

**Verdict: holds with caveats.** As a statement about LCC's process model it holds as the
lane summarises it, and no premise is left for programs with a static stack bound. The
caveats for a reader of "from raw C text to a Linux process":

1. the machine, the start of the process and the system calls are LCC's model, tested
   against emulators, not hardware;
2. programs that print do so through the lane's own C library in the text;
3. only terminating texts, with the source semantics of entry 1;
4. only `putchar`, `exit`, `malloc` and `free` from outside, and a kernel whose `write`
   succeeds.

## 5. ARM: from CompCert C to a process on Linux

`LCC.ARM.ExpandedC.build_backward` (`LCC/ARM/ExpandedC.lean:70`),
`LCC.ARM.Pipeline.executable_correct` (`LCC/ARM/Machine/Executable.lean:48`), and the
theorem for the files that `lcc-arm -static` writes today, `LCC.ARM.Pipeline.hosted_correct`
(`LCC/ARM/Machine/HostedExecutable.lean:140`).

**Statement.**

- `build_backward`: if `buildWith oracle size p = .ok tp`, there is a backward simulation
  from the CompCert C semantics of `p` to the expanded ARM assembly `tp` with `size` bytes
  of stack. It covers all configurations of the lane (ARMv6, v7-A, -R, -M, both byte
  orders, both float conventions).
- `executable_correct`: if `Pipeline.executable o size true s = .ok f` and `start` is a
  state with `A32.Elf.Started f size start`, there is a backward simulation from the C
  semantics of the program, with the low byte of the result as status, to the process that
  executes `f` from `start`: every behaviour of the process is one of the C program, or
  continues one in which the C program goes wrong.
- `hosted_correct`: the same for `Pipeline.hostedExecutable`, whose programs may call
  `putchar` and `getchar`; their code is in the file.

**The hypotheses and parameters.**

| Parameter | What it is | Instance |
| --- | --- | --- |
| `build_backward`: `[Upper.Conf]`, `[CompilerOptions]`, four oracle classes, `oracle : Linearize.Oracle`, `[Caller]` | configuration and untrusted parts, without laws | data only; `Caller.null`, `A32.Elf.caller` |
| `[Expanded.Offsets]` | where return addresses point, with two laws | `Expanded.positions` (`LCC/ARM/Expanded.lean:259`), `A32.byteOffsets` (`LCC/ARM/Machine/Position.lean:75`) |
| `[Upper.ExternalCalls]` | meaning of external functions, with CompCert's properties | `Upper.syscalls` (`LCC/ARM/Upper/Syscalls.lean:68`), `Upper.hosted` (`LCC/ARM/Upper/Services.lean:79`) |
| `Agree calls`, `calls.Ok` | the two descriptions of external calls agree, and the second has the properties | proved for the system calls: `Upper.syscalls_agree` (`Syscalls.lean:84`), `Events.syscalls_ok` (`LCC/ARM/Events.lean:810`); `Pipeline.run_stack_syscalls` (`LCC/ARM/PipelineProof.lean:109`) is the form without these premises |
| `executable … = .ok f` | a computation | yes; `executable_correct` and `hosted_correct` have no typeclass parameter |
| `A32.Elf.Started f size start` | as on AArch64: segments in memory, entry point, stack pointer a multiple of 8 with `size` bytes above every segment | the lane had no proof that such a state exists. `tests/Round3Audit.lean` proves `LCC.ARM.A32.Elf.started_exists`: it exists for every file whose segments are apart and below 2 GiB (`startable`), and `startable` evaluates to true on the two files below |

**A real program.** `tests/round3-audit.sh arm`, for `tests/c/13_globals_init.c` and
`03_if_while.c`, unchanged, preprocessed by clang and compiled by `lcc-arm -static -target
armv7a-eabihf -stack 65536`:

    13_globals_init.elf: a start state exists with 65536 bytes of stack
    ok     13_globals_init.c: the process ends with status 68, as the native program
    ok     03_if_while.c: the process ends with status 83, as the native program

`tests/arm-static.py` on the 84 programs for this target, run here: 28 pass with the stack
checked, 2 pass with the stack assumed (their theorem is `hosted_runnable`, which has a
premise about the stack), 44 are refused because they need `printf`, 5 because they need
another library function, 5 because they define variadic functions. None fails.

**What the definitions are.**

- The source is a CompCert C program (`Pipeline.Source`). Preprocessing by clang, LCC's
  parser and elaborator stand in front of the theorem and are not verified, as the lane
  says. This is the starting point of CompCert's own theorem.
- `lcc-arm -static` calls `hostedExecutable` (`ARMMain.lean`), not `executable`. The
  function of `executable_correct` is evaluated only inside `tests/ARMMachine.lean`, on
  programs written there. The two theorems have the same shape and the same premises.
- The process is the lane's model of ARM state (`A32.advance`) with rights for each
  address; a step that violates them does not exist, so a backward simulation says that a
  safe program's process never takes one.
- No file from elsewhere is accepted, so there is no image to change. The lane's test
  changes bytes of a finished file and the writer's own check notices (`tests/ARMMachine.lean`).

**Verdict: holds with caveats.**

1. It starts at CompCert C; "from C" is true in the sense of CompCert, not from the text.
2. The premise `Started` could not be shown to hold before; it can now.
3. The headline `executable_correct` is not the theorem of the driver's files; that is
   `hosted_correct`.
4. Programs must be complete without a C library: 30 of the 84 programs.
5. A32 words for little-endian ARM state only, in the lane's machine model.

## Not reached

- The lanes' statements below the headline ones were not audited one by one
  (`translateWriterImage_*` for functions that write memory, the AArch64 heap forms beyond
  their statements, `ARM.Pipeline.Units.*`).
- The processor models were not compared with other tools here; the lanes' comparisons
  (LLVM, GNU binutils, Unicorn, QEMU with four kernels) were not repeated except the runs
  quoted above.
- A wrong transcript of the preprocessor was not given to the checked preprocessor.
- Mutation at random was done for four programs and one seed.
