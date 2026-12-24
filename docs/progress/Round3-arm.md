# ARM: verified compilation from C to assembly and machine words

Continues [PostParity-arm.md](PostParity-arm.md). The verified ARM compiler
starts at CompCert C and ends at expanded assembly, the instructions that are
printed, and continues for complete programs to the words of an executable
file. It covers ARMv6, ARMv7-A, -R and -M, ARM and Thumb,
both byte orders, and the soft-float and hard-float calling conventions.
`lcc-arm` compiles preprocessed C files with it. Its object files are equal to
those of CompCert 3.17, with one known difference (`__builtin_bswap16`).

The sections are in reverse order: the newest is first, and each describes the
layer below the one before it.

## 2026-12-24: machine words and executables

Below expanded assembly there is now a machine that runs words from memory
(`LCC/ARM/Machine`, namespace `LCC.ARM.A32`), and a proof from the assembly to
it. For complete programs `lcc-arm -static` writes a Linux executable without
assembler, linker or C library, and the theorem is about the process that runs
this file.

* `Exec`, `Encoding`: 32 bits of memory are fetched, decoded and executed.
  Registers and memory hold bits; nothing is undefined and there are no blocks.
  `decode_encode` relates the encoder to the decoder.
* `Lower`: each instruction becomes a fixed number of words. Constants follow
  the instruction that loads them, behind a branch over them.
* `Program.machine_forward`, `machine_backward`: a loaded program behaves as its
  expanded assembly. `Loaded` says what must be in memory, `Faithful` what a
  library function must do.
* `Compiler.build_backward`, `compile_backward`, `buildUnits_backward`: composed
  with the compiler from C.
* `Data`, `Loader`: `load` places code and variables, and `load_launch` proves
  `Loaded` for every state with the program in memory and an aligned stack.
* `Image.image_correct`, `image_safe`: from the output of the front end to the
  machine, for complete programs.
* `Process`: a process in which every instruction comes from memory, also the
  start-up code `bl main; mov r7, #248; svc #0`. It has rights for each
  address: it stops at a load outside of the readable addresses, a store that
  changes other than the writable ones, and an instruction fetched from
  elsewhere than the text.
* `Elf`: a parser and a writer of static ELF files. What the proof uses is read
  back from the finished file by the parser, so the writer is not trusted.
* `Executable.executable_correct`: if `executable o size true s = .ok f` and the
  kernel starts `f` as `Elf.Started` says, then every behavior of the process
  is one that C allows, with the low byte of the result as the exit status, or
  continues one in which C goes wrong. `executable_safe` is the form for safe
  programs, `executable_runnable` the one without the check of the stack.

* `Units.executable_correct`: the same for a program of several C files, each
  compiled by itself. If they link, the process behaves as the CompCert C
  program that they link to. `Units.executable` refuses files that do not link.
  `Units.executable_safe` is the form for safe programs.

Division by a variable has no instruction in ARM state on these processors.
Seven words divide in double precision (`Division`), and `Quotient` proves that
truncation of the rounded quotient is exact for all 32-bit operands. So the
code needs no `__aeabi_idiv`.

### The runtime library

CompCert calls functions of its runtime library for operations on 64-bit
integers that 32-bit ARM has no instructions for. Images and executables have
their own machine code for all fifteen of them (`Stubs`), and it is proved:

* `Walk`: runs of small pieces of code. `Does t code n post` says that the code
  returns after `n` steps, keeps what the calling convention protects, and does
  `post`.
* `Shifts`: `shiftLeft_does`, `shiftRight_does`, `shiftSigned_does`.
* `Products`: `highUnsigned_does`, `highSigned_does`.
* `LongDivision`: `quotientUnsigned_does`, `remainderUnsigned_does`,
  `quotientSigned_does`, `remainderSigned_does`, by 64 rounds of shift and
  subtract without a branch in the round.
* `Conversions`: `longToDouble_does`, `longToSingle_does`. Conversion to single
  precision rounds once. The proof uses the round-to-odd lemmas of CompCert.
* `Truncation`, `ToInteger`: `doubleToLong_does`. The number is divided into two
  halves, and both steps are exact.
* `Runtime.stub_does`: each function computes what CompCert's builtin of its name
  means, in both calling conventions. `runtime_faithful`: so the library is
  `Faithful`. `alone_backward`: with the code in memory, nothing outside of the
  program is needed. `Loader.load_stocked`: the loader puts it there.

The theorems about images and executables have no premise about these functions.

### Limits

* Little-endian, and A32 words only. Files for Thumb targets are refused, and so
  are images for processors that divide with an instruction.
* Refused instructions: every builtin that is left in the code (volatile
  accesses, annotations, inline assembly) and barriers.
* The program must be complete and use nothing from outside but the runtime
  functions above, so it has no input or output beside the exit status, and no
  C library.
* The words are those of `lowerFunction`, not what an assembler makes of the
  printed text. The two are related only by tests.
* Memory is flat and sequential, without caches.
* `Elf.Started` states what is assumed of the kernel: segments in memory with
  their rights, an aligned stack pointer with room below it, entry in ARM state.
* The front end up to CompCert C is not verified. For several files this
  includes the choice of identifiers: the same name must have the same
  identifier in every file, and a private name one of its own.
* Files link as CompCert C programs. That is stricter than C: the types of a
  variable must be the same in all files, so `extern int x[];` does not link
  with `int x[2];`, and a `struct` tag must mean the same everywhere. Several
  files need `-stack`, thus no recursion.

### Checks

    lake env lean tests/ARMMachine.lean          # passes
    COMPCERT_ROOT=... python3 tests/arm-static.py -target ... tests/c/*.c tests/arm/{units,division.c,longlong.c,conversions.c}

`tests/ARMMachine.lean` compares encodings with LLVM's, runs images and
executables in Lean on four targets, changes bytes of a finished file, which the
check notices, links three files in all orders, and prints the axioms of 27
theorems: `propext`, `Classical.choice`, `Quot.sound`.

`tests/arm-static.py` loads the files into an emulator as the kernel does, with
garbage in the registers and the rights of the segments, and compares the exit
status with that of clang -O0. Of 84 programs on each of four targets
(armv7a-eabihf, armv7a-eabi, armv6-eabi, armv7r-eabihf) 30 pass, two of these
with a stack that is assumed. None fails. The others are refused: 44 need
`printf`, 5 other functions from outside, 5 define variadic functions.
Four more programs pass on the four targets. `tests/arm/division.c` compares
division and remainder with long division for 3000 random pairs and all pairs of
eight extreme numbers. `longlong.c` and `conversions.c` do the like for the
runtime functions, and `units` is a program of three files, linked in two
orders.

At the end of the round, all of the following were run again: the root build,
the nine Lean tests of ARM, `arm-run.py` on ten targets (780 pass, 40 with
`-fallback`, 20 undefined, none fails), `arm-upstream.py` (2850 pairs equal, 30
equal but for `__builtin_bswap16`, 50 refused by both, none differs),
`arm-semantics.py` on two Thumb targets (35965 instructions, none wrong),
`arm-smoke.sh` (288 calls) and `specialise.py arm_upper --check`.

### Next steps

1. Input and output of executables: system calls `write` and `read` as external
   functions with events in `Process`, as lane aarch64-back has them, and then a
   `printf` in C as one more file. This would open the 44 refused programs that
   need `printf`, as soon as step 2 is done.
2. Definitions of variadic functions in the verified expansion: `va_start` and
   the register save area. Now they have only the guarantee of `AsmC`.
3. Thumb words: an encoder and `lowerFunction` for Thumb-2, for ARMv7-M.
4. Volatile accesses and barriers in machine words.
5. Front end: the theorem starts at CompCert C. The other lanes' work on the
   elaborator and `C2C` is for 64-bit targets.

## 2026-12-24: C and the compiler `lcc-arm`

`ExpandedC` (ExpandedC.lean) puts the passes from CompCert C to Cminor
(SimplExpr, SimplLocals, Cshmgen, Cminorgen) in front:

* `compile_backward`: every behavior of the expanded assembly is one that C
  allows, for some evaluation order, or continues one in which C goes wrong.
  Premises: `Agree calls` and `calls.Ok` about external functions, and `Runnable`
  about complete programs (see "expanded assembly");
* `build_backward`, `build_improves`, `build_safe`: the same without
  `Runnable`, for complete programs without recursion and a given stack size;
* `separate_correct`, `buildUnits_correct`: units compiled one by one.

`AsmC` (AsmC.lean) is the theorem of CompCert itself, which ends at assembly
before the expansion of frames, builtins and argument copies:
`compile_backward`, `compile_improves` and `separate_correct` for every
success of the compiler. No condition on functions, recursion or `main`
remains, and definitions of variadic functions are included.

### The driver

    lcc-arm [-target MODEL-ABI] [-marm|-mthumb] [-stack BYTES] [-fallback]
            [option ...] FILE.i [-o FILE.s]

`Pipeline.run` is the whole compiler after the C front end, with its options and
oracles. PipelineProof.lean states what holds for the text that it returns:

* `run_stack_correct`: with `-stack N`, for complete programs without
  recursion. `run_stack_syscalls` is the instance in which each call of an
  external function is an event; it has no premise beside success;
* `run_correct`: without `-stack`, with the premise `Runnable`;
* `run_unverified`: a file outside of the verified expansion is refused.
  With `-fallback` it is compiled as CompCert does it, with a warning, and
  the theorem of `AsmC` holds for the program before expansion.

Not verified are the front end up to CompCert C (parser, elaborator, the
passes on C and `C2C`), `Inline.render` (the text of block copies and volatile
accesses), the printer, the assembler and the linker.

The printer places constants as CompCert does, in pools between functions and,
in long functions, inside. `Constants.expandProgram_placed` (Constants.lean)
proves for each success that only pools are added, labels are distinct, each
load has its constant ahead and in range, and no execution runs into a pool.
Thumb code uses the short forms of some instructions, which set the flags;
`setsFlags_undefined` proves that the semantics leaves the flags undefined
after them.

### Optimizations

`Middle.optimize_sound`: Tailcall, Inlining, Renumber, Constprop, CSE, Deadcode
and Unusedglob, in the order of CompCert and with its switches. Constprop,
CSE and Deadcode use ARM versions of value analysis, `ConstpropOp`, `CombineOp`
and `NeedOp`, with their proofs.

### Checks

    lake build LCC                              # passes
    lake env lean tests/ARMC.lean               # passes, 23 guards
    python3 tools/specialise.py arm_upper --check
    COMPCERT_ROOT=... tests/arm-run.py -target ... tests/c/*.c
    COMPCERT_ROOT=... tests/arm-upstream.sh && COMPCERT_ROOT=... tests/arm-upstream.py
    COMPCERT_ROOT=... tests/arm-semantics.py

`tests/ARMC.lean` compiles C programs for four configurations, runs the
expanded assembly in Lean and checks the results, the bound on the stack,
the refused programs and the printed text.

`tests/arm-run.py` compiles each program of `tests/c`, links it with
CompCert's runtime and a small C library, runs it in the emulator Unicorn, and
compares output and status with the same source compiled by clang, or by
CompCert where clang refuses it. Results for ten targets (84 programs each):
780 pass, 40 pass with `-fallback`, 20 are not judged and none fails. The 20
are `15_printf` and `51_miniprintf`, which read a `long long` constant as a
`long`; that is undefined with a 32-bit `long`.

`tests/arm-upstream.py` compiles each program with `lcc-arm` and with CompCert
3.17, and compares the assembled objects: code, data and relocations. For
`tests/c` and CompCert's own tests (`regression`, `c`, `compression`,
`raytracer`, `spass`), 293 programs and ten targets: 2850 pairs are equal,
30 are equal except for `__builtin_bswap16`, 50 are refused by both compilers,
and none differs. 110 of the equal ones need `-fallback`: they define variadic
functions, or have a function that ends without `return`. CompCert's
`rev16` for `__builtin_bswap16` is only right for arguments below 2^16, which
the semantics does not say, so `lcc-arm` uses `rev` and a shift.

This comparison found differences that no other test had shown. Two of
them are in the shared sources and only matter on a 32-bit target or with
an option: the register allocator numbered the halves of a 64-bit value in a
different order from OCaml's (correct code, other registers), and
`-fstruct-passing` numbered its new variables from 1, so that a new `_res`
could be the global variable `_res` of the program (wrong code; lane
aarch64-front found it first). The ARM copies are corrected by
`tools/specialise_arm_upper.py`; the x86-64 sources are unchanged.

`tests/arm-semantics.py` compares the semantics of the instructions, on which
the theorems rest, with the emulator. `tests/arm/Semantics.lean` makes random
instructions and states, and prints the assembly text and the state after
`Expanded.exec`. The text runs in Unicorn from the same state. Everything that
the semantics defines must agree: core registers, halves of D registers, flags
and memory. Also tested are parts that the theorems trust: the text of block
copies, volatile accesses and reversed subtraction (`Inline.render`), and
CompCert's library for 64-bit integers against `EF_runtime`. Jumps, calls and
the frame instructions are left to `arm-run.py`. After the corrections below,
20000 cases for each of seven targets agree (little and big-endian, ARM and
Thumb, v6, v7-A, v7-R and v7-M).

### A flag of `cmn` in CompCert 3.17

The test found one error. CompCert's `Asm.v` gives `cmn a, b` the flags of
`cmp a, -b`. The processor sets others when `b` is 0 (carry) and when `b` is
0x80000000 (overflow). CompCert never emits `cmn` with these two constants,
because both are immediates of `cmp`, so its code is right, but the semantics
is not. Here `Pcmn` has the flags of the addition (`addFlags`, AsmEval.lean), and
the proof of the conditions needs the reason why the two cases do not occur
(`addFlags_neg`, ConditionProof.lean).

## 2026-12-24: Cminor and RTL

`ExpandedCminor` (ExpandedCminor.lean) puts instruction selection, RTL
generation, Tailcall, Inlining, Renumber and Unusedglob, and `ExpandedRtl`
(ExpandedRtl.lean) register allocation, in front of the backend for LTL. In
both files, for every success of the compiler:

* `compile_forward`, `compile_backward`: simulations between the source and
  `Expanded.semantics` in both directions, with the premise `Runnable`
  (`main`, external functions and stack, as above);
* `build_forward`, `build_backward`, `build_same_behaviors`: the same without
  that premise, for programs without recursion;
* `separate_correct`: units compiled one by one link, and the result
  simulates the linked source. `ExpandedCminor.buildUnits` also checks the
  conditions on the linked program (`buildUnits_correct`).

The result of separate compilation from Cminor is not the compilation of the
linked source, because Inlining and Unusedglob see one unit. The premises
about external calls are `Agree calls` and `calls.Ok`: functions defined
elsewhere mean the same in the two models of memory and satisfy
`ExternalOk`. `Upper.syscalls_agree` and `Events.syscalls_ok` prove them when each
such call is an event.

Register allocation is checked translation validation: `Allocation` checks
each answer of the allocator (`Regalloc`, ported and not trusted), and
`Allocproof.transf_program_correct` covers every answer that the check accepts.
Which calls are inlined, which branch falls through and where conditional
moves replace branches are also left to functions that need no trust.

Selection asks for declarations of the 64-bit runtime helpers
(`__compcert_i64_sdiv` and so on), as CompCert does. Their meaning is that of
`EF_runtime`: the functions of the runtime library are an assumption.

### How the passes above LTL are ported

The files in `LCC/Common` and `LCC/Backend` are fixed to 64-bit pointers.
`LCC/ARM/Upper` contains their 32-bit instance: memory, values, global
environments, linking, events, builtins, simulations, and the passes with
their proofs. `tools/specialise.py arm_upper` generates it from the x86-64 files
with the edits listed in `tools/specialise_arm_upper.py` and the patches in
`tools/arm_upper`. `--check` compares with the committed files. The script
is not trusted: the kernel checks the outputs.

Written by hand for ARM are `Op`, `Conventions` and `Builtins1`,
the smart constructors `SelectOp` with their
proofs (`SelectOpproof`), `SelectLong`, and in `tools/arm_upper/SplitLongproof.lean` the
proofs for 64-bit operations in pairs of registers, which are vacuous
on a 64-bit target. The platform builtins of ARM have no operator, as in CompCert.

The backend has its own memory, environments and events. `Upper/Bridge*.lean`
connect the two: `Bridge.external_call_mem` (a call that has a meaning above has
the same below), `Bridge.Ltl.forward` (LTL above and below), and
`Bridge.link_eq` (linking).

Debugvar, which runs with `-g`, is not ported.

### Checks

    lake build LCC                              # passes
    lake env lean tests/ARMRtl.lean             # passes, 14 guards
    lake env lean tests/ARMCminor.lean          # passes, 47 guards
    python3 tools/specialise.py arm_upper --check
    LEAN_JOB=../lean-job tests/arm-smoke.sh     # 288 emulated calls pass

`tests/ARMCminor.lean` compiles Cminor programs for four configurations with
and without inlining, runs the expanded assembly and compares the results:
division by constants, 64-bit arithmetic, shifts and comparisons, floating
point, stack memory, a jump table, conditional moves, calls with arguments
in memory, two linked units, and refused programs. `tests/ARMRtl.lean` runs
RTL and expanded assembly and includes a broken register allocator, which the
check finds.

## 2026-12-24: Stacking and the composed backend

`Stacking.transf_program_correct` (StackingCorrect.lean): every Linear
program that the Stacking pass accepts is simulated by its Mach
translation. All instructions, calls, tail calls, returns, builtins,
external calls and function entries are covered. There is no assumption on
the program beyond success of the pass, which includes the executable
typing check.

`LinearBackend.compile` (LinearCorrect.lean) runs Stacking and Asmgen. For
every success:

* `compile_forward`, `compile_backward`: simulations between
  `Linear.semantics` and `Asm.semantics` in both directions;
* `behavior_improves`, `same_behaviors`: the corresponding statements about
  observable behaviors, with divergence and infinite reactive traces;
* `separate_correct` (LinearLink.lean): units compiled one by one link to
  the compilation of the linked source, with the same simulations.

`LinearBackend.check` (LinearRun.lean) compiles a program and runs the
source. `check_correct`: if it returns a number, the source and the assembly
have exactly one behavior, terminating with that number. Running out of
steps, builtins and external calls all give no answer.

## 2026-12-24: LTL

`LtlBackend.compile` (LtlBackend.lean) puts Tunneling, Linearize and
CleanupLabels in front. `LtlBackend.verified` is the composed result, and
`compile_forward`, `compile_backward`, `same_behaviors` and
`separate_correct` state it for each program. `LtlBackend.check` and
`check_correct` compile and evaluate LTL programs as above.

* `Tunneling.transf_program_correct`: equal registers and memories, since no
  ARM condition or jump table destroys a register.
* `Linearize.transf_program_correct` holds for every order of the blocks
  that the check accepts. `compileWith` takes the order as an argument;
  `compile` uses CompCert's (Linearizeaux.lean), which is not trusted.
* `CleanupLabels.transf_program_correct` has no premise.
* Debugvar, which CompCert only runs with `-g`, is not ported for ARM.

`Verified` (Verified.lean) collects what a path to assembly must provide:
forward simulation, receptiveness of the source, equal symbols, and
commutation with linking. Backward simulation, behaviors and separate
compilation are derived from it once, and `Verified.pass` and
`Verified.total` add a pass in front.

### Premises

The semantics of external calls is a parameter `ext`. The theorems ask for
`ExternalOk ext` (ExternalProperties.lean), the part of
`Events.extcall_properties` that the proofs use: typed results, compatibility
with memory extensions and memory injections, receptiveness, determinacy and
at most one event. The target is the assembly model of Asm.lean.
`Pallocframe`, `Pfreeframe`, the argument copies and builtins are expanded
later, by Asmexpand. The next section covers this step.

## 2026-12-24: expanded assembly

`Expanded.semantics cfg ext size` (Expanded.lean) runs the code after
Asmexpand. There is one stack block of `size` bytes, allocated before `main`.
No instruction allocates or frees memory and the pseudo-instructions for
frames have no meaning. Calls follow the physical convention: before
expansion a D register holds one value, afterwards the odd S registers and
the core registers carry arguments and results as well.

Verified are, for every success of the compiler and every `ExternalOk ext`:

* `ExpandedBackend.compile_forward`, `compile_backward`,
  `behavior_improves`, `same_behaviors` (ExpandedBackend.lean): between
  `Linear.semantics` and `Expanded.semantics`, both ways;
* `ExpandedLtl.compile_forward`, `compile_backward`, `same_behaviors`
  (ExpandedLtl.lean): the same from LTL;
* `separate_correct` in both: units compiled one by one link to the
  compilation of the linked source, with the same simulations;
* `ExpandedLtl.compile_eq`: the printed code is that of the compiler without
  the checks below, see "Builtins".

These have two premises about the program. `complete` is a check on the linked
program: `main` returns an integer, and the convention keeps the arguments
and the result of each external function. `StackBound` says that no run has
more than `size` bytes in its frames. `ExpandedBackend.build` and
`ExpandedLtl.build` replace both by checks: `StackNeed.bound` computes a bound
for programs without recursion, and `StackNeed.fits` proves it. A call
through a register counts as a call of every function with its signature.
`build_forward`, `build_backward` and `build_same_behaviors` have no premise
beside `ExternalOk ext`.

The proof has four steps.

| Step | Modules | Theorem |
| --- | --- | --- |
| Linear does not see the convention | Passing, Kinds, KindsProof | `Kinds.program_correct` |
| Stacking, for any convention and any address of the first frame | StackingCorrect | `Stacking.correct_for` |
| all frames in one block | OneStack, OneStackProof, StackNeed | `OneStack.program_correct` |
| Asmgen and Asmexpand together | Flat, FlatPlain, FlatPaths, FlatSteps, FlatProof, ExpandedLayout, ExpandedFrame, ExpandedCopies, ExpandedReplay, ExpandedArith, ExpandedCopy, ExpandedInline, ExpandProgram | `Flat.expansion_correct` |

The semantics has a parameter `Offsets`: which number a call saves as the offset
of its return address, and which instruction such a number stands for. The
default instance is the position of the instruction, as in CompCert's `Asm.v`.
All theorems hold for every instance, so also for offsets in bytes, which the
machine has. `PipelineProof` uses the default.

The last step replays the Mach to Asm simulation for each instruction and
adds the frame operations and copies, because one step of assembly before
expansion has no counterpart when the frames share a block.

### What the compiler refuses

`ExpandedBackend.compile` refuses functions for which the simulation is false
or not proved:

* **Values that the convention loses.** Expansion packs arguments into the
  registers of the EABI. A register that holds no argument may be overwritten,
  and a double that is passed as a single does not come back. In
  `tests/ARMExpanded.lean`, `leakDouble` returns 4 before expansion and gets
  stuck afterwards. `Kinds` rejects a function that reads such a register. The
  kinds of the registers at labels come from an untrusted analysis. The kind
  of an argument or a result is that of its type in the signature, also under
  the hard-float convention, where F0 is not copied. Code from
  a register allocator that respects the calling convention passes.
* **Tail calls to a function that returns its result elsewhere.** This is a
  defect of CompCert 3.17 on hard-float targets, see below.
* **Definitions of variadic functions** (calls of external ones are covered)
  and `va_start`. In CompCert the arguments after the named ones do not exist
  for the semantics: a call that passes them to a function of the program goes
  wrong.

A function that is not `void` but can end without `return` is refused by the
first rule, since the caller would get a register that nothing has set.

### Builtins

`Inline.lower_function` (Inline.lean) expands builtins into instructions
that have a semantics. `Expanded.inline_run` (ExpandedInline.lean) proves for
each of them that the code has the effect of the call:

* 64-bit addition, subtraction, negation and multiplication of 32-bit words,
  byte swaps, square roots, `__builtin_unreachable`;
* block copies of every size and alignment, small ones and the loop
  (`Expanded.memcpy_run`);
* volatile loads and stores: the computation of the address, and an access
  that is an event;
* annotations, annotated values and inline assembly.

Four kinds of code have no meaning in the values of this model, so the
semantics has its own instructions and `Inline.render` gives their text.
`expandFunction` accepts a function only if the rendered text is the output of
`Asmexpand`. That the text keeps the meaning is an assumption, like the
printer:

* A block copy loads and stores words that may be partly undefined. `Pcopy`
  and `Pcopy_p` move bytes.
* A volatile access is an event with an address and a value. It is printed as
  loads and stores.
* Thumb-2 has no `rsc`. `Asmexpand` negates with `mvn` and `adc` and relies on
  `mvn` keeping the carry, which the model of `mvn` forgets.
* `clz` and `ctz`, accesses in reversed byte order and barriers have no
  semantics in CompCert. In the theorems they are calls of external functions,
  which mean what `calls` says, and lose the flags like a call.

`__builtin_bswap16` is `rev` and a shift. With `rev16`, as in CompCert, the
simulation is false: the semantics takes the argument modulo 2^16, so
`bswap16(0x10000)` is 0, but `rev16` swaps the bytes of both halfwords and gives
0x01000000. The C type of the parameter is `unsigned short`, so callers
normally pass a smaller value, but nothing in Mach says so.

### External calls

The theorems have the premises `ExternalOk ext` and `Events.Known cfg ext`: the
second says that block copies, annotations and known builtins mean what they
should. `Events.external_call cfg calls` (Events.lean) satisfies both
(`external_ok`, `external_known`). It is `Events.external_call` of CompCert for
ARM: volatile accesses, malloc, free, block copies, annotations and the known
builtins (Builtins.lean) are defined, and `calls` is the meaning of the other
external functions and of inline assembly. `Events.syscalls` is an instance.
`ExpandedLtl.events_forward`, `events_backward` and `events_same_behaviors`
state the results for this semantics.

Two conditions differ from CompCert. An event may name a global only if its
block has one name; global environments satisfy this (`globalenv_names`),
CompCert requires it of every symbol environment. A block copy does not cross
the end of the address space.

### A defect of CompCert 3.17 on armhf

    double vf(int n, ...);
    double f(void) { return vf(1, 2); }
    double g(void) { return f() + 1.0; }

The Tailcall pass turns the call in `f` into a jump, since the result types of
`f` and `vf` are equal. A variadic function returns a double in R0 and R1 even
under the hard-float convention, and expansion adds the copy to D0 after a
call but not after a tail call. So `f` ends in `b vf`, and `g` reads D0, which
the convention does not define at that point. (No wrong result was observed:
both CompCert and clang compute the value in D0 before they move it to R0 and
R1, so D0 usually still holds it.) The output of an unmodified CompCert 3.17 for
`armv7a-eabihf` shows this. The proof of CompCert ends before expansion, so
its theorem is not contradicted. `OneStack.checkInstr` requires equal result
registers at tail calls.

### Modules

| Module | Content |
| --- | --- |
| Injection | 32-bit pointer injection of values, bytes and memories |
| Separation, GlobalsProof | separation assertions, initial memory, external calls |
| EvalInject, OpTyping | operators, addressing and builtin arguments under an injection; operator types |
| Lineartyping | the typing invariant of Linear executions |
| StackingFrames, StackingEntry | the frame assertion, function entry and exit with callee-saved registers |
| StackingStacks, StackingSim, StackingCorrect | the call stack, one lemma per instruction, the simulation |
| Backward | forward to backward simulation, for any relation between competing traces |
| LinearCorrect, LinearExec, LinearRun | the composed theorems and the evaluator |
| Linking, LinearLink | program linking, separate compilation |
| Transform | global environments and initial memories under a function-wise pass |
| LTL, LtlExec, Evaluator | LTL semantics and its evaluator |
| Tunneling, Linearize, LinearizeProof, Linearizeaux, CleanupLabels | the passes from LTL to Linear |
| Verified, LtlBackend | composition of passes, the LTL backend |
| Expanded, ExpandedRun, ExpandCheck | semantics of expanded assembly, its evaluator, checked runs |
| Builtins, Events | the known builtins, a semantics of external calls |
| Inline | expansion of builtins, and its text |
| ExpandedBackend, ExpandedLtl | the composed results down to expanded assembly |

`Backward` repeats the construction of `Common/Smallstep` with the trace
relation as a parameter. The common version uses `Events.match_traces`, in
which a global address has the type of a 64-bit integer. With it, the
embedding of ARM traces into common traces would be neither receptive nor
determinate for an external call that returns an address.

`Linking` views an ARM program as a common program whose variable
information is the ARM initializer, so the common linker and its proofs are
reused. Only the linking of initializers is new, because an address takes
four bytes.

### Checks

All commands go through `lean-job`.

    lake build LCC                              # passes
    lake env lean tests/ARMStacking.lean        # passes, 46 guards
    lake env lean tests/ARMLtl.lean             # passes, 24 guards
    lake env lean tests/ARMExpanded.lean        # passes, 64 guards
    lake env lean tests/ARM.lean                # passes, 148 guards
    LEAN_JOB=../lean-job tests/arm-smoke.sh     # 288 emulated calls pass

`tests/ARMStacking.lean` runs Linear programs and the generated assembly
with independent interpreters for four configurations (soft and hard float,
both byte orders, ARM and Thumb) and compares the results. The calls pass
integers, doubles, singles and 64-bit pairs in registers and on the stack,
directly and through a register, and keep live values in callee-saved integer
and floating-point registers and in a stack slot. Other programs cover loops,
byte order, stack and global addresses, jump tables, tail calls, a 64-bit
result, and linking of separately compiled units. The axioms of the main
theorems are printed: `propext`, `Classical.choice` and `Quot.sound`.

`tests/ARMLtl.lean` does the same for LTL: chains of branches, conditional
branches with one destination, unreachable blocks, loops, jump tables,
recursion, tail calls, refused block orders, and two linked units.

`tests/ARMExpanded.lean` runs the programs of `tests/ARMStacking.lean` in
Linear and in expanded assembly and compares the results, checks that the
verified compiler accepts them with a stack of exactly the computed size and
refuses less, and that it refuses the leaks, variadic definitions and results
of a wrong type.
For builtins it also runs the printed code: 64-bit operations for all
overlaps of operands and results, block copies of 16 sizes and alignments in several
register choices against byte-wise copies, and volatile accesses at five
kinds of addresses. The exception is negation in Thumb-2, whose text the
model cannot run.
