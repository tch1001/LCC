# ARM: verified compilation from C to assembly and machine words

Continues [PostParity-arm.md](PostParity-arm.md). The verified ARM compiler
starts at CompCert C and ends at expanded assembly, the instructions that are
printed, and continues for complete programs to the words of an executable
file. It covers ARMv6, ARMv7-A, -R and -M, ARM and Thumb,
both byte orders, and the soft-float and hard-float calling conventions.
`lcc-arm` compiles preprocessed C files with it. Its object files are equal to
those of CompCert 3.17, with one known difference (`__builtin_bswap16`).
Executables can write and read bytes, and the calls are events of the process.
Which theorem covers which output of the driver is in the first table below.

Suspected defects of CompCert 3.17 are under [Upstream findings](#upstream-findings)
near the end. Nothing was reported to anybody.

The sections are in reverse order: the newest is first, and each describes the
layer below the one before it.

## 2026-12-29: volatile accesses, the theorem of each mode, plans for Thumb words and the front end

### Which theorem covers which output of `lcc-arm`

| what the driver is asked for | what it calls | theorem about the result |
|---|---|---|
| `lcc-arm FILE.i` (assembly text) | `Pipeline.run` | `ExpandedC.compile_backward` (`LCC/ARM/ExpandedC.lean`, line 60), or `build_backward` (line 70) with `-stack N`: from CompCert C to expanded assembly. The text that is printed, and the assembler and linker that read it, are outside. With `-fallback` and a warning the expansion is not verified either. |
| `lcc-arm -static -stack N FILE.i -o F` | `Pipeline.hostedExecutable o N true` | `Pipeline.hosted_correct` (`LCC/ARM/Machine/HostedExecutable.lean`, line 169) and `hosted_safe` (line 191): from CompCert C to the process that Linux starts from `F`. |
| `lcc-arm -static FILE.i -o F` without `-stack` | `Pipeline.hostedExecutable o 0x100000 false`, with a warning | `Pipeline.hosted_runnable` (line 179). Its premise `Runnable`, that 1 MiB of stack is enough, is not checked. |
| `lcc-arm -static -stack N A.i B.i ... -o F` | `Pipeline.Units.hostedExecutable` | `Pipeline.Units.hosted_correct` (line 326) and `hosted_safe` (line 349), about the CompCert C program that the files link to. |
| any of the three `-static` rows, with the warning about volatile variables | the same function on `s.settled` | the same theorem about another program: see "Volatile variables of a process" below. |

`Pipeline.executable_correct` (`Machine/Executable.lean`, line 48) and
`Pipeline.Units.executable_correct` (`Machine/Units.lean`, line 227) are about
files without `putchar` and `getchar`. They are still proved, but since
24 December the driver writes no such file: every file of `-static` is one of
`hostedExecutable`, and its theorem is `hosted_correct`.
`Pipeline.image_correct` (`Machine/Image.lean`, line 121) is about code at an
address without a kernel; no mode of the driver uses it.

The premise `Elf.Started` of the theorems about files can be met for every
file that `-static` writes. `Pipeline.hosted_startable`
(`HostedExecutable.lean`, line 153, and line 320 for several files): if `hostedExecutable o size check s = .ok f`, there
is a state `start` with `Elf.Started f size start`. It is a checked
validation: `hostedExecutable` returns the file of `hostedFile` only if
`Elf.startable f size` holds (`Machine/Elf.lean`, line 274), a computed check
that the segments are apart and end at least `size` bytes below the highest
aligned address, and `Elf.started_exists` (line 306, written by the
integration lane, moved here and stated with this bound) builds the state.
The bound is not an extra restriction: `Elf.started_room` (`Elf.lean`,
line 320) shows that every file with a `Started` state satisfies it, so a
file that the new check refuses for its stack had a theorem that said
nothing. That the segments are apart is more than a start state needs (equal
bytes could overlap); the writer puts the data after the text, and this is
checked for each file, not proved for the writer. The 360 runs of
`tests/arm-static.py` are accepted as before. In a probe of stack sizes the
new check never was the one that refused: the layout of `build` refuses a
stack that does not fit first (a stack of 2^32 - 132096 bytes is accepted,
one of 2^32 - 131072 is not), so the check is the route of the proof and no
new limit for a user.

`Pipeline.hosted_process` (`HostedExecutable.lean`, line 381, and
`Pipeline.Units.hosted_process`, line 366, for several files) says both in
one statement, with the result of the pipeline as its only hypothesis: if
`hostedExecutable o size true s = .ok f`, then a state `start` with
`Elf.Started f size start` exists, and for every such state
`BackwardSimulation (A32.status (semantics s.whole)) (conversing o f size s start)`.
What is assumed is then only in the definitions: `Elf.Started` for what Linux
does with the file, and `conversing` for the processor and the kernel.

### Volatile accesses to memory

CompCert compiles a read or a write through a volatile type to the builtin
functions `EF_vload` and `EF_vstore`. In the semantics the access is an event
if the address is in a volatile global variable, and an ordinary load or
store otherwise. The machine had no words for these builtins, so every
program with a `volatile` object was refused. Now:

* `A32.builtinWords` (`Machine/Lower.lean`, line 197) gives one load or store
  instruction for an access of 8, 16 or 32 bits or of a `float` or `double`,
  at a register or a register plus a constant, and two instructions for a
  64-bit integer (`longLoad`, line 164): the low word at the lower address,
  and of two loads the one last whose result is the base register. A
  volatile `_Bool` has no words.
* `A32.volatile_step` (`Machine/Volatile.lean`, line 419), a semantic proof:
  if no global variable of the program is volatile (`Calm`), a step of
  `EF_vload` or `EF_vstore` in expanded assembly has no event and is the run
  of these machine instructions. For 64-bit integers it uses `long_load`
  (line 229) and `long_store` (line 351). They do not split the access in
  the memory model of CompCert: `MemRel.loadL` (line 153) reads the two
  words from the eight bytes that stand for the value in the memory of the
  machine, and `MemRel.storeL` (line 293) with `write_halves` (line 344)
  shows that two stores of a word write the eight bytes of the value. Between
  the two stores the machine is in a state that corresponds to no state of
  the assembly program; the run is one step of the simulation.
* The loader checks the premise: `A32.quiet` (`Machine/Loader.lean`, line 86)
  demands that the code has no builtin or that no global variable is
  volatile. `Loaded.calm` carries it to `A32.simulation`
  (`Machine/Program.lean`, line 259). So a program that was accepted before
  is accepted now, with the same theorem.
* `machine_forward` and `machine_backward` (`Program.lean`, lines 338 and
  383) have one new premise, `Ordinary cfg ext`: the external functions give
  `EF_vload` and `EF_vstore` the meaning of `Events.vload` and `vstore`. It
  holds for `Events.external_call cfg calls` with any `calls`
  (`Ordinary.of`), so the theorems about files have no new premise.

A volatile object of a function, or one reached through a pointer into
ordinary memory, is covered by this.

### Volatile variables of a process

A volatile global variable of CompCert C is a device: a read is an event with
any value, a write is an event. A process on Linux has no device among its
variables, and its events are requests to the kernel. So `hostedExecutable`
refuses a program that accesses such a variable ("the program has a volatile
global variable, and the machine has only memory"), and there is no theorem
about it.

`Pipeline.settle` (`Machine/HostedExecutable.lean`, line 210) is the program
with the volatile flag cleared on every global variable. The types of the
accesses keep their qualifier, so the compiler still makes `EF_vload` and
`EF_vstore`, and in the semantics of the settled program these are loads and
stores. Proved about it: `settle_same` (line 221, a program without volatile
variables is unchanged) and `settle_settled` (line 238, the result has none).

When `hostedExecutable` refuses a unit that has volatile global variables,
`lcc-arm -static` compiles the settled unit and warns:

    warning: FILE: the volatile global variables are ordinary memory in the
    executable, and the theorem is about the program without the qualifier on them

This is a choice of what the text means for a process, not a proof about the
original program: `hosted_correct` then relates the process to
`semantics s.settled.whole`. The same choice as lane aarch64-back makes for
its processes. `tests/arm-static.py` and `tests/arm-coverage.py` count these
programs apart. `Pipeline.image` does not do this: at an address without a
kernel a volatile variable may be a device.

### Goal 3: Thumb machine words for ARMv7-M (not started; plan and obstacles)

The compiler above the machine words covers Thumb-2 (`-mthumb`, ARMv7-M
included) up to expanded assembly, and `tests/arm-semantics.py` compares the
semantics of those instructions with an emulator in Thumb state. The machine
words (`LCC/ARM/Machine`, 12,400 lines) are A32 only, and `hostedExecutable`
refuses Thumb. I did not start Thumb words: the parts below do not fit into
the time that was left, and each of them is needed before a first theorem.

1. *Words.* `Item.word` and `A32.exec` (`Encoding.lean`, `Exec.lean`) know
   one 32-bit word with a condition field. Thumb-2 has 16- and 32-bit
   encodings, its own immediate encoding (`ThumbExpandImm`), no register
   shifted by a register in data processing, and a PC that reads as the
   address plus 4, aligned for literal loads. A second encoder and decoder
   are needed, with `tests/arm-words.py` extended to Thumb state first: that
   test costs a day and tells whether the encoder is right before any proof
   depends on it.
2. *Conditions.* An A32 word carries its condition. In Thumb a conditional
   instruction other than a branch stands in an IT block, so the machine
   state gets the IT bits, or `it` with its instruction is one step of the
   model. `Fits` and `Moves` (`Jumps.lean`) assume one item per condition.
3. *Addresses of functions.* A function pointer has bit 0 set and `bx`/`blx`
   clear it. `Layout`, `Here` and the relation between `Vptr` and addresses
   (`Values.lean`) assume that the address of a function is the address of
   its first word.
4. *The library.* The start-up code, the stubs, the routine of `putchar` and
   `getchar` (15 words) and the 15 runtime routines for division and 64-bit
   arithmetic (`Runtime.lean`, `Division.lean`, `LongDivision.lean`,
   `Copies.lean` and others, 2,500 lines with their proofs) are A32 words.
   ARMv7-M has no ARM state, so all of them are written and proved again.
   Division is easier there (`sdiv` and `udiv` exist).
5. *What the result is about.* ARMv7-M has no Linux process. The theorem is
   one about an image (`Pipeline.image_correct`) with a vector table, and
   there volatile variables are devices: the machine needs memory whose reads
   are events, which `A32.MState` (memory as a function) does not have. The
   barriers `dmb`, `dsb`, `isb` are one word each and change nothing in a
   sequential model; they need a meaning in `Events` first, since CompCert
   gives the builtins none.

Order that finds a dead end soonest: the encoder with the differential test
(1), then the step function with IT state and its test (2), then `Fits` for
the instructions of a function without calls, then (3), then (4), then (5).
My estimate is two to three weeks of the pace of this lane, most of it (4).

### Goal 4: the proof from raw text, for a 32-bit target (not started; plan and obstacles)

What exists. On x86-64 the lanes typed, elab and c2c give a semantics to the
C text (preprocessor, grammar, evaluation of the Cabs tree) and check each
unit: if the checks accept, the CompCert C program has the behaviour of the
text (`LCC.Integration.Source`, `Returns`). Lane aarch64-front uses these
theorems unchanged (as its note and `SourceText.lean` say), because AArch64 has the data model of x86-64 and shares
`LCC/Common` (`Values`, `Memory`, `Events`) and `LCC/Cfrontend` (`Csyntax`,
`Csem`) with it. ARM does not: `LCC/ARM/Upper` holds copies of 122 modules
with 32-bit pointers, written by `tools/specialise_arm_upper.py`, and among
them the executable front end (`Elab`, `C2C` and the C-to-C passes) with the
data model of ARM. The proofs about the front end are not among the copies.

Sizes, counted in the tree of lane aarch64-front on 29 December (it has the
three lanes merged): the modules of `LCC/Cparser` without the generated
parser are 78,000 lines, `LCC/Cfrontend/C2C*.lean` 31,000 lines in 94 files.

What it would take:

1. Extend `tools/specialise_arm_upper.py` to the proof modules of the three
   lanes (the Cabs semantics, the checkers, the C2C proofs, and
   `LCC/Driver/Integration`), so that they speak about
   `LCC.ARM.Upper.Csem` and the ARM data model. The script mechanism is
   there; each edit must match an exact number of times, so the copies cannot
   drift.
2. Repair what the data model breaks. `Machine.config` is a global constant
   of the shared front end (x86-64), named 64 times in 12 of these files;
   `sizeof_long` or `sizeof_ptr` 46 times; `char_signed` 15 times (plain
   `char` is unsigned on ARM, signed on x86-64); `ILong`/`IULong` 99 times in
   17 files and `Tlong`/`Vlong`/`Mint64` 99 times in 22 files (on ARM `long`
   and `size_t` are 32-bit, so every place that says a `long` is a `Vlong`
   is false there); `Ptrofs` 95 times in 25 files. These are places to read,
   not all of them break. Layouts of structures change (pointers and `long`
   have alignment 4), and proofs that compute a size by `decide` compute
   another one.
3. `Conf`. The ARM copies take the target (ARMv6 or v7, soft or hard float,
   byte order) from a class `Conf`. The copied proofs must hold for every
   `Conf`, or be fixed to the little-endian ones.
4. The external functions. The texts of the x86 lanes call functions whose
   result depends on arguments and memory (`putchar`, a console); `getchar`
   has no meaning there. The ARM process has `Events.hosted`: `putchar` and
   `getchar` as events with an answer of the kernel. A theorem from the text
   to the process needs the text semantics with these events, or is limited
   to programs that only write.
5. Compose: text → CompCert C (copied proofs) → `hosted_correct`. The stack
   bound is already static on ARM (`build_backward`).

Obstacles. The lanes' sources are frozen for me, and they still change every
day; a copy made now is stale tomorrow, so this belongs after their freeze
and with the integration lane. The build of 110,000 more lines takes hours
of the four build slots. The honest risk is (2): nobody has tried a proof of
these lanes under ILP32, and I have only counted names. The first step that
could kill the plan is cheap: copy the smallest fragment (integer units,
`ElabScalar*` and `C2CDirect*`) with the script and see what fails to
compile under the ARM data model. I did not start it; steps 1 to 3 of the
brief were not done (Thumb words are open).

### Checks of this step

    lake build LCC lcc-arm                       # passes, 4682 jobs
    lake env lean tests/ARMMachine.lean          # passes
    lake env lean tests/ARMHosted.lean           # passes
    lake env lean tests/ARM.lean                 # and ARMC, ARMCminor, ARMEmit, ARMExpanded, ARMLtl, ARMRtl, ARMStacking: pass
    COMPCERT_ROOT=... python3 tests/arm-static.py -target armv7a-eabihf,armv7a-eabi,armv6-eabi,armv7r-eabihf \
        tests/c/*.c tests/arm/{units,division.c,longlong.c,conversions.c} tests/arm-static/{rot13.c,sum.c}
    COMPCERT_ROOT=... python3 tests/arm-coverage.py -target armv7a-eabihf,armv7a-eabi,armv6-eabi,armv7r-eabihf

`tests/ARMHosted.lean` has new guards on four configurations: a function with
volatile objects of seven types runs in Lean with the right output and
status; so does one with volatile `long long` objects, also through a
pointer; a program that uses a volatile global variable is refused, and its
settled form runs with the right output; a volatile variable that is not used
is no obstacle; two files that share a volatile global variable are refused
and run as settled units, in both orders; a compiled file is `startable`,
also with 2^31 bytes of stack, and a stack of 2^32 - 2^17 bytes is refused;
one program with `__builtin_bswap16`, `bswap32`, `bswap64`, `fabs`, `fabsf`,
`fsqrt`, `sel` on `int` and `long long`, and `memcpy_aligned` of 120 bytes
ends with the status that says all eight results are those of C; each of
`__builtin_clz`, `ctz`, `clzl`, `ctzl`, `clzll`, `ctzll` and `membar` is
refused with the message that there are no machine words. It prints the axioms of
`volatile_step`, `long_load`, `long_store`, `calm_ok`, `settle_same`,
`settle_settled`, `Elf.started_exists`, `Elf.started_room`, the two
`hosted_startable` and the two `hosted_process` (`propext`,
`Classical.choice`, `Quot.sound`, or fewer).

The driver now adds the reason to its message when `-static` is refused and
the bytes of `-stack` are not a multiple of 8 below 2^32 (before, the message
spoke only of the calling convention). Tried by hand with 4096, 4094 and 2^32
bytes, for one file and for two; what is accepted is the same, also the
unverified text of `-stack 4094 -fallback` without `-static`.

`tests/arm-static.py`, 90 programs on four targets, 360 runs with the final
driver of 29 December:

| result | runs |
|---|---|
| pass | 288 |
| pass, stack assumed (`hosted_runnable`) | 12 |
| pass, with `tests/arm-static/libc.c` as one more file | 12 |
| pass, volatile global variables as memory | 12 |
| undefined (`15_printf`) | 4 |
| refused: variadic definition | 20 |
| refused: builtin without machine words (`clz`, `ctz`, barrier) | 8 |
| refused: needs `exit` | 4 |
| fail | 0 |

The differential tests of the words and of the instruction semantics
(`tests/arm-words.py`, `tests/arm-semantics.py`) were not run again on
29 December: the step function and the instruction semantics did not change,
and the words of the new builtins are those of `Pldr` and `Pstr`.

### Next

1. Meaning and machine words for `__builtin_clz`, `ctz`, their 64-bit forms
   and the barriers (67_builtin_ops, 82_builtin_boundaries; of the builtins
   in these two files only these seven are refused, see the guards in
   `tests/ARMHosted.lean`). CompCert gives these builtins no meaning. In
   `Upper.hosted` (`LCC/ARM/Upper/Services.lean`, line 79) such a function is
   one event with any result, like every function defined elsewhere, and no
   machine word makes that event, so the loader refuses the instruction. The
   steps: (a) a third kind of function in `Upper.hosted` and in
   `Events.hosted` (`LCC/ARM/Services.lean`, line 152), without an event, with the result as a function of
   the arguments (count of zeros; nothing for a barrier), its
   `ExtcallProperties`, and `Upper.hosted_agree` for it; (b) the same fact as
   a field of `Ordinary` (`Machine/Volatile.lean`, line 44), so that the
   machine layer can use it; (c) words in `builtinWords` and a case in
   `volatile_step`: one word for `clz`, five for `ctz`, and for `ctzll` a
   run of 13 words with a branch inside one instruction of the expanded
   assembly, which no instruction has today (`Run` is a straight line); the
   barrier is no word, which the simulation has only for labels. Step (a)
   changes what the C program means, so it changes the statement of every
   `hosted_` theorem, for the better.
2. `exit` as a third request to the kernel (37_binarytrees).
3. The closure of `lcc-arm` imports Mathlib (found by the integration lane):
   `Machine/Conversions.lean`, `ToInteger.lean`, `Quotient.lean` and
   `Truncation.lean` import `LCC/Flocq/Reals` and `LCC/Lib/Floats_reals` for
   the proofs about the conversion routines, and the driver imports
   `Machine/HostedExecutable.lean`, where definitions and theorems are
   together. The fix is to split the definitions that the driver runs
   (`lower`, the routines, `build`, `loadHosted`, `Elf.write`,
   `hostedExecutable`) from their proofs. Not done. Counted on the imports
   of 29 December: the closure of `ARMMain.lean` has 388 modules of this
   repository with the driver, and 47 of them reach Mathlib: the driver, 26
   of `LCC/Flocq/Reals` and `LCC/Lib`, and 20 of `LCC/ARM/Machine`. Of these 20, the four named above
   import the libraries about real numbers themselves. The other 16 get them
   through `Division` (which imports `Quotient`) and `Runtime` (which imports
   `ToInteger`): `Division`, `Jumps`, `Volatile`, `Program`, `Compiler`,
   `Process`, `Runtime`, `Loader`, `Kernel`, `Hosted`, `HostedLoader`,
   `Image`, `Elf`, `Executable`, `Units`, `HostedExecutable`. So the first
   cut is in `Division` and `Runtime`: the words of the routines in modules
   without the proofs that they compute the quotient and the conversions.
   Nothing below `Machine` reaches Mathlib.
4. Thumb words and the front end: the two plans above.

## 2026-12-24, evening: executables that write and read

An executable may now call `putchar` and `getchar`. Each call is one request
to the kernel (`write` or `read` of one byte), and it is an event in the trace
of the process as in the trace of the C program. `lcc-arm -static` writes such
files; everything else that it refused before it still refuses.

    int putchar(int);    /* writes the low byte; the result is that byte, or -1 */
    int getchar(void);   /* the next byte of the input, or -1 */

The theorems, all in `LCC/ARM/Machine/HostedExecutable.lean`:

* `Pipeline.hosted_correct` (line 169). If
  `hostedExecutable o size true s = .ok f` and the kernel starts `f` as
  `Elf.Started f size start` says, then
  `BackwardSimulation (A32.status (semantics s.whole)) (conversing o f size s start)`:
  every behaviour of the process is one that CompCert C allows for the program,
  with the same calls of `putchar` and `getchar` in the same order and the low
  byte of the result of `main` as exit status, or continues one in which C goes
  wrong.
* `Pipeline.hosted_safe` (line 191): for a program that never goes wrong, the
  process has only behaviours of the program.
* `Pipeline.hosted_runnable` (line 179): the form without a check of the stack.
  Its premise `Runnable` says that `size` bytes of stack are enough.
* `Pipeline.Units.hosted_correct` (line 326) and `hosted_safe` (line 349): the
  same for several C files that are compiled one by one. The process behaves
  as the CompCert C program that they link to.

The C side is `Csem` with `Upper.hosted` as the meaning of external functions
(`LCC/ARM/Upper/Services.lean`): `putchar` and `getchar` are the only ones that
can be called, and a call is the event
`Event_syscall name arguments answer`. The process is `A32.conversing`
(`Machine/Hosted.lean`, line 237). A step is an instruction that the machine
fetches from the text, or a step of the kernel at `svc #0` (`Turn`, line 195),
and the process ends at the `svc` of the start-up code with the exit status in
R0.

What the theorems assume, in plain words:

1. `Elf.Started`: the kernel puts the segments of the file into memory with
   their rights, gives a stack of `size` bytes below an aligned stack pointer,
   and starts at the entry in ARM state. (As before.)
2. `Kernel` (`Machine/Kernel.lean`, line 41), the model of the two requests.
   `write` (R7 = 4) with descriptor 1 and count 1 reads one byte at the address
   in R1, which must be readable, and answers in R0. `read` (R7 = 3) with
   descriptor 0 and count 1 answers 1 and stores a byte at the address in R1,
   answers 0 at the end of the input, or answers an error and stores nothing.
   Nothing else changes, and the kernel answers with numbers (`Numbers`). Any
   other request has no step: the process of the theorem then stops, and the
   theorem shows that the compiled program never makes one.
3. The machine itself: `A32.advance` is what the processor does with a word.
   This is a model, compared with an emulator (see "Spot check" below).
4. The front end before CompCert C, the driver and the writing of the file to
   disk are not verified. The file that the theorem speaks of is the byte
   array `f`.

Nothing is assumed about the code of `putchar` and `getchar`: it is part of
the file and of the proof.

### How it is proved

* `Services.lean`: `Service`, with `putchar` and `getchar`: name, signature,
  what the arguments show in the event, and the result from the answer.
  `Events.hosted` is the meaning for the assembly languages (`hosted_ok`: it
  has the properties that the compiler's proofs need), `Upper.hosted` the one
  for C and the passes above LTL, and `Upper.hosted_agree` says that they are
  the same.
* `Kernel.lean`: one routine of 15 words for both functions
  (`routine nr file buffer`). It saves the byte of a cell, stores the argument
  there, asks the kernel, takes the result from the cell or from the answer,
  and puts the old byte back. So memory is as before the call, which is what
  the semantics of an external call requires. `ask_walk` and `back_walk` run
  the two halves, `back_keeps` shows that the calling convention is kept.
* `Hosted.lean`: the library `hosted` puts the routine at the entry of each of
  the two functions, and `hosted_faithful` proves that it does what the event
  semantics says. The answer of the kernel is a number, but an external
  function of CompCert may also answer with the address of a global variable,
  and its semantics must be receptive to that. So there are two machines:
  `Typed` admits every answer of type int (an address counts as -1), `Numbers`
  only numbers. `narrow_backward` goes from the first to the second,
  `served_backward` from the library function as one step to the instructions
  and the kernel (a forward simulation with `Rival` as the relation of
  competing events, turned around with `served_determinate` and
  `hosted_receptive`), `conversing_backward` to the process with start-up code
  and exit.
* `HostedLoader.lean`: `loadHosted` places the routines behind the runtime
  functions and a cell of 16 bytes at the start of the data. `loadHosted_launch`
  and `loadHosted_supplied` prove what the simulations need, with the cell
  writable and outside of the program's variables (`loadHosted_cell`).
* `HostedExecutable.lean`: the composition with the compiler and the ELF
  writer. The check that the proof relies on is still made on the finished
  file.

### A `printf` that the verified compiler compiles

The earlier note expected that `printf` needs definitions of variadic
functions. It does not, and it could not be had that way:

* In CompCert C a call with more arguments than the type of the function has
  parameters has no behaviour: `Csem.cast_arguments` (Upper/Csem.lean, line 136)
  has a rule for the empty list and one for an argument with a parameter. For
  an external function like `printf` of the C library, C2C gives the call the
  type of its arguments, so that call has a meaning, but a function *defined*
  with `...` can only be called with its named parameters. A theorem about the
  definition of a variadic `printf` would say nothing about any use of it.
* `__builtin_va_start` is an external function without known meaning. In this
  lane's semantics it would be an event; the code that `Asmexpand` makes for it
  is a store. No simulation relates the two, so the expansion can only be
  "verified" for a semantics in which `va_start` has no behaviour at all.

So the test library (`tests/arm-static/include/start.h`, adapted from lane
aarch64-back) makes `printf` a macro. `_Generic` puts each argument into a
structure of an integer, a double and a pointer, and the macro calls a
function with the format and an array of these. That function is ordinary C on
`putchar`, compiled with the program by the verified compiler, and the calls
have a behaviour in CompCert C. The theorem covers the whole of it: there is no
assumed `printf`. The same header has `puts`, `malloc` on a static array,
`qsort`, `strlen` and others. (`%p` computes with the address, so the output
of a program that prints addresses depends on the layout, as it should.)

Definitions of variadic functions stay refused by the verified expansion (5
programs of `tests/c`). Lane aarch64-back decided the same. What it would
take to accept them, with a theorem that holds but is empty for calls with
more arguments: the four words that the prologue pushes
(`Asmexpand.frameExtra`, modelled in `ExpandFrameProof.savedArgs`) must become
part of the frame in `Flat`, `OneStack`, `StackNeed`, `FlatSteps` and
`ExpandedFrame`, where the rule `enter` now has the premise `fixed`.

### Spot check of the foundations

The match between the instruction semantics and the processor is a test, not a
proof. It was run on two Thumb targets only. Two extensions:

* `tests/arm-semantics.py` in ARM state, which is what the executables use:
  the targets armv7a-eabi and armv7r-eabihf are new. With `-n 20000 -seed 7`:
  armv7a-eabihf and armv7a-eabi 18129 instructions of 104 kinds each,
  armv7r-eabihf the same, armv6-eabi 17571 of 101 kinds. None is wrong. (The
  rest of the 20000 are forms that the assembler refuses for the target.)
* `tests/arm-words.py` with `tests/arm/Words.lean` is new and tests the layer
  below: random *words* run by `A32.advance` and by Unicorn from the same
  state, compared in registers, flags, D registers and memory. This found one
  mismatch. The machine executed `mov` and `mvn` words with a nonzero field
  Rn (162 of 20000 words); the processor does not define them and the
  emulator refuses them. No theorem was wrong, since the compiler and the
  runtime routines only make words with Rn = 0, but the model claimed more
  than it should. `exec` now has no step for them (`Exec.lean`). After the
  change, 30000 words with `-seed 5` on each of four targets: 24653 agree,
  none differs, 4823 have no step in the machine (the emulator may run them:
  the machine knows fewer instructions), 524 touch memory outside of the test.

One fact that the test made visible: the machine has one instruction set for
all targets. Only the floating-point operations depend on the target.

### Checks

    lake build LCC lcc-arm                       # passes, 4680 jobs
    lake env lean tests/ARMHosted.lean           # passes
    COMPCERT_ROOT=... python3 tests/arm-static.py -target armv7a-eabihf,armv7a-eabi,armv6-eabi,armv7r-eabihf \
        tests/c/*.c tests/arm/{units,division.c,longlong.c,conversions.c} tests/arm-static/{rot13.c,sum.c}
    COMPCERT_ROOT=... python3 tests/arm-words.py -n 30000 -seed 5
    COMPCERT_ROOT=... python3 tests/arm-semantics.py -n 20000 -seed 7 -target ...

`tests/ARMHosted.lean` compares the 15 words of the routine with LLVM's
encodings, runs processes in Lean with an input and compares output and exit
status on four configurations (an echo in capitals, `putchar(300)` and the end
of the input, recursion without a stack bound, two linked files, refused
programs), and prints the axioms of 19 theorems: `propext`,
`Classical.choice`, `Quot.sound`.

`tests/arm-static.py` now answers `write` and `read` in the emulator as
`Kernel` says, gives the file `NAME.in` as input, and compares the output and
the exit status with the same source compiled by clang -O0, or by CompCert
3.17 where clang refuses the source. 90 programs on four targets, 360 runs:

| result | runs |
|---|---|
| pass | 280 |
| pass, stack assumed (`hosted_runnable`) | 12 |
| pass, with `tests/arm-static/libc.c` as one more file (`write`, `strlen`) | 12 |
| undefined (`15_printf`: a `long long` read as `long`) | 4 |
| refused: variadic definition | 20 |
| refused: instruction without machine code (volatile access, `clz`, barrier) | 28 |
| refused: needs `exit` | 4 |
| fail | 0 |

Before this step 30 of the 84 programs of `tests/c` passed on each target. Now
70 do, one is accepted but not judged, and 13 are refused.

### Limits

* As before: little-endian, A32 words only, no Thumb, sequential memory, the
  unverified front end, linking as CompCert C programs.
* Input and output are one byte per request, on descriptors 0 and 1. There is
  no `exit`, no file, no heap from the kernel.
* An error of `write` is the result -1 of `putchar`. Short counts cannot
  occur with one byte.
* The 13 refused programs of `tests/c`: 5 define variadic functions, 7 have
  volatile accesses, `__builtin_clz`/`ctz` or a barrier, for which `lower` has
  no words yet, and 1 needs `exit`.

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

### Next steps (as of that time; steps 1 and 2 are answered in the section above)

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
elab found it first). The ARM copies are corrected by
`tools/specialise_arm_upper.py`. (Later the integration lane corrected the
shared sources themselves, at its commit 261788d.)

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

### A flag of `cmn`

The test found one difference, which is in CompCert's `Asm.v` and not in its
code: see `cmn` under [Upstream findings](#upstream-findings). Here `Pcmn` has
the flags of the addition (`addFlags`, AsmEval.lean), and the proof of the
conditions needs the reason why the two cases do not occur (`addFlags_neg`,
ConditionProof.lean).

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
simulation is false: see [Upstream findings](#upstream-findings).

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

### Tail calls of variadic functions

`OneStack.checkInstr` requires equal result registers at tail calls. CompCert
does not: see the variadic tail call under
[Upstream findings](#upstream-findings).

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

## Upstream findings

Three suspected defects of CompCert 3.17, all on 32-bit ARM. They are recorded
here and not pursued: nothing was reported, and no case was built beyond what
is written. Where LCC had the same behaviour it was kept, except where a proof
of this lane needed the other one; that is said for each.

### 1. `cmn`: flags in the semantics of the instruction

* Smallest case: the instruction `cmn r0, #0`, or `cmn r0, r1` with R1 = 0 or
  R1 = 0x80000000. No C program shows it.
* What CompCert does: `arm/Asm.v` gives `Pcmn r1 so` the flags of the
  comparison of `r1` with the negated operand (`compare_int rs r1 (Val.neg ...)`),
  that is, those of `cmp r1, -so`.
* What is right: the processor sets the flags of the addition `r1 + so`. The two
  differ in the carry when the operand is 0 (`cmp a, #0` always sets the carry,
  `a + 0` never), and in the overflow when it is 0x80000000.
* Consequence: none for the code of CompCert. `Asmgen` emits `cmn` only with a
  constant whose negation is not an immediate of `cmp`, and both 0 and
  0x80000000 are. The semantics of the instruction is wrong for an operand
  that the compiler never uses.
* Evidence: read off the sources, and the instruction was run in Unicorn by
  `tests/arm-semantics.py`, which showed the difference to the ported
  semantics.
* LCC: `Pcmn` has the flags of the addition here (`addFlags`, AsmEval.lean),
  because the semantics is compared with the emulator. The compiled code is
  the same.

### 2. `__builtin_bswap16`: `rev16` for an argument that is not reduced

* Smallest case: the builtin applied to a register that holds 0x10000. In C
  the parameter has type `unsigned short`, and CompCert C converts the
  argument, so no C program compiled by CompCert alone was found that shows a
  wrong result.
* What CompCert does: `Asmexpand` (arm) emits `rev16 res, arg`, which swaps
  the bytes of both halfwords: 0x00010000 becomes 0x01000000.
* What is right by CompCert's own semantics: the builtin takes its argument
  modulo 2^16 (`Builtins0`), so the result for 0x10000 is 0. `rev16` is right
  only if the upper half of the register is 0, and nothing in Mach or Asm
  says that it is.
* Consequence: the expansion (which CompCert does not verify) does not
  simulate the builtin for every state. Code could only go wrong where a
  caller passes an unreduced value, which the calling convention forbids.
* Evidence: read off the sources (the meaning in `Builtins0`, the instruction
  in `Asmexpand`), not reproduced as a wrong result. `tests/arm-upstream.py`
  shows the different instructions of the two compilers (30 pairs).
* LCC: differs from CompCert on purpose. `lcc-arm` emits `rev` and a shift,
  because the proof of the expansion (`Expanded.inline_run`) is false
  otherwise.

### 3. A tail call of a variadic function under the hard-float convention

    double vf(int n, ...);
    double f(void) { return vf(1, 2); }
    double g(void) { return f() + 1.0; }

* What CompCert does (`armv7a-eabihf`): the Tailcall pass turns the call in
  `f` into a jump, since the result types of `f` and `vf` are equal. A variadic
  function returns a double in R0 and R1 even under the hard-float convention,
  and `Asmexpand` adds the copy to D0 after a call, but not after a tail call.
  So `f` ends in `b vf`, and `g` reads D0, which the convention does not define
  at that point.
* What is right: no tail call here, or the copy before the return to `g`.
* Consequence: no wrong result was observed. CompCert and clang both compute
  the value in D0 before they move it to R0 and R1, so D0 usually still holds
  it. The proof of CompCert ends before expansion, so its theorem is not
  contradicted.
* Evidence: reproduced in the assembly that an unmodified CompCert 3.17
  writes for `armv7a-eabihf`; not reproduced as a wrong result of a run.
* LCC: the verified expansion refuses such a function
  (`OneStack.checkInstr` requires equal result registers at tail calls); the
  unverified path `-fallback` does what CompCert does.

## Coverage of tests/c

Counted by `tests/arm-coverage.py` on 29 December (it compiles each program
with `lcc-arm -static`, runs the file in the emulator of `tests/arm-static.py`
and compares output and exit status with clang's or CompCert's executable):

    COMPCERT_ROOT=... python3 tests/arm-coverage.py -target armv7a-eabihf,armv7a-eabi,armv6-eabi,armv7r-eabihf

| 84 programs | armv7a-eabihf | armv7a-eabi | armv6-eabi | armv7r-eabihf | what it means |
|---|---:|---:|---:|---:|---|
| covered | 66 | 66 | 66 | 66 | `Pipeline.hosted_correct`: the stack is checked, no premise about the program |
| covered, two files | 3 | 3 | 3 | 3 | `Pipeline.Units.hosted_correct`: linked with `tests/arm-static/libc.c` |
| covered, stack assumed | 3 | 3 | 3 | 3 | `Pipeline.hosted_runnable`: premise that 1 MiB of stack is enough |
| covered as another program | 3 | 3 | 3 | 3 | the same theorems about the program with its volatile global variables as memory |
| accepted, nothing promised | 1 | 1 | 1 | 1 | the C program goes wrong, as CompCert C sees it |
| refused: variadic definition | 5 | 5 | 5 | 5 | a function with `...` in its definition |
| refused: no machine words | 2 | 2 | 2 | 2 | a builtin function without machine words |
| refused: needs a function | 1 | 1 | 1 | 1 | a library function that is not `putchar` or `getchar` and has no C code here |

The same programs are in each class on the four targets. Stack assumed:
08_recursion, 28_queens, 60_recursion. As another program: 61_storage,
63_bool_inline, 80_volatile_accesses. Nothing promised: 15_printf (a
`long long` read as `long`). Variadic: 22_varargs, 51_miniprintf, 65_macros,
75_varargs_promotions, 76_varargs_register_spill. No machine words:
67_builtin_ops and 82_builtin_boundaries (`__builtin_clz`, `ctz`, a barrier).
Needs a function: 37_binarytrees (`exit`).

In terms of the brief's three classes: 72 programs are covered by the
strongest theorem of the lane or its form for two files or with the stack
premise (the theorem is from CompCert C to the process; the front end before
CompCert C is not verified, so no program is covered from its text); 3 are
covered only as the settled program; 1 is accepted with a theorem that says
nothing, because the program goes wrong; 8 are refused. No program is
accepted by `-static` without a theorem. The 8 refused programs still compile
to assembly text with `lcc-arm` without `-static` (the variadic ones only
with `-fallback`, whose expansion is not verified), where the theorem ends at
expanded assembly and the run of `tests/arm-run.py` is a test; see the
section on C and the compiler `lcc-arm` for those numbers.

All of this is the result of a test for the last step: that the file runs as
the reference does is checked by a run in an emulator, and the theorems are
about the model of the machine and the kernel, not about the emulator.
