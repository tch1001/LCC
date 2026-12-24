# Round 3: AArch64 below unexpanded assembly

Branch `round3/aarch64-back`. New modules in `LCC/AArch64`, on top of the lane `aarch64-front`.

The verified AArch64 range now ends at a Linux process: C (or, with the front end of `aarch64-front`,
the raw source text), CompCert's passes, expansion of all pseudo-instructions, branch relaxation,
encoding, layout, and a static ELF file whose process makes its system calls itself, from the entry point
to `exit_group`. No assembler, linker, C library or foreign start-up code takes part. The sections go from top to bottom: expanded assembly,
machine words, processes and files.

## Expanded assembly

`LCC/AArch64/ExpandedBackend.lean`:

- `compileBounded a syms N p` compiles a Linear program for the ABI `a` and checks that every
  builtin function is covered and that `N` bytes of stack are enough (call graph without
  recursion or calls through pointers). When it succeeds, `bounded_forward`,
  `bounded_backward`, `behavior_improves` and `same_behaviors` relate the Linear program to
  the expanded one, without other premises.
- `compile` has no stack check. `compile_forward` and `compile_backward` need the premise
  `FitsStack`: every reachable Mach state uses at most `N` bytes. CompCert's stack is
  unlimited, the expanded program's is not, so a premise of this kind is necessary.

The target semantics is `Expanded.semantics` (`Expanded.lean`): one stack block of `N` bytes,
allocated before `main`; no instruction allocates or frees; `Pallocframe` and `Pfreeframe` are
stuck; load/store pair and writeback have their own rules; a memory access through a stack
pointer that is not 16-aligned is stuck. Return addresses are byte offsets (`byteSize`), so
that arithmetic on them agrees with the hardware; the program counter itself is the position
of an instruction, as in `Asm`. The semantics is determinate.

| module | content |
|---|---|
| `Expand.lean` | translation of `Asmexpand.ml` and of branch relaxation; keeps each source instruction next to its replacement (`List Group`) |
| `Expanded.lean`, `ExpandRun.lean` | semantics of expanded code, straight-line execution |
| `ExpandShape*.lean`, `ExpandCode.lean`, `ExpandAt.lean`, `ExpandFlags.lean` | which instructions Asmgen emits, positions and labels in expanded and relaxed code, flags are 0, 1 or undefined |
| `ExpandFrames.lean`, `ExpandEntry.lean` | frame allocation and release, large frames, the saved link, variadic save areas |
| `ExpandBranch.lean`, `ExpandInstr.lean`, `ExpandBuiltin.lean` | conditional branches, ordinary Mach instructions, builtins |
| `ExpandMemory.lean`, `ExpandState.lean`, `ExpandInject.lean`, `ExpandSimulation.lean` | all frames injected in one block; `step_run` is the simulation of every Mach step |
| `ExpandCorrect.lean` | `expand_limited`: Mach with `N` bytes of stack is simulated without premises on executions |
| `StackBound.lean` | the static stack check and its proof |

`tests/AArch64Expanded.lean` prints the axioms of these theorems: `propext`,
`Classical.choice` and `Quot.sound`.

### Limits

Not covered, and refused by `compile` (the unverified path still expands them): `__builtin_va_start`.
Covered: frames, all code that Asmgen generates for Mach instructions, relaxed branches, annotations,
debug and inline assembly (whose text is not interpreted), and all other builtins.

Some builtins are specified by the semantics of external functions in the expanded program, and their
instructions follow a mark that has no size (`Expand.specified`, `Expanded.Step.builtin`). The proof that
the instructions do what the semantics says is in the next section, where memory consists of bytes:

- Block copies move registers: a word with an undefined byte loads as an undefined value, so
  the copy would lose its other bytes in CompCert's memory model.
- Volatile accesses are events in the source and ordinary loads and stores in the code.
- CompCert gives no meaning to `clz`, `ctz`, `cls`, `fmadd`, `fmsub`, `fnmadd`, `fnmsub`, `fmin`, `fmax`, `membar`
  and `nop`.

`va_start` stores the address of the stack arguments of the calling function. CompCert's semantics has no
such notion: the builtin is an unknown external function that sees only its argument, so there is no
statement to prove for programs that define variadic functions. Calls of variadic functions are covered.

The printed text is not verified, nor are the assembler and linker that read it. The machine words of
the next section do not pass through them.

### Why the proof starts from Mach

A simulation from arbitrary unexpanded `Asm` to expanded code is false:

- return addresses are positions in the code. They are saved in frames, where the program can
  read them, and expansion moves them;
- the back link of `main` is the null pointer before expansion and a real stack pointer after;
- `Pfreeframe` reloads the stack pointer from the link slot, expanded code adds the frame size.
  They differ if the program overwrote the slot.

The proof therefore goes from Mach to expanded code, with return addresses of expanded code
and an undefined caller stack pointer for `main` (`Mach.Origin`, a class whose default
instance is the null pointer that all earlier theorems use). The address to which `main` returns is a parameter too
(`Caller`; 0 by default). In CompCert it is the null pointer. For the program it is a number, as no part of the
program is there. It reuses the per-instruction
theorems of `Asmgen` by replaying them on the target registers.

## Machine words

`LCC/AArch64/Machine` has an encoder, a decoder and a machine that fetches words from memory and
executes them. `MachineBackend.lean` composes this with the previous section and `MachineCompiler.lean`
with CompCert's passes from C:

- `compile a syms N lo p stub check` compiles, encodes, and lays out code, constants, data and `N` bytes of
  stack from address `lo` on. When it succeeds, `compile_correct` is a backward simulation between the Linear
  program and the words in memory, and `transf_c_program_correct` the same from CompCert C.
- `Faithful` is the premise about library functions: a called function does what the semantics of its external
  function says. It is asked only for states that the program reaches (`Reachable`). `closed_correct` is
  for programs without external functions, where nothing is left of it.
- With `check := false` the compiler does not look for a static bound of the stack, and the premise is `FitsStack`.

| module (in `Machine/`) | content |
|---|---|
| `Encoding.lean`, `RoundTrip.lean` | `Inst`, its words, the decoder; `decode_encode` for all of `Inst`: integer, branch, load/store, constants, floating point |
| `Exec.lean`, `Rights.lean` | execution of an instruction; the bytes it reads and writes (`touches`, proved complete), and the rights of a process (`Zones`): every fetch and access must be within them |
| `Lower.lean` | assembly instructions to `Inst`, with immediate encodings, symbol addresses, literals and jump tables |
| `Values.lean`, `Layout.lean`, `Access.lean`, `State.lean` | CompCert values and memory against registers and bytes |
| `Arith.lean`, `Flags.lean`, `Integer.lean`, `Operands.lean`, `Compare.lean`, `LoadStore.lean`, `Transfer.lean`, `Floating.lean`, `Jumps.lean`, `Sequences.lean` | one simulation for each instruction; `Steps.lean` collects them in `instruction_step` |
| `Copy*.lean`, `ExtraStep.lean`, `VolatileStep.lean` | the code behind the marks: `copy_step` for block copies from `ExtcallMemcpySem`, `extra_step` for the builtins of `ExtraBuiltins.lean`, `vload_step` and `vstore_step` for volatile accesses to ordinary memory |
| `Position.lean`, `World.lean`, `Program.lean`, `Simulation.lean` | program counters, code in memory, whole programs |
| `Data.lean`, `Loader.lean` | data as `Genv.init_mem` has them, the loader and its proof |

## Processes and ELF files

- `SystemCalls.lean` gives `putchar`, `getchar` and `exit` a meaning as system calls, with their results in the events.
  `Machine/Stubs.lean` has their machine code around `svc #0` and its proof; `Machine/Process.lean` a process whose
  only partner is the kernel (`Kernel`: `write` and `read` of one byte, `exit_group`).
- `Machine/Elf.lean` writes a static ELF file for Linux. The writer is not trusted: `write` reads its result back and
  compares it with the loaded program. `Elf.Started f N s` says what Linux does with a file: segments in memory with
  their rights and `N` bytes of stack below a 16-aligned stack pointer. Nothing is assumed of the other registers.
- `Machine/Ending.lean`: `running` is a process as Linux runs it, which ends with `exit_group`. `ending L` is the semantics
  `L` with `exit` as the end of the execution (for CompCert `exit` is an external function that returns) and one byte as
  the status. `running_backward` turns a simulation up to the return of `main` into one of the whole process.
- The file starts with `bl main; mov x8, #94; svc #0` (`Elf.startWords`). `Elf.started_launch` and `Elf.returned` prove that this
  calls `main` with an address outside the program in X30, and ends the process with the result of `main`.
- `Executable.transf_c_executable` compiles CompCert C to such a file. `executable_correct` is a backward simulation between
  `ending (Csem.semantics p)` and `running` for every process started from the file; `executable_refines` says the same of
  behaviors, `executable_run` of an unfinished execution, and by `executable_safe` the process of a program without undefined
  behavior never faults. There is no premise except the stack bound when the check is off.
- `Executable.executable_overflow` (`Overflow.lean`) needs no stack bound at all. The process has `N` bytes of stack, for any `N`,
  and `G` bytes below them belong to no segment of the file (`margin` computes `G`: twice the largest frame, and 64 KB). Then each
  behavior of the process is one of the C program, up to undefined behavior, or its beginning up to a point where the next
  instruction uses an address in these `G` bytes, which ends the process with a signal. So a process with too little stack
  never does anything wrong before it stops. `overflow_safe` is the case without undefined behavior, `overflow_run` is about
  unfinished executions. The file is the same for each size of the stack (`executable_resize`).
  In the proof, the program runs with a stack that includes the `G` bytes. If it needs still more, some frame's back link
  goes there (`Expand.touches_run`, `ExpandOverflow.lean`). Up to the first use of them, the two processes are the same
  (`Follow.lean`, `Machine/Restrict.lean`). `Follow.follow_process` is this argument for any semantics that a process simulates.
- `ExecutableUnits.lean`: `Executable.transf_c_units` compiles several C units one by one to expanded assembly, links them and writes
  the ELF file. `units_correct` and `units_overflow` are the theorems above for the C program that is the link of the units in the
  sense of CompCert (`link_list`), without another premise. No assembly text or object file is in between. CompCert's notion of linking is narrower than
  a linker's: `extern T a[];` and `T a[3]` have different types and do not link, nor do structures with the same tag and other members.
- `ExecutableHeap.lean`: `transf_c_heap` (and `transf_c_units_heap` for several units) compiles programs that call `malloc` and `free`.
  The file has code for both (`Machine/HeapCode.lean`: 13 instructions and `ret`) and an arena of 1 GB as a third segment. `malloc`
  takes the next bytes of the arena, `free` gives nothing back. In CompCert's semantics `malloc` always succeeds, so the theorem has a
  second case: `executable_heap` says that each behavior of the process is one of the C program, up to undefined behavior, or its
  beginning up to an instruction of `malloc` that stores at address 0 since the arena is full (`HeapFull`), which ends the process.
  A null pointer as the result would be a behavior that CompCert's semantics does not have. The blocks of the program get their
  addresses while it runs: the map from blocks to addresses in `Layout`, `World` and `Matches` grows with each `malloc`
  (`Machine/Heap.lean`, `Machine/HeapStep.lean`: `heap_simulation`, `heap_full`; `Machine/HeapSemantics.lean`: the program with the
  number of bytes in use).
- `ExecutableHeapOverflow.lean`: the same for any stack. `executable_heap_overflow` has no premise about the memory that the program
  needs: the process does what the program does, or its beginning until it needs more stack or `malloc` has nothing left (`Exhausted`).
- `LinuxProcess.lean`: the theorems above for a process as Linux makes it. They use the exact rights of the file, `Elf.zones f N sp`, but Linux
  gives rights to whole pages and maps more. `linux_correct` and `linux_defined` hold for any rights that include those of the file;
  `linux_overflow`, `linux_units`, `linux_heap` and `linux_units_heap` want in addition that nothing is mapped in the `G` bytes below the stack,
  and that address 0 may not be written (`Rights`). `Integration/ProcessOverflow.lean`: `process_linux`, for `translateAny_correct`.
- `LinuxPages.lean`: the rights that Linux gives, `Elf.pages`: each page of 4, 16 or 64 KiB that meets a segment has the rights of the segment
  (never two, `maps_one`; `Elf.checkPages` is part of the writer), and the stack goes from `N` bytes below the first stack pointer up to
  any address above it. `pages_rights`: these are `Rights`, if one more page is free below the stack. `Rights.union`: other mappings do no harm,
  if they are not in the `G` bytes below the stack or at address 0. `linux_run` and `linux_heap_run`: at any time, what the process has done is
  the beginning of what the program does, if this has no undefined behavior; so nothing is lost for programs that never end.
- `Integration/AnyStack.lean`: the file does not depend on the number of bytes of stack that the compiler was told (`translateAny_stack`),
  so the theorems hold for the stack that a process happens to have. `translateAny_linux` and `translateHeapAny_linux` put this together:
  if the text writes `bytes` and exits with `status`, each process that Linux makes from the file, with its pages and any
  stack, writes the same and ends with the same status, or writes the first of these bytes and faults since it needs more memory.
- `SafeEnding.lean`: a program without undefined behavior in CompCert's semantics, where `exit` returns, has none in the semantics where
  `exit` ends the program (`csem_safe`). So `executable_defined` and `overflow_defined` have the usual premise.
- `Integration/SourceExecutable.lean` (lane `aarch64-front`, on top of this) starts from the raw source text:
  `compileExecutable_correct` gives the bytes that the process writes and its status. `Integration/SourceOverflow.lean`:
  `translateAny_correct` is the same for any stack and any program that ends, recursive or not, without a premise about the
  stack and without a run of the text: the process writes these bytes and ends with this status, or it writes the first of them and faults
  just below its stack. `Integration/SourceHeapOverflow.lean`: `translateHeapAny_correct`, the same for texts that call `malloc` and `free`.

`tests/AArch64Machine.lean` prints the axioms of these theorems (`propext`, `Classical.choice`, `Quot.sound`) and compares
single encodings with LLVM's.

### Limits

- **Global variables declared volatile.** For CompCert they belong to a device: an access is an event, and a load gives any
  value. The machine has only memory, so a program with volatile accesses is loaded only if no global variable is
  volatile (`World.devices`); volatile local variables and volatile pointers to other memory are covered. For a process,
  `Executable.hosted p` puts the volatile variables of `p` into ordinary memory, as CompCert's interpreter does. The accesses
  stay volatile in all passes, and `hosted_correct` relates the process to `Csem.semantics (hosted p)`. Not proved: that
  each behavior of `hosted p` is one of `p` without the volatile events. This needs a condition on `p`, since CompCert does not
  check the bounds of an access to a volatile variable: `(&v)[100]` is an event there and another variable on the machine.
- Annotations, inline assembly, `CMN` with a register and block sizes for which a branch or an address does not
  fit its field are refused.
- `Faithful` cannot hold for a library function whose events tell an address from the integer with the same bits,
  nor for one that calls back into the program, which CompCert's semantics does not have.
- `free` gives no memory back, so a program may take 1 GB in all of its calls of `malloc` together. `calloc` and `realloc` are C code on top
  (`tests/aarch64-elf/include/start.h`).
- A static stack bound does not exist for recursion and calls through pointers. For such programs `executable_overflow` applies, and it
  cannot exclude the fault.
- The machine is sequential, with the general and the low halves of the vector registers. Floating-point results are those of
  LCC's IEEE-754 library with the AArch64 rules for NaN. Conversions of values that do not fit are undefined in C;
  the machine follows the hardware, so two programs print other values than on x86-64 (47, 57).
- macOS ends at machine words: there is no Mach-O file and no process model for it.

### Tests

| check | result |
|---|---|
| `tests/aarch64-elf.sh`: `tests/c`, `tests/aarch64-elf` and its `units` to ELF files without assembler and linker, run in Unicorn (QEMU's CPU) with a small kernel and garbage in all registers but SP; `main` returns or calls `exit` | 95 programs: 91 compiled (16 of them without a static stack bound), 83 agree with gcc, 5 with CompCert for x86-64, 2 differ (47, 57), 1 (`heapfull`) fills the arena on purpose and faults; 4 refused |
| the same with `STACKS="4096 16384 65536"` (`tests/aarch64-overflow.py`): each file with these stacks | 260 runs give the same result, 13 the beginning of the output and then a fault at most `margin` bytes below the stack (or at address 0 for a full arena), 0 anything else |
| `MALLOC=1 tests/aarch64-elf-upstream.sh`: CompCert's `test/c` and `test/regression` with the verified `malloc` | 95 compiled, 10 refused, 91 agree with CompCert for x86-64, 4 differ for known reasons (`attribs1`: alignment by addresses; `NaNs`: the sign of a new NaN; two builtin tests of other targets) |
| GCC's torture tests (`gcc.c-torture/execute`, 1702 files), each with the small C library in front and `MALLOC=1` | 825 compiled (19 without a static bound), 862 refused, mostly by the front end (GNU syntax, unknown `__builtin_*`); 803 agree with gcc. Of the other 22, 20 do what CompCert for x86-64 does (they need options of gcc or its vector types), `980709-1` wants a `pow` with fractional exponents, which the test library has not, and no native compiler takes `bcp-1` |
| 160 programs of Csmith, seeds 90001 to 90160, without parameters of `main`, with the small C library in front | all compiled, with a static stack bound; 138 agree with gcc, 22 run for ever or longer than the limit natively, so there is nothing to compare |
| `tests/aarch64-executable.sh`: the same from raw text with a proved output | 10 programs accepted, all agree; `long/descent.c` also with 4 KB and 64 KB of stack, where it faults after the beginning of its output. With `LIBRARY=1 MALLOC=1` (`tests/c` with the small C library in the text): 70 of 84 accepted, 68 agree, 2 are 47 and 57 |
| `tests/aarch64-words.py`: words against LLVM's for the printed text, 88 programs | Linux 35,698 words agree, macOS 36,084, none differ |
| `tests/aarch64-exec.py`: single random instructions against Unicorn, 3 runs of 150,000 | 105,097 agree in the last run, none differ in any; the rest is undecodable, faults in Unicorn, or is BFM, which is undefined here and never emitted |
| the same with 20,000 conversions, `FMAX` and `FMIN` | 11,444 agree, none differ, 8,556 are not instructions of the subset |
| `tests/aarch64-image.sh`: machine words with the C library of LLVM's build around them, in Unicorn | 82 of 92 programs loaded on each system, all 82 agree on Linux and macOS (72 and `frames` too, since the test takes alignments from the dump and gives 64 MB of stack to programs without a static bound). The other 10 define variadic functions, use annotations or inline assembly, or have volatile global variables |
| `tests/aarch64-load.sh`: programs loaded and run by `Machine.advance` in Lean | 82 of 92 loaded on each system: 29 have the exit status of the reference, 44 stop at the first call of a library function, 9 at the limit of 20,000 steps; none stuck, none differs |

In the first row, "agree" compares output and status with a native build by gcc, or with CompCert for x86-64 where gcc's
result depends on the target. The refused programs define variadic functions (22, 51, 75, 76). 47 and 57 convert numbers that are too large to
`int`, which is undefined in C.

## Printing

`TargetPrinter.lean` and `PrintAsm.lean` translate the OCaml printers, ELF and macOS. They are
tested, not proved.

## Comparison with upstream (tests)

An AArch64 CompCert 3.17 can be built from a private copy of the sources with the installed
opam switch: `COMPCERT_ROOT=... tests/aarch64-upstream/build.sh` (into `.lake/upstream`,
about five minutes). The script adds a hook that dumps the Linear program given to Stacking.
`tests/aarch64-compare.sh linux|macos [FILES]` starts from that dump, runs the Lean
Stacking, Asmgen, expansion, relaxation and printer, and compares the `.s` files byte for
byte (header line included).

| inputs | Linux | macOS |
|---|---|---|
| `tests/c` (84) | 84 identical | 83 identical, 1 corrected prologue |
| `tests/aarch64-upstream/c` (8) | 7 identical, 1 corrected prologue | 6 identical, 2 corrected prologues |
| CompCert `test/{c,regression,raytracer,compression}` (158) | 153 identical, 5 rejected by upstream | the same |

The rejected files are for other targets or use other targets' register names. The new C
files cover frames from 16 bytes to 17 MB, stack arguments of all sizes, variadic calls and
definitions, copies of 1 to 1000 bytes, volatile accesses, jump tables and relaxed branches.

All outputs assemble with clang without errors. `tests/aarch64-run.py` assembles and links
the same output with clang and lld (ELF and Mach-O) and runs it in Unicorn 2.1.2: the 92
programs of the first two rows give the result of a reference on both systems (81 references
from clang for AArch64, 11 from CompCert for x86-64). The programs of CompCert's own test
directory were compared and assembled, not run in this form; the ELF writer runs them (see above).

## Deviations from upstream

- **Upstream bug, corrected.** For a frame with `size - link > 512` and an odd number of
  8-byte stack argument slots, upstream prints `sub sp, sp, #824; stp x15, x30, [sp, #0];
  sub sp, sp, #8`. The STP addresses memory through a stack pointer that is 8 modulo 16,
  which faults when SP alignment checking is enabled (the usual setting on Linux and
  macOS). `allocate` emits `sub sp, sp, #832; stp x15, x30, [sp, #8]` in that case only.
  Unicorn does not model the check, so the fault itself was not reproduced here.
- `Ploadsymbol` counts as 8 bytes for relaxation; upstream counts 2 although it prints two
  instructions.
- Frames that Asmgen cannot produce, unknown builtins and `va_start` outside a variadic
  function are errors.
- Not ported: `-g` (line numbers, DWARF) and AIS annotations; the printer reports an error.

There are no parallel moves of arguments in upstream's AArch64 expansion: that is
`fixup_arguments` of the ARM port. The scratch-register choice for block copies and the
move after `__builtin_annot_intval` are the only related cases, and both are ported.

`LCC/Backend/Asmexpandaux.lean` (shared, not instantiated by x86-64) has the test in
`Branch_relaxation.relaxation_fuel` inverted compared with upstream. It is not used here
and was left alone.

## Next steps

- `free` could give memory back. This needs an invariant about the free blocks, and `free` must stay correct for a pointer into a block that has a
  number before it which looks like a header: CompCert's `free` is defined for it.
- Volatile global variables: a condition on the C program under which `Executable.hosted` loses nothing (see the limits above).
- macOS: a Mach-O writer with the same check as the ELF writer, and a process model with its system calls.
- Printing: a proof that the printed text has the words of the encoder as its meaning would need a semantics of assembly text. The verified ELF
  writer makes this less important.
