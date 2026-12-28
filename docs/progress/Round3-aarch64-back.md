# Round 3: AArch64 below unexpanded assembly

Branch `round3/aarch64-back`. New modules in `LCC/AArch64`, on top of the lane `aarch64-front`.

A second agent took the lane over on 24 December 2026. `lake build LCC` at the takeover: 3050 jobs, no error; the same number now.
Its work is in the sections `The model against other tools`, `What the theorems assume of Linux`, `Premises of the process
theorems`, `Upstream findings`, five rows of the test table, and the table at the end; in Lean, the theorems `linux_*_signal`,
`linux_*process*` and `*_starts`, and the interpreter of the model in `tests/AArch64Process.lean`. The session of 29 December
2026 (two hours) added the comparison of the model with Linux at the exact size of the stack, `linux_program` and its variants
(one premise: the compiler wrote the file), the proofs that such a process exists, and the theorems for a static stack bound on
Linux pages (`linux_bounded` and its variants, for any stack of at least the bound).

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
  In these four theorems the early end is `Faults`, which has two cases: an access without the right, or a system call with a buffer that
  the process may not use. Linux answers the second with an error code and goes on, which the model does not describe.
  `linux_overflow_signal`, `linux_units_signal`, `linux_heap_signal` and `linux_units_heap_signal` exclude it: the early end is always
  an access of an instruction without the right (`Rights.overflows_access`, `Rights.exhausted_access`), which ends the process with a signal.
- `LinuxPages.lean`: the rights that Linux gives, `Elf.pages`: each page of 4, 16 or 64 KiB that meets a segment has the rights of the segment
  (never two, `maps_one`; `Elf.checkPages` is part of the writer), and the stack goes from `N` bytes below the first stack pointer up to
  any address above it. `pages_rights`: these are `Rights`, if one more page is free below the stack. `Rights.union`: other mappings do no harm,
  if they are not in the `G` bytes below the stack or at address 0. `linux_run` and `linux_heap_run`: at any time, what the process has done is
  the beginning of what the program does, if this has no undefined behavior; so nothing is lost for programs that never end.
  `linux_process`, `linux_units_process`, `linux_heap_process` and `linux_units_heap_process` are the four theorems for any stack with
  these rights written out (`Elf.linux`: the pages of the file, the stack, and what else the kernel maps, which is `Aside`: not at address
  0 and not in the `G` bytes below the stack). The premise `Rights` is gone, since each file that the compiler writes can be mapped page by
  page (`executable_pages`, `heap_pages`, `units_pages`, `units_heap_pages`). `linux_process_run` and `linux_heap_process_run` are the
  theorems for any time. `Elf.starts`: a first state as `Elf.Started` describes it exists for each written file and each stack of at most
  `2 ^ 46` bytes (`executable_starts`, `heap_starts`, `units_starts`, `units_heap_starts`); for this the writer now checks that the
  segments end below `2 ^ 46` (`Elf.checkRoom`), which changed none of the test files. So these theorems are not empty.
  `executable_margin`, `heap_margin`, `units_margin`, `units_heap_margin`: each program that is compiled has a margin, since Stacking
  gives no function a negative frame (`stacked_size`). **`linux_program` and `linux_heap_program`** put all of it into one statement
  whose only premise is that the compiler wrote the file `f` for the C program `p`: there is a margin `G`; Linux can start `f` with any
  stack of at most `2 ^ 46` bytes; and each process that it starts, with pages of 4, 16 or 64 KiB, `N` bytes of stack and `G` bytes and a
  page free below them, does what `p` does, with fewer undefined behaviors, or the beginning of that up to an instruction that needs
  one of the `G` bytes (or, with a heap, up to the store at address 0 in `malloc`). `linux_units_program` and
  `linux_units_heap_program` are the same for linked units. `linux_bounded` and `linux_bounded_defined`: for a program with a static
  bound `N` for its stack, in a process with any `M ≥ N` bytes of stack (Linux gives 8 MiB if nobody asks for less) and one page
  between the file and SP, there is no second case: all that the process does is a behavior of the C program, up to undefined
  behavior (`linux_units_bounded` for linked units). `linux_heap_bounded` and `linux_units_heap_bounded` (29 December): the same with `malloc`, where the only early end is the
  store at address 0 in `malloc` when the arena is full, if nothing else is mapped writable at address 0 (`linux_full`); the stack does
  not overflow, and no margin and no free room below the stack is asked for. `linux_bounded_exists` and `linux_heap_bounded_exists`:
  there is such a process for each stack of at least the bound that fits below `2 ^ 46` with one page. `linux_program_exists`: for each
  size of pages and each stack that fits, there is such a process, it has a behavior, and that is one of the two cases; so the
  theorems are not about nothing (`linux_heap_program_exists` with a heap).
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
single encodings with LLVM's. On 29 December: 116 theorems, 109 with these three axioms, 7 with `propext` and `Quot.sound` only, no
other axiom.

### Limits

- **Global variables declared volatile.** For CompCert they belong to a device: an access is an event, and a load gives any
  value. The machine has only memory, so a program with volatile accesses is loaded only if no global variable is
  volatile (`World.devices`); volatile local variables and volatile pointers to other memory are covered. For a process,
  `Executable.hosted p` puts the volatile variables of `p` into ordinary memory, as CompCert's interpreter does. The accesses
  stay volatile in all passes, and `hosted_correct` relates the process to `Csem.semantics (hosted p)`. Not proved: that
  each behavior of `hosted p` is one of `p` without the volatile events. This needs a condition on `p`, since CompCert does not
  check the bounds of an access to a volatile variable: `(&v)[100]` is an event there and another variable on the machine.
  The condition has to exclude more than that. An access that is not volatile reads and writes the memory of the variable in
  CompCert's semantics too, without an event: the assignment of a whole structure, or an access through a pointer to the type
  without `volatile`. The volatile reads of the same variable get their values from the device and never see these writes; in
  `hosted p` all accesses see the same memory. And a value that is not a number or the address of a public symbol cannot be in
  an event. So the behaviors of `hosted p` are behaviors of `p` (with the device that answers each read with the last value
  written) only if every access to a volatile variable is a volatile access of a scalar inside the variable. This is a property
  of the executions, not of the text, and it would stay a premise.
- Annotations, inline assembly, `CMN` with a register and block sizes for which a branch or an address does not
  fit its field are refused.
- **Variadic functions and `printf`.** A function that is defined with `...` and reads its arguments needs `va_start`. CompCert's
  semantics gives this builtin no meaning, and upstream expands it outside the proved part, so 22, 51, 75 and 76 of `tests/c` get no
  file. `printf` does not need it. `tests/aarch64-elf/include/start.h` has `printf`, `puts` and the like as about 300 lines of C over
  `putchar`: `printf(...)` is a macro that packs its arguments into an array of pairs (an integer and a double, chosen with `_Generic`)
  and calls the ordinary function `lib_print_formatted`. The verified compiler compiles this text together with each program, from
  the raw text for 71 of the 84 programs, so the theorems cover the formatting down to each `write` system call. Nothing about
  `printf` is assumed. Not covered: a `printf` with the signature of the C standard, as a function.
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
| `tests/aarch64-elf.sh`: `tests/c`, `tests/aarch64-elf` and its `units` to ELF files without assembler and linker, run in Unicorn (QEMU's CPU) with a small kernel and garbage in all registers but SP; `main` returns or calls `exit` | 95 programs: 91 compiled (16 of them without a static stack bound), 83 agree with gcc, 5 with CompCert for x86-64, 2 differ (47, 57), 1 (`heapfull`) fills the arena on purpose and faults; 4 refused. Run again at the tip on 29 December (`MALLOC=1`): the same numbers, and all 91 files byte for byte those of 24 December. The script exits with 1 because of 47 and 57 |
| the same with `STACKS="4096 16384 65536"` (`tests/aarch64-overflow.py`): each file with these stacks | 260 runs give the same result, 13 the beginning of the output and then a fault at most `margin` bytes below the stack (or at address 0 for a full arena), 0 anything else |
| `MALLOC=1 tests/aarch64-elf-upstream.sh`: CompCert's `test/c` and `test/regression` with the verified `malloc` | 95 compiled, 10 refused, 91 agree with CompCert for x86-64, 4 differ for known reasons (`attribs1`: alignment by addresses; `NaNs`: the sign of a new NaN; two builtin tests of other targets) |
| GCC's torture tests (`gcc.c-torture/execute`, 1702 files), each with the small C library in front and `MALLOC=1` | 825 compiled (19 without a static bound), 862 refused, mostly by the front end (GNU syntax, unknown `__builtin_*`); 803 agree with gcc. Of the other 22, 20 do what CompCert for x86-64 does (they need options of gcc or its vector types), `980709-1` wants a `pow` with fractional exponents, which the test library has not, and no native compiler takes `bcp-1` |
| 160 programs of Csmith, seeds 90001 to 90160, without parameters of `main`, with the small C library in front | all compiled, with a static stack bound; 138 agree with gcc, 22 run for ever or longer than the limit natively, so there is nothing to compare |
| `tests/aarch64-executable.sh`: the same from raw text with a proved output | 10 programs accepted, all agree; `long/descent.c` also with 4 KB and 64 KB of stack, where it faults after the beginning of its output. With `LIBRARY=1 MALLOC=1` (`tests/c` with the small C library in the text): 71 of 84 accepted, 67 agree with gcc and 2 with CompCert for x86-64, 2 are 47 and 57 (run again on 24 December) |
| `tests/aarch64-forms.py WORK 300 7 3`: each form of `Machine.Inst` against GNU as and ld, LLVM mc and lld, three disassemblers and Unicorn (see `The model against other tools`; run again on 29 December with the same numbers) | 226,200 instructions of 754 forms: 165,338 words equal those of both assemblers, 0 differ; 450,737 executions equal Unicorn's, 0 differ; 0 problems |
| `MODEL=1 STACKS=16384 tests/aarch64-linux.py .lake/aarch64-elf NAME=...`: the 91 files of the first row on Linux 5.15, 6.8 and 6.17 (pages of 4 KiB) and 6.8 with pages of 64 KiB, in `qemu-system-aarch64`, each with three stack limits (run again on 29 December) | 1,092 runs: 1,067 with the output and status of the first row, 25 with the beginning of the output and SIGSEGV (16 KiB of stack, or `heapfull`), 0 with a problem; the first state and the 230,544 system calls are as assumed in all 1,092 processes; each of the 25 faults is at an address in the margin below the stack, or at 0 |
| the same run with `MODEL=1`: its 364 runs with a stack limit of 16 KiB again in the Lean model, each with the number of bytes of stack that the kernel gave this process | 308 write the same bytes and end with the same status, 17 write the same bytes and then fault at the instruction where Linux sent SIGSEGV, 39 write the beginning and reach the limit of 3 million steps, 0 differ |
| `MODEL=1 STACKS="8192 32768"`, the same on Linux 6.17 (4 KiB) and 6.8 (64 KiB) with limits of 8 and 32 KiB (29 December) | 728 runs: 703 as expected, 23 early SIGSEGV in the margin below the stack or at 0, 2 not started by the kernel with pages of 64 KiB, 0 problems; the model on the 362 runs with a small limit: 303 same bytes and status, 19 same bytes and fault at the same instruction, 40 the beginning up to the limit of steps, 0 differ |
| `tests/aarch64-coverage.sh`: classes of the 84 programs of `tests/c` (table at the end) | 71 from the raw text, 9 more from CompCert C, 4 refused |
| `LIMIT=20000000 tests/aarch64-process.py .lake/aarch64-elf NAME=...`: the 91 files of the first row in the Lean model of the process theorems itself (`tests/AArch64Process.lean`), with the stack that the compiler computed | 172,103,617 steps of the model: 84 programs write the same bytes and end with the same status as in the first row, 6 write the beginning up to the limit of steps, 1 (`heapfull`) faults at the same point, 0 differ |
| `LIMIT=20000000 tests/aarch64-process.py .lake/aarch64-elf-upstream NAME=...`: the 95 files of CompCert's tests in the Lean model | 519,017,767 steps: 70 write the same bytes and end with the same status as in Unicorn, 25 write the beginning up to the limit of steps, 0 differ |
| `tests/aarch64-words.py`: words against LLVM's for the printed text, 88 programs | Linux 35,698 words agree, macOS 36,084, none differ |
| `tests/aarch64-exec.py`: single random instructions against Unicorn, 3 runs of 150,000 | 105,097 agree in the last run, none differ in any; the rest is undecodable, faults in Unicorn, or is BFM, which is undefined here and never emitted |
| the same with 20,000 conversions, `FMAX` and `FMIN` | 11,444 agree, none differ, 8,556 are not instructions of the subset |
| `tests/aarch64-image.sh`: machine words with the C library of LLVM's build around them, in Unicorn | 82 of 92 programs loaded on each system, all 82 agree on Linux and macOS (72 and `frames` too, since the test takes alignments from the dump and gives 64 MB of stack to programs without a static bound). The other 10 define variadic functions, use annotations or inline assembly, or have volatile global variables |
| `tests/aarch64-load.sh`: programs loaded and run by `Machine.advance` in Lean | 82 of 92 loaded on each system: 29 have the exit status of the reference, 44 stop at the first call of a library function, 9 at the limit of 20,000 steps; none stuck, none differs |

In the first row, "agree" compares output and status with a native build by gcc, or with CompCert for x86-64 where gcc's
result depends on the target. The refused programs define variadic functions (22, 51, 75, 76). 47 and 57 convert numbers that are too large to
`int`, which is undefined in C.

## The model against other tools

Every theorem of this lane is relative to the lane's own model: the encoder, `Machine.exec`, the ELF loader and the system calls.
This section compares the model with tools that were written by others. None of them is hardware: Unicorn and QEMU share the same
emulator of the processor (TCG), and the kernels run inside QEMU. The tools come without an installation: `tests/aarch64-tools.sh`
unpacks GNU binutils 2.38 for AArch64, `qemu-system-aarch64` 6.2 and four kernels of Ubuntu into `.lake/tools`; LLVM 20.1.8, lld,
Unicorn 2.1.2 and Capstone 6.0.0 were on the machine.

### Encoder, decoder and instruction semantics

`tests/aarch64-forms.py` with `tests/AArch64Forms.lean`. A form is a constructor of `Machine.Inst` with one choice of its operations,
sizes and flags: 754 forms for the 33 constructors. For each form Lean makes 300 instructions with random and extreme operands and
encodes them. The script writes each instruction as assembly text from the Arm manual, not from the Lean encoder, and says whether the
manual calls the word an instruction, reserved, or unpredictable.

| compared | result |
|---|---|
| instructions | 226,200 of 754 forms, 208,982 different words. 610 forms are instructions; 144 exist in the type only (for example a shift that the manual reserves) |
| words of the Lean encoder against GNU as and ld 2.38 | 165,338 equal, 0 differ, 0 texts refused |
| the same against LLVM mc 20.1.8 and lld | 165,338 equal, 0 differ, 0 texts refused |
| instructions without a text | 60,862: 59,200 reserved, 1,167 unpredictable, 495 that an assembler writes with other bits (a logical immediate with a rotation above its element) |
| is the word an instruction? GNU objdump, llvm-objdump, Capstone | each says yes for 167,000 words and no for the 59,200 reserved ones, as expected; 0 against the expectation |
| `Machine.exec` against Unicorn 2.1.2, three random states for each instruction (all registers, flags, memory around the addresses) | 678,600 executions: 450,737 give the same state and the same memory, 0 differ, 177,600 are undefined in both (all reserved words), 8,937 are undefined only in the model, 41,326 use memory outside the test window and are not compared |
| forms with a confirmed word, with a confirmed execution | 610 of 610, 608 of 610 (the other two are BFM) |
| floating point alone (10 constructors, 90 forms: arithmetic, square root, fused multiply-add, comparisons, conversions in both directions and between the two sizes, selections, moves to and from the general registers, constants), with infinities, NaNs of both kinds, subnormal numbers and the limits of the integer types among the operands | 27,000 words equal those of both assemblers, 81,000 executions equal Unicorn's, 0 differ |

The 8,937 executions that only the model leaves undefined: 4,836 loads or stores through a stack pointer that is not a multiple of 16
(next paragraph), 606 BFM (the model has no meaning for it; the compiler does not emit it), 1,929 loads and stores that the manual
calls unpredictable (the base register is also transferred and updated, or a pair loads one register twice), and 1,566 SMULH or
UMULH with another value than 31 in the field of the third operand.

**The one mismatch.** In the first run, 519 words of that last kind had a result in the model, although the manual calls them
unpredictable. The compiler always writes 31 there, so no program was affected. `Machine.exec` now gives no result for them
(`Mul.accepts`, `Machine/Exec.lean`), and the run above has 0 problems. No other encoding and no other execution differed.

What Unicorn and QEMU do not model, so that these tests say nothing about it:

- The alignment check of SP. Hardware under Linux raises a fault when memory is addressed through a stack pointer that is not a
  multiple of 16. Both emulators perform the access. The model is the stricter one: `baseOk` leaves such an access undefined,
  and the proofs show that compiled code never does it.
- Unpredictable words. The emulators execute them in some way; the model leaves them undefined.
- Anything that needs hardware: caches, speculation, timing. The model is sequential.
- The earlier test `tests/aarch64-exec.py` counts every error of Unicorn as a fault and compares nothing then. So a taken branch
  to an address without memory was not compared there, nor a word that the model executes and Unicorn refuses. The new test compares
  both. `tests/aarch64-exec.py` ran again after the change of `exec`: no difference.

The decoder needs no test of its own: `decode_encode` and `encode_decode` (`Machine/RoundTrip.lean`) prove that it accepts exactly the
words of the encoder.

### Instruction classes of the encoder

Nothing is missing for the code that the compiler emits. `Machine.lower` (`Machine/Lower.lean`) maps every instruction of expanded
assembly to a word, all floating-point instructions included. It refuses only: `Pcmn` and `Pcmnext`, which Asmgen never emits;
`Pcmnimm` with the constant 0, which Asmgen never emits either; annotations and inline assembly; and a branch or an address that does
not fit its field after relaxation.

### The loader and the system calls, on Linux itself

`tests/aarch64-linux.py` with `tests/aarch64-linux/init.c`. Each kernel boots in `qemu-system-aarch64` with a file system that holds
only the 91 executable files of `tests/aarch64-elf.sh` and one first process, which needs no C library. It starts every file under
ptrace, prints the state of the new process before its first instruction, then lets it run from one system call to the next and
compares the registers before and after each call. Three stack limits for each file: the usual 8 MiB, the number of bytes that the
compiler computed plus 64 KiB, and 16 KiB.

| kernel | pages | runs | output and status as in the model of the tests | beginning of the output, then SIGSEGV | not started | problems |
|---|---|---|---|---|---|---|
| 5.15.0-217-generic | 4 KiB | 273 | 267 | 6 | 0 | 0 |
| 6.8.0-163-generic | 4 KiB | 273 | 267 | 6 | 0 | 0 |
| 6.17.0-41-generic | 4 KiB | 273 | 267 | 6 | 0 | 0 |
| 6.8.0-163-generic-64k | 64 KiB | 273 | 266 | 7 | 0 | 0 |

These are the numbers of the run of 29 December. The early ends are the recursive programs with 16 KiB of stack and `heapfull`,
which fills its arena on purpose. With the computed number of bytes of stack no program ends early. In the run of 24 December one
process was not started (265, 7, 1 in the last row): with a limit of 16 KiB and pages of 64 KiB the kernel sometimes cannot build
the first stack, depending on where it puts it at random, and kills the process inside `execve`.

The first process also prints where each signal came. In all 25 runs that SIGSEGV ended, the address of the fault is one of the
bytes of the margin below the stack of that process (`Overflows`), or it is 0 and the instruction is the store of `malloc` for a full
arena (`HeapFull`): the two early ends that `linux_program` and `linux_heap_program` allow, and no other.

Seen in all 1,092 processes: the program counter is the entry point; SP is a multiple of 16; FPCR is 0; the process is in user mode,
64 bits, little-endian; the memory of each segment has the bytes of the file and zeros after them; every page that has a byte of a
segment has exactly the rights of that segment; nothing is mapped at address 0; the only other mappings are `[vdso]` and `[vvar]`, far
from the stack; below the lowest address that the stack may reach, at least 70 MB are free in every run (the largest margin of a
program is 385,600 bytes). Seen in all 230,544 system calls: the number is that of `write`, `read` or `exit_group`; after the call SP,
the flags N, Z, C and V and the registers X1 to X30 are as before it, and the program counter is at the instruction after `svc`. A
tracer cannot see X7 at a system call, so X7 was not compared. One bit of PSTATE outside the flags changes (bit 12, a setting against
speculation); the model does not have it and no instruction of the subset reads it.

### The model itself on whole programs

Until 24 December the model of the theorems ran single instructions (`tests/aarch64-forms.py`) and code without system calls
(`tests/aarch64-load.sh`). Whole programs ran in Unicorn and on Linux, which says nothing about the model if the model and Unicorn
differ where no single-instruction test looks. `tests/AArch64Process.lean` is an interpreter of the model:
`aarch64-process FILE.elf STACK` starts the file as `Elf.Started` says and takes one step of `Machine.ProcessStep` after the other,
with the rights `Elf.zones f STACK sp` and a kernel that writes every byte. Proved in that file, with the three axioms: its check of
the rights is `Allowed` (`allowed_iff`), and each step that it takes is an instruction of `Machine.advance`, or the `write`, `read`
or `exit_group` of `Machine.Kernel` (`next_instruction`, `next_write`, `next_read`, `next_exit`). Not proved: the loop around the
steps and its table of the bytes in memory. So its results are tests of the model, not theorems. It takes 10 to 25 microseconds
for a step.

- `tests/aarch64-process.py`: the 91 files, each with the stack that the compiler computed, at most 20 million steps each.
  172,103,617 steps: 84 programs write the same bytes and end with the same status as in Unicorn (and so as on Linux), 6 write
  the beginning of the same and reach the limit, `heapfull` faults at the same point, 0 differ.
- The same for the 95 files of CompCert's `test/c` and `test/regression` (`.lake/aarch64-elf-upstream`, from
  `tests/aarch64-elf-upstream.sh`): 519,017,767 steps, 70 programs write the same bytes and end with the same status, 25 write
  the beginning of the same and reach the limit of 20 million steps, 0 differ. Together 691 million steps of the model on whole
  programs without a difference from Unicorn.
- `MODEL=1 tests/aarch64-linux.py`: the model against Linux where the stack is too small. The kernel lets a stack grow until it
  has the size of the limit, and it keeps what it mapped at the start if that is more (with pages of 64 KiB a limit of 16 KiB
  gives one page). So a process has `N = SP - lowest` bytes of stack, where `lowest` is the end of `[stack]` less the limit, or
  the start of `[stack]` in the first state if that is lower. The model runs the file with this `N`. It has to write exactly the
  bytes that the process wrote on Linux, not only their beginning, and to end in the same way.
  364 runs on the four kernels (16 KiB of stack limit, 29 December): 308 write the same bytes and end with the same status; 17
  write the same bytes and then fault at the same instruction at which Linux sent SIGSEGV (`60_recursion`, `frames`, `recursion`
  and `heapfull` on each kernel, and one more with pages of 64 KiB, where `N` happened to be smaller); 39 write the beginning of
  the same and reach the limit of 3 million steps (none of them ended early on Linux; a process that a signal ended gets 50
  million steps); 0 differ. A first version of the test took `lowest` as the end less the limit on every kernel and so gave the
  model a negative `N` with pages of 64 KiB; that was an error of the test, not a finding.
  Other limits (`STACKS="8192 32768"`, 29 December, Linux 6.17 with pages of 4 KiB and 6.8 with pages of 64 KiB): 728 runs, 703
  with the expected result, 23 that SIGSEGV ended after the beginning of the output, each at an address in the margin below the
  stack or at 0, 2 that the kernel with pages of 64 KiB did not start (it could not make the process with such a limit; no
  instruction of the file was executed), 0 problems; 150,646 system calls, all of them `write`, `read` or `exit_group`. The model
  with the bytes of stack of each of the 362 processes with a small limit: 303 write the same bytes and end with the same status,
  19 write the same bytes and then fault at the instruction at which Linux sent SIGSEGV, 40 write the beginning and reach the
  limit of steps, 0 differ.

This is the test of assumption 2 below with its exact number, and of the second case of `linux_process`: the process with too
little stack stops at the instruction and after the bytes that the model says.

## What the theorems assume of Linux

`Elf.Started`, `Elf.pages`, `Rights`, `Kernel` and `running` are a model of the kernel and the processor. They are assumptions; the
last section tested them, it did not prove them. In plain words:

1. **Loading.** The kernel copies each loadable segment of the file to the address in its header and fills the rest of the segment
   with zeros. The first instruction is the one at the entry point of the header. Nothing is assumed about memory outside the
   segments, nor about any register except SP.
2. **The stack.** SP is a multiple of 16 at the start. Below SP the process has `N` bytes that it may read and write, for some `N`
   (the theorems for any stack hold for every such `N`; the others need the `N` that the compiler computed). All segments lie
   below that. On Linux `N` is the distance from SP to the end of the stack mapping less the stack limit (`ulimit -s`), which
   the test above confirmed to the byte. A state like this exists in the model for every file of the compiler (`Elf.starts`).
3. **Rights.** Each page of 4, 16 or 64 KiB that contains a byte of a segment has the rights of that segment: read and execute
   for code, read for constants, read and write for data. The process may have more memory (the kernel's own pages, its arguments
   above SP), with two exceptions: nothing may be readable or writable in the `G` bytes below the stack, where `G` is the margin of
   the program (twice its largest frame, and 64 KiB), and address 0 may not be written (`Aside` in `linux_process`). `G` is a
   number that the compiler computes and prints (`margin`), not an assumption about the program, and every compiled program has
   one (`executable_margin`). Linux keeps a gap of 256 pages below a
   stack and refuses to grow the stack into it, so with pages of 4 KiB the kernel itself guarantees this for margins up to 1 MiB,
   that is for frames up to about 490 KB. For larger frames it holds only because the usual layout has nothing near the stack.
4. **Faults.** An instruction that uses memory without the right, or a word that is no instruction, ends the process at once.
   Nothing is written after it. This needs that no signal handler is installed, and the programs cannot install one.
5. **System calls.** `svc #0` with 64 in X8, 1 in X0 and 1 in X2 writes the byte at the address in X1 to the standard output, if
   the process may read that byte. With 63 in X8, 0 in X0 and 1 in X2 it reads one byte into the address in X1, if the process may
   write there. With 94 in X8 it ends the process with the low byte of X0 as status. The kernel puts its answer into X0, changes no
   other register and no other memory, and continues at the next instruction. Any answer is allowed, also an error, and it is part
   of the trace. The theorems `linux_*` say what the process does given the answers; `Runs` and `Linux` of the lane
   `aarch64-front` add the premise that the kernel writes every byte. For any other system call, and for a buffer without the right,
   the model has no step: the theorems show that a compiled program without undefined behavior never gets there.
6. **Nobody else.** No signal arrives, no other thread or process changes the memory or the registers (no ptrace, no shared
   memory), and the kernel maps nothing new. A closed pipe as standard output breaks this: the kernel sends SIGPIPE.
7. **The processor**, that is the machine model of `Machine/Exec.lean`, `Machine/Encoding.lean` and `Machine/Rights.lean`:
   - *State.* X0 to X30, SP, the program counter, the low 64 bits of V0 to V31, the flags N, Z, C and V, and a memory of bytes at
     addresses of 64 bits, little-endian. Nothing else of the processor is in the model: no FPSR (no instruction of the subset
     reads it), no system registers, no upper halves of the vector registers.
   - *Mode.* User mode of AArch64 with 64 bits. Floating point is on and FPCR is 0: rounding to nearest, no traps, no flush to
     zero, no default NaN.
   - *Fetch and decode.* The four bytes at the program counter must be executable. They are executed as the one instruction of
     `Machine.Inst` whose encoding they are (33 constructors, 610 forms that are instructions). That encoder and decoder are
     inverse to each other is proved (`decode_encode`, `encode_decode`); that the words are those of the Arm manual is tested, not
     proved (the table of the section above). A word that is no instruction of the model has no step.
   - *Execution.* Each instruction changes the state as the Arm manual says. This is the largest assumption and it is tested, not
     proved: against Unicorn on single instructions and on whole programs, and on Linux in QEMU. All three use the same emulator of
     the processor, so an error that this emulator shares with the model would not be seen.
   - *Memory accesses.* A load needs the right to read each of its bytes, a store the right to write them. An access need not be
     aligned, as Linux sets the processor up. An access through SP needs SP to be a multiple of 16, as on hardware under Linux.
   - *Code is never changed*, since no page is both writable and executable: the instruction at an address is the one of the file.
   - *Stricter than the processor.* The model has no step where the manual says "unpredictable" (a load or store that also updates
     its own base register, a pair that loads one register twice, SMULH or UMULH with another third operand than 31), and an
     address with a tag in its top byte has no rights in the model, while Linux ignores the tag. Compiled code does none of these.
8. **Memory is there.** The kernel can provide the pages of the stack down to `N` bytes, and those of the arena of 1 GB for
   programs with `malloc`, when the process first touches them. If the machine has no memory left, the kernel kills the process,
   which the model does not describe.
9. **`main` has no parameters.** The start code is `bl main; mov x8, #94; svc #0`. It passes nothing, and the theorems are about
   programs whose `main` takes nothing. Arguments and environment are in memory above SP and are not used.

## Premises of the process theorems

Each theorem below is a semantic proof down to the model of the last section, without a run and without translation validation of
the result, except the checks that are part of the compiler (register allocation and the other validated passes of CompCert, the
stack bound, the comparison of the written file with the loaded program). The heuristics of the compiler are instance arguments and
are not trusted.

| theorem | from | says | premises besides the model of Linux |
|---|---|---|---|
| `Executable.linux_correct`, `linux_defined` (`LinuxProcess.lean`) | CompCert C | every behavior of the process is one of the C program, up to undefined behavior; with a program without undefined behavior, exactly one of its behaviors | the process has the `N` bytes of stack that the compiler computed. Without a static bound (recursion, calls through pointers) the premise `FitsStack` would remain, and the next row is used instead |
| `Executable.linux_overflow_signal`, `linux_units_signal` | CompCert C, one or several units | the same, or the beginning of such a behavior up to an instruction that uses one of the `G` bytes below the stack, which ends the process | none: `N` is whatever the process has |
| `Executable.linux_heap_signal`, `linux_units_heap_signal` | CompCert C with `malloc` and `free` | the same, or the early end is the store at address 0 in `malloc` when the arena is full | none |
| `Executable.linux_run`, `linux_heap_run` (`LinuxPages.lean`) | CompCert C | at any time, what the process has written is the beginning of a behavior of the program, also for programs that never end | the C program has no undefined behavior |
| `Executable.pages_rights`, `Rights.union` (`LinuxPages.lean`) | | the rights that Linux gives page by page are those that the theorems above want | one more page is free below the stack |
| `Executable.linux_bounded`, `linux_bounded_defined`, `linux_units_bounded` (`LinuxPages.lean`) | CompCert C, one or several units | the first row for a process with pages of 4, 16 or 64 KiB and the other mappings of the kernel, whatever they are | the compiler found a static bound `N` (`check = true`), and the process has at least `N` bytes of stack |
| `Executable.linux_heap_bounded`, `linux_units_heap_bounded`, `linux_heap_bounded_defined` (`LinuxPages.lean`) | CompCert C with `malloc` and `free`, one or several units | the same, or the beginning of such a behavior up to the store at address 0 in `malloc` when the arena is full, which ends the process | a static bound as in the row above, and no other mapping is writable at address 0 |
| `Executable.linux_process`, `linux_units_process`, `linux_heap_process`, `linux_units_heap_process`, and `linux_process_run`, `linux_heap_process_run`, `linux_units_process_run`, `linux_units_heap_process_run` for any time (`LinuxPages.lean`) | CompCert C, one or several units, with or without `malloc` | the second and third row for a process with pages of 4, 16 or 64 KiB, a stack of any `N` bytes (a multiple of 16) and the other mappings of the kernel | none. The model of Linux appears as: the first state is `Elf.Started` with `N + G` bytes and one page between the file and SP, and the other mappings are `Aside` |
| `Elf.starts`, `Executable.executable_starts`, `heap_starts`, `units_starts`, `units_heap_starts`, `linux_program_exists`, `linux_heap_program_exists`, `linux_bounded_exists`, `linux_heap_bounded_exists` (`LinuxPages.lean`) | | such a first state exists, for each file that the compiler writes and each stack of at most `2 ^ 46` bytes; the process from it has a behavior, which is as the rows above say | none |
| `Executable.executable_margin`, `heap_margin`, `units_margin`, `units_heap_margin` (`LinuxPages.lean`) | | the margin `G` of the rows above exists for each program that is compiled | none |
| **`Executable.linux_program`, `linux_heap_program`**, and `linux_units_program`, `linux_units_heap_program` (`LinuxPages.lean`) | CompCert C, with or without `malloc`, one or several units | the three rows above in one statement | the compiler wrote the file (and for several units: they link in the sense of CompCert); nothing else |
| `Source.translateExecutable_correct`, `translateAny_linux`, `translateHeapAny_linux` (lane `aarch64-front`, `Integration/`) | the raw text | the process writes the bytes of the text and ends with its status; for any stack: or the first of these bytes and then the early end above | the text has an execution that writes these bytes and ends, and the kernel writes every byte |

`linux_program` is the theorem to quote for a C program: it has an explicit "or the stack overflows" outcome, and no premise that a
reader would have to check on the file or on the program. What is left in its statement is the model of Linux: `Elf.Started`,
`Elf.linux` with `Aside`, `running` and `Kernel`, which the section before this one lists in plain words.

Removed or absent: there is no premise about external functions. A file exists only if every external function of the program is
`putchar`, `getchar`, `exit`, `malloc` or `free`, whose code is part of the file and of the proof; other programs are refused with
the names of the functions. The premise about the stack is gone for all programs (`linux_overflow_signal`). The outcome "or the
stack overflows" is now exact about how the process ends: with a signal at the instruction that needs the memory, never inside a
system call.

Still not proved, as before: volatile global variables are ordinary memory in the process, and the theorem then speaks of
`Executable.hosted p`, not of `p` (3 of the 84 programs); definitions of variadic functions; `free` gives nothing back; annotations
and inline assembly; macOS ends at machine words; the printed assembly text.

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

- **Prologue of large frames with an odd number of stack slots.** `allocate` emits
  `sub sp, sp, #832; stp x15, x30, [sp, #8]` where upstream stores through a stack pointer
  that is 8 modulo 16. See the first entry of `Upstream findings`. The deviation stays.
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

## Upstream findings

Suspected defects of CompCert 3.17 for AArch64. Nothing was reported, and neither was pursued further.

1. **A store through a misaligned stack pointer in the prologue.** Smallest program:

   ```c
   long f(long, long, long, long, long, long, long, long, long);
   long g(void) { long a[100]; a[0] = 1; return f(1, 2, 3, 4, 5, 6, 7, 8, 9) + a[0]; }
   ```

   What CompCert does: the frame of `g` has 832 bytes, and the ninth argument takes one slot of 8 bytes at its bottom. `ccomp -S`
   prints `mov x15, sp; sub sp, sp, #824; stp x15, x30, [sp, #0]; sub sp, sp, #8` (`aarch64/Asmexpand.ml`, `Pallocframe`, the case
   `sz1 > 512`). The STP addresses memory through an SP that is 8 modulo 16. What is right: with the alignment check of SP on, which
   is the setting of Linux and macOS for user code, this access raises a fault, so the store has to go through an aligned SP, for
   example `sub sp, sp, #832; stp x15, x30, [sp, #8]`. It happens when the frame minus the slots for stack arguments exceeds 512
   bytes and the number of these 8-byte slots is odd. Reproduced: the printed code, with the AArch64 build of upstream in
   `.lake/upstream` (24 December). Not reproduced: the fault, since neither Unicorn nor QEMU checks the alignment of SP and no
   hardware was at hand. LCC deviates here (`Expand.allocate`), found by the first agent of this lane.
2. **The flags of `CMN` in the semantics of assembly.** Read off the sources, not reproduced, and without effect on compiled
   code. `aarch64/Asm.v` gives `Pcmn`, `Pcmnext` and `Pcmnimm` the flags of a comparison of the first operand with the negated
   second one (`compare_int rs r1 (Val.neg ...)`). The instruction adds the operands. The two agree except when the second operand
   is 0, where the processor clears the carry flag and the semantics sets it, and when it is the smallest integer, where the
   overflow flag differs. `aarch64/Asmgen.v` never emits `Pcmn` or `Pcmnext`, and `Pcmnimm` only with a constant that is neither,
   so no program is miscompiled. `Machine.lower` refuses the three cases instead of giving them a meaning.

## Next steps

- `free` could give memory back. This needs an invariant about the free blocks, and `free` must stay correct for a pointer into a block that has a
  number before it which looks like a header: CompCert's `free` is defined for it. A first step that is sound even then: keep the exact
  end of the last block in the cell (not rounded), put a block at the next multiple of 16 after 8 bytes for its size, and let `free(p)` with
  size `n` before `p` lower the end to `p - 8` if `p + n` is the end. These are exactly the bytes that CompCert's `free` frees, whether
  the header is real or not. The proof has to change where it uses that the rights of the program only grow (`Zones.withHeap`,
  `World.grow` in `Machine/Heap.lean`): after such a `free` they shrink, and a later block gets addresses that an earlier block had.
- Volatile global variables: a condition on the C program under which `Executable.hosted` loses nothing (see the limits above).
- The alignment check of SP on hardware: one run of the two-line program of `Upstream findings` and of a few executable files on an
  AArch64 machine would test what no emulator here does.
- Lane `aarch64-front` has stated the early end of `translateAny_linux` as a signal (`Integration/Signal.lean`). Its premise
  `Elf.startable f (N + G + P)` can become `N + G + P ≤ 2 ^ 46` with `Elf.starts`, `Elf.write_pages` and `Elf.write_room`, and a
  theorem from the raw text with the one premise of `linux_program` (the compiler wrote the file) and the premise about the text
  (it has an execution that writes these bytes) would follow in the same way.
- For the 61 texts of `tests/c` with a static stack bound, lane `aarch64-front` could state the theorem on Linux pages without an
  early end, from `Executable.linux_bounded` (a process with at least the bound, whatever else is mapped) and
  `linux_bounded_exists`; today its theorems on Linux pages are the two for any stack.
- The model of the processor rests on one emulator (QEMU's, also inside Unicorn). A second source for `Machine.exec` would be the
  machine-readable Arm specification (ASL, or its translation to Sail): its interpreter is large, but it also has the alignment check
  of SP and the unpredictable cases, which no test here reaches.
- macOS: a Mach-O writer with the same check as the ELF writer, and a process model with its system calls.
- Printing: a proof that the printed text has the words of the encoder as its meaning would need a semantics of assembly text. The verified ELF
  writer makes this less important.

## Coverage of `tests/c`

Counted by `tests/aarch64-coverage.sh` on 24 December, and again on 29 December with the same numbers: each of the 84 programs, with the C library of the tests in front, goes to the
functions of the theorems, strongest first, and the first that accepts it counts. Nothing is run. "Accepted" means that all checks
succeed, so that the theorem speaks about the executable file. The strongest end-to-end theorems cover 71 of the 84 programs, none of
them needs a run, 9 more are covered from CompCert C on, and 4 get no file.

The 71 files ran in Unicorn (`LIBRARY=1 MALLOC=1 tests/aarch64-executable.sh`: 67 agree with gcc, 2 with CompCert for x86-64, 2 convert
numbers that do not fit and are not compared), and the 80 files from CompCert C ran on four Linux kernels (`tests/aarch64-linux.py`)
and in the Lean model of the theorems (`tests/aarch64-process.py`). `Executable.linux_program` (or `linux_heap_program` for the
programs with `malloc`) holds for each of these 80 files as it is, for any stack: its only premise is that the compiler wrote the file.
The static bound of 69 of them adds that the second case, the early end, does not occur with the stack that the compiler computed.

Why 13 programs are not accepted from the raw text. The checked front end of lane `aarch64-front` refuses them; the script prints
the pass and the function, and the construct was read in the program:

| reason | programs | from CompCert C |
|---|---|---|
| a function defined with `...` that reads its arguments (`va_start`) | 22, 51, 75, 76 | refused too: `a builtin function has no expansion proof` |
| volatile global variables | 61, 80 | accepted, with the variables as memory |
| an inline function that a later `extern` declaration makes external | 63 | accepted, with its volatile global variable as memory |
| builtin functions of the compiler (`__builtin_memcpy_aligned`, `__builtin_clz`, `__builtin_membar`) | 68, 82 | accepted |
| a function defined with `...` that does not read the arguments | 65 | accepted, for any stack |
| packed structures | 66 | accepted |
| a `switch` with cases inside a loop (Duff's device) | 58 | accepted |
| a call of a function without a prototype | 64 | accepted |

The 84 programs by the first theorem that accepts them:

| class | theorem | programs |
|---|---|---|
| from the raw text to a process on Linux, with a static bound for the stack | `Source.translateExecutable_correct`: if the text writes some bytes and ends, each process from the file writes them and ends with the same status | 61 |
| from the raw text to a process on Linux, for any stack | `Source.translateAny_linux`, `translateHeapAny_linux`: the same, or the process writes the first of the bytes and ends where it needs more stack, or where `malloc` has no memory | 10 (2 with `malloc`) |
| from the raw text, but only with a run of the text | `Source.compileExecutable_correct` | 0 |
| from the CompCert C program that gcc -E, the parser and the elaborator make of the text (these three are outside the theorem), with a static bound for the stack | `Executable.linux_correct`, `linux_defined` | 8 (3 with volatile global variables, where the theorem speaks of the program in which they are ordinary memory) |
| from the CompCert C program, for any stack | `Executable.linux_program` | 1 |
| refused: a function defined with `...` that reads its arguments | | 4 |
