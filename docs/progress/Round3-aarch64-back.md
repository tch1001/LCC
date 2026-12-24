# Round 3: AArch64 below unexpanded assembly

Branch `round3/aarch64-back`. Everything is in `LCC/AArch64` and additive.

The verified AArch64 range now ends at machine words: Linear, Stacking, Asmgen, expansion of all
pseudo-instructions, branch relaxation, encoding, and loading into the memory of an A64 machine.
The first section covers expanded assembly, the second machine words.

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

Not covered, and refused by `compile` (the unverified path still expands them): `memcpy`,
volatile loads and stores, `__builtin_va_start`, `clz`, `ctz`, `cls`, `fmadd`, `fmsub`,
`fnmadd`, `fnmsub`, `fmin`, `fmax`, `membar`, `nop`. Covered: frames, all code that Asmgen
generates for Mach instructions, relaxed branches, annotations, debug and inline assembly
(whose text is not interpreted), `__builtin_annot_intval`, `bswap*`, `fsqrt`, `sqrt`,
`unreachable`. Of the 88 C files below, 66 are covered and 58 of those have a static stack
bound, on both systems (`tests/AArch64Compare.lean coverage`).

- Block copies move registers: a word with an undefined byte loads as an undefined value, so
  the copy would lose its other bytes in CompCert's memory model.
- Volatile accesses are events in the source and ordinary loads and stores in expanded code.
- `clz` and the other listed builtins are external functions without a known meaning in LCC.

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
instance is the null pointer that all earlier theorems use). It reuses the per-instruction
theorems of `Asmgen` by replaying them on the target registers.

## Machine words

`LCC/AArch64/Machine` has an encoder, a decoder and a machine that fetches words from memory and
executes them. `LCC/AArch64/MachineBackend.lean` composes this with the previous section:

- `compile a syms N lo p` compiles a Linear program with `compileBounded`, encodes it, lays out code,
  constants, data and stack from address `lo` on, and returns the first state of the machine. When it
  succeeds, `compile_correct` is a backward simulation between the Linear program and the words in
  memory, and `compile_behavior` says that each behavior of the machine improves one of the Linear
  program. The premise is `Faithful`: library functions do what the semantics of external functions says.
- `closed_behavior`: a program without external functions needs no premise.
- `machine_forward`, `machine_backward`, `behavior_improves` and `same_behaviors` are the same for any
  loader, with the premise `Loaded` about the first state.

| module (in `Machine/`) | content |
|---|---|
| `Encoding.lean`, `RoundTrip.lean` | `Inst`, its words, the decoder; `decode_encode` for all of `Inst`: integer, branch, load/store, constants, floating point |
| `Exec.lean` | execution of an instruction, `fetch`, `advance`; 2^64 bytes of memory that also hold the code |
| `Lower.lean` | assembly instructions to `Inst`, with immediate encodings, symbol addresses, literals and jump tables |
| `Values.lean`, `Layout.lean`, `Access.lean`, `State.lean` | CompCert values and memory against registers and bytes |
| `Arith.lean`, `Flags.lean`, `Integer.lean`, `Operands.lean`, `Compare.lean`, `LoadStore.lean`, `Transfer.lean`, `Floating.lean`, `Jumps.lean`, `Sequences.lean` | one simulation for each instruction; `Steps.lean` collects them in `instruction_step` |
| `Position.lean`, `World.lean`, `Program.lean`, `Simulation.lean` | program counters, code in memory, whole programs |
| `Data.lean`, `Loader.lean` | data as `Genv.init_mem` has them, the loader and its proof |
| `Copy*.lean` | the copying sequences of `__builtin_memcpy_aligned`; `copy_step` proves them from `ExtcallMemcpySem` |

`tests/AArch64Machine.lean` prints the axioms (`propext`, `Classical.choice`, `Quot.sound`) and compares
single encodings with LLVM's.

### Limits

- The compiler refuses what `ExpandedBackend.compile` refuses, and annotations, inline assembly, `CMN` with a
  register and block sizes for which a branch or an address does not fit its field. All 66 programs that
  pass the expansion are also encoded and loaded.
- `copy_step` is not connected yet: `Expanded` has to give copies a meaning first (in progress with the
  lane `aarch64-front`).
- The machine is sequential. Accesses never fault, caches and the upper halves of vector registers are left out,
  and floating-point results are those of LCC's IEEE-754 library with the AArch64 rules for NaN.
- `Faithful` asks that a library function keeps the memory of the caller as the semantics says. The
  semantics also remembers old contents below the stack pointer, so for now the premise only holds for a
  library that runs on its own stack or leaves those bytes alone.
- The start-up code and the library are outside: `Exit` is a return to address 0 with the status in `W0`.

### Tests of the machine

| check | result |
|---|---|
| `tests/aarch64-words.py`: words against LLVM's for the printed text, 88 programs | Linux 35,698 words agree, macOS 36,084, none differ |
| `tests/aarch64-exec.py`: single random instructions against QEMU's CPU in Unicorn, 3 runs of 150,000 | 105,097 agree in the last run, none differ in any; the rest is undecodable, faults in Unicorn, or is BFM, which is undefined here and never emitted |
| the same with 20,000 conversions, `FMAX` and `FMIN` | 11,444 agree, none differ, 8,556 are not instructions of the subset |
| `tests/aarch64-load.sh`: programs loaded and run by `Machine.advance` in Lean | 66 of 88 load on each system; 25 finish with the exit status of clang, 34 reach a library function, 7 hit the limit of 20,000 steps, none is stuck or differs |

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
| `tests/aarch64-upstream/c` (4) | 3 identical, 1 corrected prologue | 2 identical, 2 corrected prologues |
| CompCert `test/{c,regression,raytracer,compression}` (158) | 153 identical, 5 rejected by upstream | the same |

The rejected files are for other targets or use other targets' register names. The new C
files cover frames from 16 bytes to 17 MB, stack arguments of all sizes, variadic calls and
definitions, copies of 1 to 1000 bytes, volatile accesses, jump tables and relaxed branches.

All 474 outputs assemble with clang without errors. `tests/aarch64-run.py` assembles and links
the same output with clang and lld (ELF and Mach-O) and runs it in Unicorn 2.1.2: the 88
programs of the first two rows give the result of a reference on both systems (77 references
from clang for AArch64, 11 from CompCert for x86-64). The programs of CompCert's own test
directory were compared and assembled, not run.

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
