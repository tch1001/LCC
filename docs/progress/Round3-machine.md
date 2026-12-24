# Round 3, lane `machine`

From the expanded x86-64 Asm to the bytes of the linked AMD64 image, for
programs with calls and variables. Modules `LCC.X86.Binary.Calls.*`, tests
`tests/BinaryCalls.lean`, `tests/BinaryCallsFiles.lean` and
`tests/binary-calls.sh`. All files are additive. The production driver and the
round 2 checkers are unchanged. The first half describes the current state, the
log at the end what each step added and ran.

## Method

The byte side is not executed and compared. The checker is static and the
theorem is a forward simulation from the expanded Asm semantics.

1. `Decode`, `Step`: a decoder over bytes only and a machine with sixteen
   64-bit registers, five flags and one flat memory for code, data and stack.
   Instructions are fetched from the current memory. Covered: near CALL and
   RET with the return address on the stack, direct JMP and Jcc (rel8 and
   rel32), CALL and JMP through a register, 8, 16, 32 and 64-bit loads and stores with base, index, scale and
   displacement or relative to RIP, MOV, MOVSX, MOVZX, MOVSXD, LEA (32 and
   64-bit addressing, RIP-relative), ADD, SUB, AND, OR, XOR, CMP, TEST, NEG,
   NOT, one, two and three operand multiplication, DIV and IDIV with #DE, CDQ
   and CQO, shifts and ROR by a constant or CL, CMOVcc, SETcc. Undefined flags
   are chosen by the environment, separately at every dynamic step.
2. `Value`, `Memory`, `Arith`, `Lower`: relation of CompCert values and
   memory with words and bytes. `lower_sound` proves, for each instruction of
   the integer fragment of expanded Asm, that its machine operations have
   the same effect on related registers and flags.
3. `Static`, `Infer`: a certificate for each function, with facts at each
   line: frame size, slots of saved registers, registers that still hold the
   caller's value, the back link in RAX, and which registers and spill slots
   are *clean*, that is, hold no address of the stack and no return address. A
   clean pointer to a function is the address of its first instruction. A pointer
   used in an access has to be clean, and so has a 64-bit value stored to a
   variable. So an access through a register reaches a variable and never the
   stack or the code. Functions exchange promises: registers that every caller
   passes clean, and whether RAX is clean on return. The facts are proposed by
   an untrusted data flow pass and checked once per line against the decoded
   bytes of the image. No fuel, and no bound on recursion.
   Lines whose address or comparison cannot be placed this way (pointers to
   local variables) are marked as *guarded*. `Guard` states what the Asm state
   has to satisfy there: the access lies in the local data of an active frame
   or in a variable, and avoids saved registers, back links, return addresses
   and tracked spill slots. Calls and jumps through a register are guarded as
   well: the register is clean, and its Asm value has to be the address of a
   function whose promises this line fulfills.
4. `Frames`, `Simulation`, `Straight`, `Access`, `Variable`, `Transfer`,
   `Walk`: the simulation, for any number of active frames. The trace of the
   machine is a function of the visited Asm states alone (`trace`).
   `Pointer` is the simulation of guarded lines.
5. Initializers may contain addresses of functions and variables. For PIE the
   checker reads the dynamic relocations of the image, and the contract asks for
   the variable after the loader has added the bias (`relocated`). For ET_EXEC
   the addresses are in the file, or in `mov $imm32`, and then the contract asks for bias 0.
6. `Contents`, `Start`, `Depth`, `Finish`: initial variables, correspondence of
   the startup states, stack depth and guards along the Asm run (`survey`),
   outcome. Stated for a table of functions
   and variables, independent of files (`Linked`, `Entry`).
7. `Caller`, `Witness`, `Visit`: the public contract over link-time addresses
   and bytes, existence of callers, correspondence per occurrence.
8. Two validators which supply such a table: `Table` and `Check` from an object
   and the linked image, `Image` from the linked image alone.

## What is proved

In namespace `LCC.Binary.Calls`:

* `check_terminates` (Check.lean). From `check name p obj exe = true`,
  `ProgramBehaves (AsmexpandProof.semantics p) (.Terminates E0 n)` and
  `Enough p depth`: there is one list `pcs` of link-time addresses such that
  every caller (`Caller`) and every choice of undefined flags has a run of
  the bytes along `pcs`, ending at the first state with RSP above the return
  slot. There EAX = n, RIP is the word found at the entry RSP, RSP is the
  entry RSP + 8, RBX, RBP and R12 to R15 have their entry values, and no
  byte has changed outside the stack region of `depth` bytes and the
  variables of the program.
* `checkImage_terminates` (Image.lean): the same from
  `checkImage name p exe = true`, without an object.
* `checkRun_terminates`, `checkImageRun_terminates`: the same conclusion for
  programs with guarded lines, from `checkRun name p obj exe fuel = some depth`
  or `checkImageRun name p exe fuel = some depth`. These evaluate the Asm run
  once, with fuel, to decide the guards and to measure the stack. Exhausted fuel
  is a refusal.
* `Completes.iff_run`: a run with trace `ws` and EAX `v` exists exactly for
  the certified trace and result. `Completes.unique`: every run is that one.
* `Linked.visits` (Visit.lean): at every position of the Asm execution the
  machine is at the same instruction of the same function, all registers, the
  whole stack memory and all variables correspond, the function is unchanged
  in memory, and the machine steps that follow are those of this occurrence.
  `trace_occurrence`: every occurrence in the machine trace belongs to one
  such position. `Table.site`: for a pair of files the line is the validated
  encoding site in both.
* `depthOf_sound`: a measured stack depth can replace the 8 MiB of the Asm
  semantics (`Enough.full`).
* `check_inhabited`, `checkImage_inhabited`: for everything accepted there is a
  caller, for every bias up to 2^45 (bias 0 if `Parts.fixed`), return address, registers, flags and
  memory.

`#print axioms` reports subsets of `propext`, `Classical.choice`, `Quot.sound`.

## Kind of evidence, premises and limits

* Semantic proof: the simulation, for all inputs. Checked translation
  validation: `check` and `checkImage`, static, over the supplied files.
  Test: the native runs and damaged files below.
* `check` contains the round 2 file validation `validate`, so its limits on
  relocations, sections and symbols apply: variables have to be public,
  writable, initialized and without addresses. `checkImage` reads symbols and
  program headers only. It accepts local, zero-initialized, common and
  read-only variables and floating-point initializers.
* Assumptions (`Caller`): RIP at the loaded main, the bytes of all functions as
  in the image, all variables with their initial contents, the stack region of
  `depth` bytes below RSP neither wraps nor meets code or variables, the
  return slot is not in a variable, RSP + 8 does not wrap. For ET_EXEC images of
  programs that contain addresses in absolute form also: bias 0. The initial
  contents are the bytes of the segment changed by the R_X86_64_RELATIVE
  entries of DT_RELA. That the loader applies them is an assumption. Nothing is assumed
  about the return address, other registers, flags or other memory. Code is
  not assumed immutable: it is proved unchanged.
* Outside the model: paging, permissions, alignment checks, canonical
  addresses, interrupts, signals, other cores, the dynamic loader and process
  startup.
* An access outside its variable is accepted by the checker, but has no step
  in Asm, so the premise about the behavior is not satisfied.
* The relation leaves a register that holds a return address (a code pointer
  read from stale stack) unconstrained. Subtractions and 64-bit comparisons
  are therefore accepted only for registers that provably hold no address.
* Guards are conditions on the one terminating run, not on all programs states.
  Addresses of locals may be kept in registers and in the stack, passed to
  functions and compared, but not stored to a variable.
* A function pointer read from a guarded place (a local variable whose address
  is taken) is not known to be clean, so a call through it is refused.
  Comparisons of function pointers are refused as well.
* Not covered: volatile variables, jump tables, floating point, external calls.

## Tests

```
lake build LCC.X86.Binary.Calls.Visit LCC.X86.Binary.Calls.Image
RUNTIME=... tests/binary-calls.sh
```

`check` and `checkImage` accept 01-08, 16, 17, 19, 20, 24, 26, 29, 32, 34 and
`tests/binary/pc32.c`, `checkImage` also 13, 23, 25, 28, 33 and 35, each as PIE and as
ET_EXEC. `checkRun` accepts 10 and 12 as PIE and as ET_EXEC, `checkImageRun` also 09
and 31. The static checkers refuse these. Results equal the native exit statuses. A replay on the machine model
with other registers, flags, stack contents, bias and return address follows the
predicted trace and ends with the variables of the Asm memory. One changed bit
at every byte of code and data, in the object, the image or both, is rejected by
`check`. `checkImage` and the certificates alone also reject every changed bit
except redundant encodings (for instance the scale of a SIB byte without
index), which run to the same result. In images with addresses in variables every changed
bit of their relocations is rejected.

## Log

* 2026-12-24 05:50 · Whole call graphs, relation to expanded Asm. 01-08, 16, 17,
  32, 34. 08 runs for 383207 Asm steps.
* 2026-12-24 06:20 · Variables, pointers into them, 8 and 16-bit accesses:
  `pc32.c`, 26, 29.
* 2026-12-24 06:30 · Validator of the linked image alone: 23, 25, 28, 33, 35.
  The contract is now stated over addresses and bytes (`Parts`) and shared by
  both validators.
* 2026-12-24 06:50 · Pointers to locals under conditions on the run: 10, 12, and
  09 as PIE. 09 as ET_EXEC is refused: there the linker relaxes the GOT load of the
  address of a variable to `mov $imm32, %reg`, an absolute address.
* 2026-12-24 07:30 · Addresses in initializers (13), calls through function pointers (31),
  09 as ET_EXEC. `Clean` now relates a value and its machine word. The full
  `tests/binary-calls.sh` of the previous commit 9c1f5f8 ended with status 0. For this commit
  13, 31 and 09 ran in full as PIE and ET_EXEC, 05, 26, 23 and 10 as regression.
