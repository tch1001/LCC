# Round 3, lane `machine`

From the expanded x86-64 Asm to the bytes of the linked AMD64 image, for
programs with calls. Modules `LCC.X86.Binary.Calls.*`, tests
`tests/BinaryCalls.lean`, `tests/BinaryCallsFiles.lean` and
`tests/binary-calls.sh`. All new files are additive. The production driver
and the round 2 checkers are unchanged.

## 2026-12-24 05:50 · Whole call graphs, relation to expanded Asm

### Method

The byte side is not executed and compared. The checker is static and the
theorem is a forward simulation from the expanded Asm semantics.

1. `Decode`, `Step`: a decoder over bytes only and a machine with sixteen
   64-bit registers, five flags and one flat memory for code and stack.
   Instructions are fetched from the current memory. Covered: near CALL and
   RET with the return address on the stack, direct JMP and Jcc (rel8 and
   rel32), 32 and 64-bit loads and stores with base, index, scale and
   displacement, MOV, MOVSXD, MOVZX r8, LEA (32 and 64-bit addressing), ADD,
   SUB, AND, OR, XOR, CMP, TEST, NEG, NOT, one, two and three operand
   multiplication, DIV and IDIV with #DE, CDQ and CQO, shifts and ROR by a
   constant or CL, CMOVcc, SETcc. Undefined flags are chosen by the
   environment, separately at every dynamic step.
2. `Value`, `Memory`, `Arith`, `Lower`: relation of CompCert values and
   memory with words and bytes. `lower_sound` proves, for each instruction of
   the integer fragment of expanded Asm, that its machine operations have
   the same effect on related registers and flags.
3. `Static`, `Infer`, `Table`: a certificate for each function, with facts at
   each line: frame size, slots of saved registers, registers that still
   hold the caller's value, the back link in RAX. The facts are proposed by
   an untrusted data flow pass and checked once per line against the decoded
   bytes of the image. No fuel, and no bound on recursion.
4. `Frames`, `Simulation`, `Straight`, `Access`, `Transfer`, `Walk`: the
   simulation, for any number of active frames. The trace of the machine is
   a function of the visited Asm states alone (`trace`).
5. `Start`, `Check`, `Visit`, `Witness`: entry contract, checker, headline
   theorems, correspondence per occurrence, existence of callers.

### What is proved

In namespace `LCC.Binary.Calls`:

* `check_terminates` (Check.lean). From `check name p obj exe = true`,
  `ProgramBehaves (AsmexpandProof.semantics p) (.Terminates E0 n)` and
  `Enough p depth`: there is one list `pcs` of link-time addresses such that
  every caller (`Caller`) and every choice of undefined flags has a run of
  the bytes along `pcs`, ending at the first state with RSP above the return
  slot. There EAX = n, RIP is the word found at the entry RSP, RSP is the
  entry RSP + 8, RBX, RBP and R12 to R15 have their entry values, and no
  byte outside the stack region of `depth` bytes has changed.
* `Completes.iff_run`: a run with trace `ws` and EAX `v` exists exactly for
  the certified trace and result. `Completes.unique`: every run is that one.
* `Table.visits` (Visit.lean): at every position of the Asm execution the
  machine is at the same instruction of the same function, all registers and
  the whole stack memory correspond, the bytes in memory are those of the
  validated site in both files, and the machine steps that follow are those
  of this occurrence. `trace_occurrence`: every occurrence in the machine
  trace belongs to one such position.
* `depthOf_sound`: a measured stack depth can replace the 8 MiB of the Asm
  semantics (`Enough.full`).
* `check_inhabited` (Witness.lean): for every accepted pair there is a caller,
  for every bias up to 2^45, return address, registers, flags and memory.

`#print axioms` reports subsets of `propext`, `Classical.choice`, `Quot.sound`.

### Kind of evidence, premises and limits

* Semantic proof: the simulation, for all inputs. Checked translation
  validation: `check`, static, over the two supplied files. Test: the native
  runs and damaged files below.
* `check` contains the round 2 file validation `validate`, so its limits on
  relocations, sections and symbols apply.
* Memory assumptions (`Caller`): RIP at the loaded main, the bytes of all
  functions as in the image, the stack region of `depth` bytes below RSP
  neither wraps nor meets the code, RSP + 8 does not wrap. Nothing is
  assumed about the return address, other registers, flags or other memory.
  Code is not assumed immutable: it is proved unchanged.
* Outside the model: paging, permissions, alignment checks, canonical
  addresses, interrupts, signals, other cores, the dynamic loader and
  process startup, and the state between two `Run`s.
* The relation leaves a register that holds a return address (a code
  pointer read from stale stack) unconstrained. Subtractions and 64-bit
  comparisons are therefore accepted only for registers that provably hold
  no address. No program of the corpus is rejected for this reason.
* Not covered: globals, addresses of locals (loads and stores other than
  through RSP or the back link), 8 and 16-bit memory accesses, indirect
  calls, jump tables, floating point, external calls.

### Commands and results

```
lake build LCC.X86.Binary.Calls.Visit LCC.X86.Binary.Calls.Witness
RUNTIME=... tests/binary-calls.sh
```

`check` accepts 01-08, 16, 17, 32 and 34 as PIE and as ET_EXEC, with results
42, 30, 83, 100, 83, 85, 82, 85, 34, 84, 71 and 72, equal to the native exit
statuses. 08 runs for 383207 Asm steps. A replay on the machine model with
other registers, flags, stack contents, bias and return address follows the
predicted trace. One changed bit at every byte of code, in the object, the
image or both, is rejected. The certificates alone, without the comparison
with an encoding, also reject every changed bit except redundant encodings
(for instance the scale of a SIB byte without index), which run to the same
result.
