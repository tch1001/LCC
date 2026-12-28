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
   and CQO, shifts and ROR by a constant or CL, BSWAP, CMOVcc, SETcc. Scalar SSE: moves,
   loads and stores, arithmetic, comparison, conversion, square root, XORPS and
   ANDPS with a mask in memory, with sixteen registers of which the low 64 bits
   are modelled. String moves with and without REP. MOV to a part of a register (8 and
   16 bits), which keeps the other bits. A word is read from its bytes modulo 256. Undefined
   flags are chosen by the environment, separately at every dynamic step.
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
9. `Environment`, `External`, `Segments`, `ImageExternal`: calls of functions of
   the C library. A call leads to the PLT entry in the image. The code behind it
   is unknown. The contract (`Obeys`) says what it does with registers and memory,
   given the meaning `F` of the external functions, and the machine has one step
   per call. `Segments` checks that the entry leads to the symbol of that name:
   the jump, the GOT slot, its relocation, the symbol and its name, and for a
   lazily bound slot also the path to the resolver (`Resolved`).
10. Constants outside of variables (`Fn.pool`): floating-point numbers, masks, 64-bit
   immediates and jump tables. Their addresses are found by linear decoding of the
   functions in the image, and their bytes are read there. The segment must not be
   writable, no relocation may apply, and masks have to be aligned.
11. Jump tables (`Jump`, `Stale`). `Pjmptbl` is printed as LEA, MOVSXD, ADD and JMP.
   Two facts of the machine differ from Asm here, and the certificate follows both:
   the index is used with all its 64 bits, while Asm knows only 32 (`Abs.short`: the
   upper half is zero), and ADD changes the flags, which Asm keeps (`Abs.stale`:
   nothing is known about the flags, so no instruction may read them). Functions of the
   program promise each other zero upper halves of parameters (`Fn.brief`) and of
   results (`Yield.short`), and callee-saved registers keep theirs across calls. In a dense switch on
   a 64-bit value the range check gives the zero upper half, which the certificate does not see. Then the
   truncation before the jump is a guarded line (`Narrow`).
12. Constants which the linker merges (`Var.shared`): equal strings and equal ends of
   strings have common addresses. Both blocks are read-only and the bytes agree
   where they overlap (`Var.meets`). Addresses in two different merged constants
   are not compared (`Parted`), since Asm and machine would differ.
13. Structure copies. Large ones are `rep movsl` and single string moves (`Copy`,
   `Scene.moves`): the certificate forgets RSI, RDI and RCX, the count has a zero upper
   half, and the two addresses are guarded. Small ones go through RCX with MOV, also for bytes
   without a value (padding, halves of pointers), for which `Asm.exec` has no step or loses the
   bytes. c2c's `Raw.semantics F H` runs such a load and its store in one step at the marked
   positions `H`. A marked line of a certificate emits both machine instructions
   (`Static.Paired`), and `Facts.pair_step` proves the copy: the machine moves the same bytes. The
   certificate knows some of the addresses (`Abs.Sourced`, `Abs.Targeted`): in the frame, away from saved
   slots, or in a variable. The others are guarded (`FairPair`).
14. Conversions between unsigned 64-bit integers and floating point call
   `__compcert_i64_utod`, `utof` and `dtou`. The linker puts their code into the image. It is
   executed (`Helper`): the bytes at the symbol have to decode to the known 8 or 13 instructions (`Helper.code`)
   and the constants have to be 2^63 (`Helper.Sound`), and `Waits.assisted` proves that these
   instructions give the value of CompCert's builtin function on both ways through the code, with
   `LCC/Runtime/Conversions.lean`. No contract is needed for them. Asm gives a call of such a function a step for every
   argument, also when it is no number, and then the way of the machine is not known. So these
   programs need a run (`Prepared` is a condition of `Safe`).
15. `malloc` and `free` (`Heap`, `Allocator`). The expanded Asm has a step for them (`Open.tick`): a new
   block, or none if the block is given back. On the machine they are functions behind the
   linkage table, with a contract over a list of regions in use: `malloc` returns 0 or the address of
   a region apart from the program, the stack and the regions in use, and `free` ends the use of one.
   Asm never returns 0, so the conclusion has a second case (`Starved`): the machine follows Asm up
   to a call of `malloc` which returned 0. Blocks get their addresses in advance
   (`Env.with`, `Arrives` is stated for all places of later blocks), so that the relation of a value
   and its word does not change along the run.
16. External functions which write memory (`Effect`, `Change`, `Strings`): `memcpy`, `strcpy`, `sprintf` and
   others, by c2c's and elab's `Writer`. A `Service` is a `Meaning` (only reads) or a `Writer`. The effect of a
   call is a list of pieces, given in terms of its arguments, so that the machine side is the same list
   over the argument words (`pour`). Each piece has to go to a variable, a block, or the data of an
   active frame (`Service.Sound`), which one run of the Asm decides.
17. Variables which the program only declares (`stderr`, `stdout`). The image has their address in the global
   offset table. The table of variables leaves them out (`ownIds`), and the certificate says nothing about the
   loaded address (`Certified.outside`). In Asm an access to them has no step, so a program is accepted
   if its run does not use them.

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

* `checkImageWith_terminates` (ImageExternal.lean). From
  `checkImageWith F name p exe fuel = some depth` and the behavior
  `Terminates tr n` of `Open.semantics F p`, the expanded Asm with external functions `F`: every caller, every choice of undefined flags and every
  `call` obeying the contract for the functions that `p` imports have a run
  along one fixed list of addresses, with the events `tr` in that order, and the same conclusion on
  registers and memory as above. `checkImage_answers` is the static form with
  `Enough`. `Answers.unique`: no other run exists.
* `checkImageRaw_answers`, `checkImageRawWith_terminates` (ImageExternal.lean): the same for
  `Raw.semantics F H p`, for any marks `H`, from `checkImageRaw H name p exe = true` (static, with
  `Enough F p depth H`) or `checkImageRawWith F H name p exe fuel = some depth`. For `H = Raw.nowhere`
  this is the statement above.
* `Open.meaning_iff` (AsmexpandProof/Library.lean): the functions `F` of a library `X` are
  the interpretation used by lane c2c.
* `Answers.console` (Functions.lean). The contract for external functions is not empty: with
  `consistent u.imports = true` there is, for every caller with an aligned stack, a machine
  function which obeys it with the meaning of `Console.library` (`write`, `strlen`, `puts`, `putchar`, `printf`), and so the
  bytes do run, with the trace `tr` and the result `n`. The general step is `Coherent.obeys`: such a function exists
  if one machine state never asks for two answers. `console_coherent` proves this for the
  console functions, also for calls of `printf` with several signatures at one entry. `consistent` excludes
  other functions with two signatures: `write(int, void *, int)` and `write(int, void *, long)` want two
  different numbers of bytes from the same register.
* `checkImageWrites_terminates` (ImageExternal.lean). The same as `checkImageRawWith_terminates` for functions that
  write memory: from `checkImageWrites W H name p exe fuel = some depth` and the behavior `Terminates tr n` of
  `Strict.semantics (Open.change W) H p`, every caller, every choice of undefined flags and all functions which
  obey the contract for `W` (`Obeys (.writes W)`) have a run along one list of addresses with the events `tr`, the result
  `n` and the same conclusion on registers and memory. `checkImageServed_sound`, `checkImageServed_terminates` and
  `checkImageServed_inhabited` are the common form for a `Service`.
* For images which import `malloc` the conclusion is this run or `Starved`. `Answers.always` removes the second case for
  images without `malloc`.
* `Answers.allocator` (Allocator.lean) and `Answers.strings` (Strings.lean): the contracts are not empty for images
  with `malloc`, `free` and the functions of `Console.library`, or of `Strings.console` (`memcpy`, `memmove`, `memset`, `strcpy`,
  `strcat`, `sprintf`, ...). With `shareable u.imports = true` or `composable u.imports = true` there are, for every
  caller with an aligned stack and every arena of free memory, functions which obey, and with them the bytes run, unless
  the arena was too small for a call of `malloc`.
* `checkImageRaw_performs`, `checkImageRawWith_performs`, `checkImageWrites_performs` (Perform.lean): these steps in one.
  From acceptance, the check of the imports and the behavior there is one list of addresses with `Answers` and with
  `Performs`, which has no premise about the C library. `checkImageServed_arranged`: a caller together with an arena of any
  size of 16 bytes or more exists for everything accepted.
* `Waits.assisted` (Helper.lean): the code of the three conversion functions of libcompcert.a, as said in
  item 14, for every choice of undefined flags.
* `Image.Table.boots` (Loader.lean:227): for a checked image, a state as a loader leaves it (`Booted`, a statement
  about the PT_LOAD segments, the relocations of the dynamic section and the symbols of the file) is a caller in the
  sense of all theorems above. `checkImage_boots`, `checkImageRun_boots`, `checkImageRaw_boots`,
  `checkImageServed_boots` (Loader.lean:373 to 390) say this for each checker, `checkImageRaw_runs`
  (Loader.lean:403) and `checkImageServed_runs` (Loader.lean:417) restate the two image theorems with `Booted` in
  place of `Caller`, and `Loaded.exists` and `Booted.exists` (Loader.lean:318, 347) show that such states exist for
  every loadable file.
* `checkImageRaw_launches`, `checkImageRawWith_launches`, `checkImageWrites_launches` (Loader.lean:663, 673, 683):
  the three statements of `Perform.lean` from the loaded file. The conclusion `Launches` (Loader.lean:645) has
  neither a table of the checker nor a premise about the C library: for every `Booted` state with RSP = 8 modulo 16
  and every region `[A, A+N)` of 16 bytes or more that is apart from the segments of the file and from the stack
  region and has `A + 16` in its first word, there are external functions that obey the contract, and with them the
  bytes run to the return address of main's caller with the events and the result of the Asm, or to a call of
  `malloc` for which the region is too small. The steps: `Starts` and `checkImage*_starts` (Loader.lean:440 to 466,
  `Performs` with `Booted`), `Image.Table.arena` (Loader.lean:587, the premise `Arena` from the segments),
  `Starts.launches`. `checkImageRaw_bootable` and `checkImageServed_bootable` (Loader.lean:531, 541): such states
  with an arena exist for every accepted image.
* `Loaded.expects` and `Loaded.of_expected` (Loader.lean:157, 174): the function `Loaded.expected`, which the test
  of the loader evaluates, is exactly what `Loaded` says. See "The premises of `Answers`, one by one".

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
  entries of DT_RELA. That the loader applies them is an assumption, stated on the file alone as `Booted`
  (Loader.lean, see "The premises of `Answers`, one by one"). Nothing is assumed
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
  functions and compared, but not stored to a variable or a block of `malloc`, also not
  by `memcpy`.
* A function pointer read from a guarded place (a local variable whose address
  is taken) is not known to be clean, so a call through it is refused.
  Comparisons of function pointers are refused as well.
* External functions take their arguments in registers and on the stack and return numbers, nothing, or an
  address made from an argument. They write only what their `Writer` says. They do not
  call functions of the program (`qsort`). They use the
  stack below the return address and change caller-saved registers and flags. Every
  call is one step of the machine at the PLT entry. The code of the library, the
  dynamic loader, symbol versions and interposition are not modelled. The function
  whose existence is proved returns at once and owns no memory. That the C library's
  functions obey the contract is an assumption.
* Vector registers: only the low 64 bits exist in the model, and only scalar
  instructions, and bitwise ones whose upper halves do not matter, are used. MXCSR is assumed to be the default (round
  to nearest, exceptions masked, no flush to zero). The payload of a NaN is that of
  CompCert's x86 semantics.
* Flags correspond where an instruction reads them (`Visit.flags`), not everywhere.
* The direction flag is assumed to be clear, as the ABI requires at the entry of a function and
  no instruction of the program changes it.
* A small structure copied from the stack to a variable needs a run of the Asm
  (`checkImageRawWith`), because the certificate does not know whether the bytes are part of an
  address in the stack.
* Conversion functions of libcompcert.a are covered only for the exact instructions of
  `runtime/x86_64`, in programs with a run.
* Not covered: volatile variables, `va_arg` and its functions in libcompcert.a, `bsr` (no meaning in
  `Asm.exec`, and CompCert gives `__builtin_clz` no semantics), callbacks from the library, values of
  variables of the C library.
* 19 is accepted by the checkers, but it has no defined result in CompCert's
  semantics: it writes a bit-field of an uninitialized local structure. So the
  theorem does not apply to it, and it is not in the tests any more.

## The premises of `Answers`, one by one

`Answers F L depth pcs tr n` (Environment.lean:264) is the conclusion of every image theorem: for all `bias`, `s`,
`D` and `choices` with `Caller L bias depth s`, `D.Fits L bias depth s` and `Obeys F L D bias depth s` for every
call, the bytes run along `pcs` with the events `tr` to the return address with the result `n`, or `malloc` returned
null on the way. The theorems themselves have two more premises: the checker accepts, and the expanded Asm of the
program has the behavior `Terminates tr n`. What each premise says, and what became of it:

| Premise | In plain words | State |
|---|---|---|
| `Caller.rip` | RIP is at the first byte of `main`, moved by the bias | assumed (start-up code); now `Booted.rip`, about the symbol `main` of the file |
| `Caller.code`, `Caller.data` | every function and constant has the bytes that the checker decoded, every variable its initial contents, with the addresses in them moved by the bias | **proved** from `Booted.loaded` (`Image.Table.boots`) |
| `Caller.still` | a file of type ET_EXEC with absolute addresses in its code is at bias 0 | now `Booted.still`: every ET_EXEC file is at bias 0, read from the header (`e_type` = 2) |
| `Caller.range`, `Caller.extent` | no function, constant or variable wraps around 2^64 | **proved** from `Booted.mapped` (no segment wraps) |
| `Caller.room`, `Caller.high` | RSP is above `depth`, and RSP + 8 does not wrap | assumed, unchanged (`Booted.room`, `Booted.high`) |
| `Caller.apart`, `Caller.clear` | the `depth` bytes below RSP and the return slot meet no function, constant or variable | **proved** from `Booted.apart`: they meet no segment of the file (tested, see below) |
| `depth` | bytes of stack below the return slot that the program may use | without a run 8388600 (`External.Enough.full`: the stack block of the expanded Asm semantics, 8 MiB, less the return slot), with a run the depth that the checker measured (8 to 1032 bytes in the programs of `tests/binary-calls.sh`). A statically accepted image may also take its depth from a run that only measures: `External.survey (fun _ => true) F p fuel H = some d` gives `External.Enough F p d H` (`survey_sound`, External.lean:1315) |
| `D.Fits` | the memory of the library is apart from the stack region, from code and from the variables of the program, and RSP is 8 modulo 16 at the entry | `Performs` and `Starts` replace `D` by an arena `[A, A+N)` of free memory; that it is apart from code and variables is **proved** when it is apart from the segments (`Image.Table.arena`); the alignment stays assumed (tested, see below) |
| `Obeys` | every external function returns to its caller, keeps the callee-saved registers and the stack above its return address, writes only its own memory (and what its `Writer` says), and gives the value and the events of its meaning; `malloc` gives a new block or null | **removed** in `Performs` and `Starts`: functions that obey exist (`Answers.allocator`, `Answers.strings`). That the real C library obeys stays an assumption |
| `choices` | undefined flags and the answers of the library | universally quantified, no premise |

`Booted u bias depth s` (Loader.lean:215) is the new form of `Caller`. It does not mention the lists of functions and
variables that the checker made, only the file and the names of the program:

* `loaded` (`Loaded`, Loader.lean:34): for every PT_LOAD segment and every *settled* address `a` in it (`p_memsz`
  bytes from `p_vaddr`), memory at `bias + a` holds the byte of the file, or zero behind `p_filesz`, unless an entry
  of DT_RELA or DT_JMPREL covers `a`. If an entry of type R_X86_64_RELATIVE covers it, memory holds the corresponding
  byte of `bias + addend`. Nothing is said about the eight bytes of other entries (GLOB_DAT, JUMP_SLOT: they get
  addresses from other files) and nothing about memory outside the segments. Settled (`Image.Settled`,
  Loader.lean:22) are all addresses of a segment that is not writable, and in a writable segment those inside an
  object symbol which carries the name of an identifier of the program.
* `still`, `mapped`, `rip`, `room`, `high`, `apart` as in the table.
* All registers but RIP and RSP, all flags and all other memory are arbitrary.

A false statement and its counterexample: the first form of `Loaded` (638020d) said this of every byte of every
segment. For a real process that is wrong, so the premise could not have been met. glibc 2.35 rewrites entries of the
dynamic section in place (in a PIE it adds the bias to the values of DT_GNU_HASH, DT_STRTAB, DT_SYMTAB, DT_PLTGOT,
DT_JMPREL, DT_RELA and DT_VERSYM, and in every file it fills DT_DEBUG), and with lazy binding it fills the
second and third word of the table at DT_PLTGOT. Smallest case: `tests/c/01_return42.c` as PIE, 30 to 36 bytes of
`.dynamic` differ from the file at `main`, the first at link-time address 0x3e79; as ET_EXEC with `printf`, 6 bytes
of `.dynamic` and 12 of `.got.plt`. All of them are in the writable segment and in no symbol, which is why `Settled`
leaves that part open. Found by `tests/binary-loaded.sh` (below) before it had the restriction, and kept there as the
control that the comparison can fail.

Test of these premises against real processes: `tests/binary-loaded.sh` compiles every program of `tests/c` with
`lcc` as PIE and as ET_EXEC, starts it under gdb with a random load bias, stops at the first instruction of `main`
and compares the memory of the segments with what the Lean definition says: `tests/BinaryLoaded.lean`, compiled to
native code, prints `Loaded.expected` for the file and the bias, and `Loaded.expects` and `Loaded.of_expected`
prove that this function is `Loaded` for settled addresses. `tests/binary-loaded.py` computes the bytes a second
time by hand and requires the two to agree. Which addresses are settled is decided by the script, and it checks
more than the definition claims: all object symbols of the symbol table, not only those of the program. It also
checks that RSP is 8 modulo 16, that 8388600 bytes below RSP reach no segment, that the direction flag is clear
and that MXCSR is 0x1f80, and it reads the start-up code off the file (see below). The process is stopped at its
first instruction and then at the address of `main` itself, so that no instruction of `main` has run. Result on
2026-12-29 (glibc 2.35, gdb 12.1): the 168 images of `tests/c` and the 34 of `tests/binary`, no difference; the
control over all bytes differs, and an image with a changed operand in `_start` is refused (by hand). This is a
test on one system, not a proof about the loader.

`Image.Table.boots` proves `Caller` from it. The work is in `Loaded.plain` (a settled range that no relocation
touches holds the bytes of the file) and `Loaded.data` (a settled range in which only RELATIVE entries lie holds
`relocated (relative exe) bias ...`, which is how `Image.parts` describes a variable), and in facts that the image
checker already established: a function is in a segment with flags R+X (`Image.Fn.executable`) and no relocation
touches it, a constant of the pool is in a segment that is not writable (`Image.pool`), and a variable is an object
symbol with the name of its identifier (`Image.Var.at_`). `Booted.exists`: for a file with `Loadable`, every bias
(0 for ET_EXEC) and every `sp` with `depth < sp`, `sp + 8 < 2^64` and all segments below `sp - depth` there is a
`Booted` state, so the theorems are not empty. `Image.Table.bootable` adds an arena above the stack for `Starts`.
Kind of evidence: `boots`, `runs`, `starts`, `launches` and the existence statements are semantic proofs, for all
files. That real loaders produce `Booted` states is an assumption, supported by the test above.

All premises of the strongest statement, `checkImageRaw_launches`, in plain words: (1) `checkImageRaw` accepts the
expanded Asm and the file; (2) the file imports each library function under one signature (`shareable`, decided by
evaluation); (3) the expanded Asm terminates with the trace and the result in `Raw.semantics` with the meaning of
`Console.library` for its external functions; (4) `depth` suffices, which 8388600 always does, and so does the depth
measured by `External.survey`; (5) the first state
is `Booted`: RIP at `main`, the settled bytes of the segments as in the file with RELATIVE relocations applied,
ET_EXEC at bias 0, no segment wraps, `depth` bytes below RSP and the return slot meet no segment; (6) RSP is 8 modulo
16; (7) a free region apart from segments and stack starts with the word `A + 16`. Then functions that obey the
contract exist and with them the bytes return, unless `malloc` ran out of the region. Not concluded: that the C
library of the system is such a function. Outside the model as before: pages and permissions, signals, threads,
the direction flag, MXCSR.

What is still assumed about the start, and why it cannot be proved here:

* *The loader.* That `execve` and the dynamic loader leave memory as `Loaded` says is a statement about the kernel
  and `ld.so`, whose code is not in the model. `Loaded` is the part of their specification (ELF gABI, PT_LOAD and
  DT_RELA with R_X86_64_RELATIVE) that the theorems need.
* *The start-up code.* `_start` of the start-up object (crt1.o or Scrt1.o) is in the image, but it reaches `main` only through
  `__libc_start_main` in libc.so, which gets the address of `main` in RDI and calls it. So `rip` at `main`, the
  alignment of RSP and the stack below it are properties of the C library. Tested, not proved:
  `tests/binary-loaded.sh` reads off every image that the entry point has the instructions of glibc's `_start`,
  that their operand for RDI is the address of the symbol `main`, and that the call goes through a word with a
  GLOB_DAT relocation for `__libc_start_main`. The machine model has no `push`, `pop` and `and` on RSP, so there is
  no statement about running these instructions.
* *The stack.* The premise says that `depth` bytes below RSP belong to nothing else. The model has no pages, so it
  does not say that they are mapped. Without a run `depth` is 8388600: a process with the usual limit of 8 MiB has less
  below `main` (arguments, environment and the frames of the start-up code take part of it), so for real processes
  the static theorems need a larger limit (`ulimit -s`), or a run, which gives the exact depth. A static bound for
  programs without recursion (longest path in the call graph) is the natural next step; it needs the invariant that
  the chain of return addresses in Asm memory follows the call graph, and is not done.
* *Outside the model*, as before: paging and permissions, signals, other threads, the direction flag (clear) and
  MXCSR (default) at the entry.

## Upstream findings

Two findings, reproduced with ccomp 3.17. Nothing was reported to anyone. The first is wrong code, the second a
gap in the semantics with right code.

### Dense switches: wrong code in CompCert 3.17 and here

The printer of x86-64 `Pjmptbl` uses the index as a 64-bit register, but
`Pmovls_rr` (truncation) prints nothing, and the ABI leaves the upper halves of
32-bit arguments and results open. So this closed program with defined behavior
stops with a segmentation fault, compiled by ccomp 3.17 (default and `-O0`) and by lcc:

```c
int pick(long x) { switch ((int)x) { case 0: return 10; /* ... */ case 9: return 14; default: return 1; } }
int main(void) { return pick(0x500000002L); }      /* case 2 */
```

`ccomp -interp` and gcc give the value of case 2. The same happens with
`switch (ext(...))` if a separately compiled `int ext(long)` leaves other bits in the upper half
of RAX, as clang -O2 does for `return (int)x`. The Asm semantics is right, the
defect is in the printer, outside of CompCert's proof. A repair would print
`movl r, r` first. The production compiler is unchanged. `checkImage` refuses such images
(`tests/binary/jump_upper.c`), and accepts jumps with an index of which
the upper half is provably zero (48, 58, `tests/binary/jump_table.c`, `jump_calls.c`).
A dense switch on a parameter is accepted if every call in the program provides a zero
upper half. The function alone would not be right for callers from other compilers.
For other indices one run of the Asm decides (`checkImageRun`): `long_switch.c` has a dense switch on
`long long` and is accepted, `jump_upper.c` is refused also with a run.

### Bit-fields of local structures: no behavior for the first store

```c
struct s { unsigned a : 3; unsigned b : 5; };
int main(void) { struct s x = { 5, 7 }; return x.a + x.b; }
```

`ccomp -interp` of 3.17 stops with "Stuck state: in function main, expression `<loc x> = 5`", "ERROR: Undefined
behavior". The program compiled by ccomp returns 12. The same happens without an initializer
(`struct s x; x.a = 5; return x.a;`: stuck in the interpreter, 5 when compiled). Read off the sources:
`store_bitfield_intro` (cfrontend/Cop.v:1135, and the same rule in the port) asks
`Mem.loadv (chunk_for_carrier sz) m addr = Some (Vint c)`, so the storage unit has to hold a defined integer
before the first store into it, and the stuck expression shows that the initializer of a local is elaborated into
stores of the members. C gives both programs a value: after the stores all named bits are set. So CompCert C has no
behavior for a local structure whose first access to a storage unit is a store to a bit-field, its theorem says
nothing about such a program, and the generated code is nevertheless the expected one. `lcc` behaves the same and
stays as it is. It concerns 19, 54 and 66 of `tests/c`: their images can be accepted, but no statement with a
behavior applies. Whether this is known upstream was not looked up.

## Tests

```
lake build LCC.X86.Binary.Calls.Visit LCC.X86.Binary.Calls.ImageExternal \
  LCC.X86.AsmexpandProof.Library LCC.Cparser.ObjectConsole
RUNTIME=... tests/binary-calls.sh          # about 20 minutes
```

The test program is compiled to native code (`tests/lean-native.sh`). Every
program is tested as PIE and as ET_EXEC. The columns say which checker accepts it.

| Checker | Programs of `tests/c` |
|---|---|
| `check` (object and image) and `checkImage` | 01-08 11 16 17 20 21 24 26 29 32 34, `pc32.c` |
| `checkImage` | 13 18 23 25 28 33 35, `jump_table.c`, `jump_calls.c`, `swap.c` |
| `checkImage`, output of `printf` and others by `checkImage_answers` | 14 15 48 52 56 59 64 69 73 74 83 84 |
| `checkImage`, long run not made | 38 40 41 42 43 47 60 |
| `checkRun` (first two) and `checkImageRun` | 10 12, 09 31, `moves.c`, `long_switch.c` |
| `checkImageWith` (with a run of the Asm) | 27 30 36 45 46 55 58 70 71 79 81, `unsigned_long.c` |
| `checkImageRaw` (copies of bytes) | 11 21 29 |
| `checkImageRawWith` | 53 68 77 78 |
| `checkImage`, with `malloc` and `free` | `heap.c` |
| `checkImageWrites` | `strings.c` (`memcpy`, `strcpy`, `sprintf`, ...), `declared.c` (`stderr`) |
| certificates accepted, run refused | `overflow.c` (a `memset` over a return address) |
| none | `jump_upper.c` (the wrong code below) |

39 (static since the ranges, before: depth 136, 25 s), 45 (depth 744, 185 s) and 46 (depth 760, 581 s) ran once
by hand before the takeover and are not in the script. The table follows the default lists of the script as of
385d0c3; the static count of all 84 programs is in the next section.
The replay on the machine model with other registers, flags, stack contents, bias and
return address follows the predicted trace, prints what the native program prints and ends with the
variables of the Asm memory. One changed bit at every byte of code, data, constants and jump tables is rejected,
except redundant encodings, which run to the same result, and so is every changed bit of the
relocations, symbols and stubs on which variables and imports depend. The library calls
are answered by an executable console, which overwrites the free stack and all caller-saved registers.

`tests/binary-loaded.sh` (3 to 10 minutes, needs gdb) is the test of the premise about the loader described under
"The premises of `Answers`, one by one": 168 images, status 0.

Not accepted: 22, 51, 75 and 76 (`va_arg`), 61, 63, 65, 80 (volatile, variadic definitions), 67 and 82
(`bsr`), 49 (a call through a pointer in a structure of the caller's frame), 50 (`qsort`).
44, 72 and others have accepted certificates, but their runs are too long or have no behavior in the semantics.

Surveys by hand of other programs, PIE and ET_EXEC:

* c-testsuite: 207 of the 208 programs which `lcc` compiles are accepted, 192 of them statically. The other
  one (00189) writes to `stdout`, so its run stops there.
* CompCert's `test/regression`: 67 files give a program here (the others need options or another target, or have no
  `main`), and 48 of them have a behavior here with exit code 0. These are accepted with the native output,
  except builtins-arm (`__builtin_bswap16`), builtins-x86 (`minsd`) and extern2 (stores the address of a library function).
  The others stop in the semantics (volatile, `va_arg`, FMA, library functions without a meaning).
* CompCert's `test/c`: accepted statically: binarytrees, fib, integr, lists, nbody, nsieve, nsievebits,
  perlin, qsort, spectral, vmach. This is about the images only. Most of these programs read `argc`,
  which has no value in CompCert's initial state, so they have no behavior there and the theorem says nothing about them. The same
  holds for almabench, fannkuch, fft, fftsp, knucleotide, bisect and mandelbrot (`argc`, or a function
  without a meaning here such as `fmod`), whose images are accepted with a run up to that point.
  aes, sha1, sha3 and siphash24 have a behavior. With a shorter benchmark loop they
  are accepted with a run (31042, 24505, 233087 and 50433 steps, output as native). With the
  original loops, and for chomp, fftw and vmach, 10^6 steps are not enough.

## Static acceptance: which check refuses what

`tests/binary-survey.sh` compiles the 84 programs of `tests/c` with `lcc` as PIE and as ET_EXEC and asks
`tests/BinaryCallsSurvey.lean` for the first check that fails. Nothing is executed, neither the Asm nor the image. A program
counts as static only if both images are accepted by `checkImage` (or by `checkImageRaw` when it copies bytes without a
value). "run" means: the certificates are accepted, but some lines are guarded, so `checkImageRun` and its relatives
have to evaluate the Asm once. The table says nothing about whether the program has a behavior in the semantics (19 has
none) and whether such a run ends within the fuel. Result at b823fd7 (2026-12-24, the takeover):

```
programs: 84, static: 44, with a run of the Asm at best: 29, refused: 11
refused   5  not certified (va_arg, variadic definitions)    22 51 65 75 76
refused   2  instruction without a machine form (bsr)        67 82
refused   1  call through a register that is not clean       49
refused   2  volatile variable                               61 80
refused   1  function iabs (variadic)                        63
run      15  load through a pointer with an index            09 27 30 36 44 45 46 54 57 58 62 66 68 71 77
run      10  store through a pointer with an index           09 27 30 36 44 45 46 68 71 77
run      10  comparison or difference of addresses           10 12 27 50 52 55 58 70 71 77
run       8  load through a pointer                          10 12 27 36 45 46 50 71
run       6  copy of bytes through an unknown address        11 21 53 62 77 78
run       4  store through a pointer                         10 36 45 46
run       4  call through a register                         31 70 78 81
run       2  string move                                     68 77
run       1  store of a float through a pointer              39
run       3  code of __compcert_i64_dtou or _utod            55 57 79
```

A program appears in every class of which it has a line. With `-lines` the script prints each guarded line with the
facts of its certificate.

After two steps of this lane (numbers in registers at 8db9b85, ranges of frame data in registers after it), counted by
the same script on 2026-12-24:

```
programs: 84, static: 48, with a run of the Asm at best: 25, refused: 11
refused   5  not certified (va_arg, variadic definitions)    22 51 65 75 76
refused   2  instruction without a machine form (bsr)        67 82
refused   1  call through a register that is not clean       49
refused   2  volatile variable                               61 80
refused   1  function iabs (variadic)                        63
run      15  load through a pointer with an index            09 27 30 36 44 45 46 54 57 58 62 66 68 71 77
run      10  store through a pointer with an index           09 27 30 36 44 45 46 68 71 77
run       9  comparison or difference of addresses           10 12 27 50 55 58 70 71 77
run       8  load through a pointer                          10 12 27 36 45 46 50 71
run       4  call through a register                         31 70 78 81
run       4  copy of bytes through an unknown address        53 62 77 78
run       3  store through a pointer                         36 45 46
run       2  string move                                     68 77
run       3  code of __compcert_i64_dtou or _utod            55 57 79
```

Counted again on 2026-12-29 at 0d81cd6 (the checkers are unchanged since 385d0c3): the same numbers and the same
lines. The script now also says what each program with a run would need at once, where "index" stands for the two
classes with an index, "pointer" for loads, stores, copies of bytes and string moves through other pointers, and
"library code" for the conversion functions:

```
needs     5  index                                                   09 30 44 54 66
needs     5  index + pointer                                         36 45 46 62 68
needs     3  comparison + index + pointer                            27 71 77
needs     3  comparison + pointer                                    10 12 50
needs     2  call through a register                                 31 81
needs     1  call through a register + comparison                    70
needs     1  call through a register + pointer                       78
needs     1  comparison + index                                      58
needs     1  comparison + library code                               55
needs     1  index + library code                                    57
needs     1  library code                                            79
needs     1  pointer                                                 53
```

So no single class with a small rule is left: every remaining program needs bounds on an index, facts about
pointers kept in memory, calls through tables, or definedness of an argument. The largest step is the index. In
09, 54 and 66 every guarded line is in a counted loop of one shape (read off the assembly):
`xorl r, r; L: ... movslq r, i; access c(base, i, scale) ...; leal 1(r), r; cmpl $N, r; jl L` with `base` a range
of the own frame. 30 (`itoa10`: the number of digits bounds the index) and 44 (bounds that are variables) are not of
this shape. What the rule needs, none of it done: a fact "the Asm value of r is `Vint n` with `0 ≤ n < N`" in `Abs`
(it speaks of the Asm state only, unlike a range), set by `xorl r, r` and `movl $c, r`, moved by `mov` and by
`leal c(r)` without overflow, kept on callee-saved registers over external calls (54 calls `printf` in the loop),
dropped when the register is written; a fact about the flags after `cmpl $N, r` which lets the taken edge of `jl`
lower the bound to `N` (needs `eval_testcond` on `compare_ints`); `movslq` to a 64-bit bound; `Abs.Aimed` with an
index (`c + (N-1)*scale + size` within the range); and in the inference a widening to the constants of the
compare instructions of the function, because the bound at the loop head is found only if it is guessed. Expected
effect: 09, 54 and 66 static, 51 in all. But only 09 would gain a theorem: 54 and 66 have no behavior in CompCert C
(see the last section), so the step is worth less than the count says.

52 became static with the first step, 11, 21 and 39 with the second. No image went the other way: the two outputs
were compared line by line (168 images). In the programs that still need a run the guarded lines became fewer
(10: 6 to 2, 78: 19 to 5, 53: 6 to 3, 45: 52 to 44).

### Numbers in registers (8db9b85)

`Abs.after` now knows that MOV, LEA, ADD, SUB and CMOV give a number when all their operands are numbers
(`derived`, `Scalar.addl`, `Scalar.subl`). Before, only the results of 32-bit instructions and of loads of small
chunks were numbers, so that `cmpq` on a pointer difference kept in a 64-bit register was guarded.

### Ranges of frame data in registers (`Abs.wide`)

A certificate may now say of a register that it holds the address of N bytes of data of an active frame
(`Abs.wide : List (Reg × Nat)`), and a function may require this of its callers (`Fn.wide`, checked by `Meets` at
every direct call and tail call, and by the guard of an indirect one). A range starts at `leaq c(%rsp), r` when `c`
lies in the data area of the frame (`Abs.aims`: N is the distance to the end of the area), it is copied by
`mov r, r'`, and it ends when the register is written, at a call (caller-saved or not), at `leave`, at a string
move, and at a jump table. A load, a store, a vector move and either side of a copy of bytes through
`c(r)` with `c + size ≤ N` need no guard any more (`Abs.Aimed`; rules `readAny`, `writeAny`, `anyV`, `Paired`).

What is proved: the invariant `Wide E rs m A e` (Simulation.lean) is a conjunct of `Match`. It says that every
register of `A.wide` holds a stack address at a position `j` for which `Active` (the same predicate the guards use:
the data area of the function or of a caller found through the return addresses in Asm memory) gives bounds
`lo ≤ outer - j` and `outer - j + N ≤ hi`. It is kept by every rule (`Fn.Flows` instead of `Fn.Reaches`; the six rules
which end all ranges still use `Reaches`, whose next line may claim none). The two lemmas that carry the weight are
`Active.stays` (Frames.lean: a store into the data of an active frame keeps the data areas of all active frames,
because the return addresses which lead to them are elsewhere) and `Wide.aimed` (Pointer.lean: an access through a
range is inside `Active` bounds, which is what `Readable`, `Writable`, `From` and `Into` ask of a guarded line). At a
call the callee sees the range one frame up (`Active.enter` in `Facts.push`), at a tail call the frame is empty
and the range belongs to a caller (`Wide.take`, `Active.lifted`).

Limits, each with the reason:

* Nothing with an index (`(r, i, 4)`), and nothing after `add` or `lea` on the register: there is no bound for the
  index, and `p + 4` may be past the end. The classes "with an index" above are all of this kind.
* A range does not survive a call. For a register which the callee saves this could be proved (the frames above do not
  change), but `Resumes` would have to carry it; not done.
* After a copy of bytes into a range all ranges are forgotten (`Abs.through`), except when the target is in the own
  frame through RSP. `Wide.stays` would allow to keep them.
* A range is not put into memory: a spilled pointer to a local is an unknown value after the reload.
* The inference (untrusted, `Infer.lean`) gives a function the least range over all its call sites, and gives a range
  up when it shrinks a second time, so that the number of rounds stays bounded (64 per function instead of 34).

Tests: three `#guard`s of `tests/BinaryCalls.lean` said that a store through the address of a local is refused without
a run, which was the old limit. They now say that it is accepted inside the data, and six new ones say that it is
refused past the end, before the start, with a wider chunk, after `add`, after `leave`, and that those lines are still
accepted under the condition on the run. `tests/binary-calls.sh` has 11 and 21 in its first list (no run needed) and
52 and 74 under `-print`; see the log for the failure this repairs.

What each class would need:

* *Pointers with an index, and pointers read from memory* (`a[i]`, `p->next`, `*p++` in a loop). The condition of the
  guard is that the access stays in the data of an active frame, in a variable or in a block of `malloc`. It does not
  follow from the behavior of the expanded Asm: there a store through `a + i` over a saved register, a back link or the
  return address of `main` has a step, and the theorem's conclusion would be false for such a program. So the condition
  is a consequence of the memory safety of the source program only, and it has to come through the compiler: the
  invariant of `Stackingproof` (a Linear stack block is the data area `[fe_stack_data, ...)` of the Mach frame) would
  have to be exported as a property of the Asm run. Those modules are frozen. The request is on the board. Without it
  the checker needs bounds on indices (intervals and loop conditions). For loops with a constant bound over an array
  of the own frame the pieces are there since the ranges above: 09, 54 and 66 have one or two such lines and nothing else.
* *Calls through a register*. The Asm value has to be the first instruction of a function. A clean code pointer is
  related to the machine word `address + offset`, where the offset of Asm counts instructions and that of the machine
  bytes, so offset 0 is needed and `Clean` does not give it: `leaq 1(%r8), %r8` keeps a register clean. The pointers of 31, 78 and 81 are read
  from writable tables, so a fact about registers alone does not help; all variables would have to hold entries only,
  and then `p + 1` could not be stored to a variable any more, which programs accepted today do.
* *Conversion functions of libcompcert.a*. The path through their code depends on the argument, and Asm has a step
  also for an argument without a value. The certificate has no fact "this register holds a number".

## Next steps

0. Bounds of indices in counted loops, as described at the end of "Static acceptance" (09, 54, 66). Then a static
   bound of the stack for programs without recursion, which would replace the 8 MiB of the static theorems, and
   `push`, `pop` and `and` on RSP in the machine model, so that the run of `_start` up to its call is a statement.
1. Addresses of locals in variables and in blocks of `malloc`, and function pointers read from local
   structures (49). Both limits come from `Clean`: today nothing is known of a code pointer in a register, because it
   may be a return address read from old stack contents. In Asm a function pointer has offset 0 and a return address another offset,
   so the relation could fix the machine word of every pointer except those in return slots. Arithmetic on
   code pointers then has to be excluded, statically or by a guard.
2. The conditions of guarded lines and of `Service.Sound` without a run. They follow from the memory safety of the source
   program, and the premise would have to come through the compiler passes (`Stackingproof` has it as an invariant).
3. `argc` and `argv` in the initial state, callbacks from the library (`qsort`), variables of the library, `va_arg`.
4. ROLW (`__builtin_bswap16`), MINSD, MAXSD and FMA in the decoder. BSR needs a meaning in `Asm.exec` first.
5. A repair of the jump table above in the printer, and a report to the authors of CompCert. Both are not done.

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
* 2026-12-24 08:20 · External functions (14, 27, 30), imports through the linkage table.
* 2026-12-24 08:50 · Path of a lazily bound import to the resolver, string constants merged
  by the linker, tests with mutations of everything an import depends on.
* 2026-12-24 09:35 · Floating point (18), constants outside of variables, stack and vector arguments
  of external functions, programs with several imports per C function (`Image.Shape`): 15, 36, 52, ...
* 2026-12-24 10:05 · 64-bit immediates in memory (`Fn.means`), native test program, long programs
  without a run. `tests/binary-calls.sh` in full for 5116d78: status 0.
* 2026-12-24 10:35 · Jump tables (48), and the defect of dense switches above.
* 2026-12-24 11:00 · Upper halves of parameters and results (58), test options from the source (11, 21, 53).
* 2026-12-24 11:35 · String moves (77, `moves.c`). Machine words are read from bytes modulo 256: a cell of the
  model memory may hold any number, and copied cells need not be bytes.
* 2026-12-24 12:00 · Copies of bytes without a value, over `Raw.semantics` (11, 29, 53, 77, 78).
* 2026-12-24 12:20 · Functions which obey the contract exist (`Answers.console`). `tests/BinaryCalls.lean`
  passes.
* 2026-12-24 12:35 · Conversion functions of libcompcert.a are run as code of the image: 55, 79 and
  `unsigned_long.c` pass as PIE and ET_EXEC with their mutations.
* 2026-12-24 13:50 · `malloc` and `free` in the expanded Asm and in images (37, `heap.c`), static comparisons of clean
  addresses. In full for 616abfe: `tests/binary-calls.sh` status 0.
* 2026-12-24 14:20 · `Answers.allocator`. External functions which write memory: `checkImageWrites` and its theorem.
* 2026-12-24 14:48 · `Answers.strings`, `strings.c`, `overflow.c`. An index of a jump table after a mask has a zero upper half.
* 2026-12-24 15:10 · Variables which are only declared (`declared.c` with `stderr`), 68.
* 2026-12-24 15:40 · Dense switches on 64-bit values with a run (`long_switch.c`), BSWAP (`swap.c`). Survey of `test/regression`.
* 2026-12-24 16:05 · `Perform.lean`. At 915963a: `lake build LCC lcc` status 0, `tools/check-proof-boundary.sh` passes,
  `tests/binary-check.sh`, `tests/binary-loop.sh`, `tests/loop-trace.sh` status 0. `tests/binary-calls.sh` in two halves: the first
  (82 images of 41 sources) status 0; the second is running. With `Perform.lean`: `lake build LCC` status 0,
  `tests/BinaryCalls.lean` passes (88 theorems).
* 2026-12-24 16:20 · Takeover by another agent. Tip b823fd7, clean tree. `lake build LCC`: "Build completed
  successfully (3026 jobs)". The result of the second half of `tests/binary-calls.sh` of the entry above was never
  recorded. `tests/binary-survey.sh` and `tests/BinaryCallsSurvey.lean`: the table of refusals above.
* 2026-12-24 16:55 · 0a317b4 survey, 8db9b85 numbers by MOV, LEA, ADD, SUB, CMOV: 45 static. The full
  `tests/binary-calls.sh` at 8db9b85 FAILED after 26 minutes with status 1, "uncaught exception: conditions are not
  needed", at 52_strlib: the default list had 52 under `-run-print`, and the test refuses a program listed as
  needing a run when the static check accepts it. Everything before it in the list passed. 74 was in the same list
  and static already at b823fd7, so the second half of the run mentioned at 16:05 cannot have passed either.
* 2026-12-24 18:20 · Ranges of frame data in registers: 48 static (11, 21, 39). `lake build LCC`: "Build completed
  successfully (3026 jobs)". `tests/BinaryCalls.lean` passes with the changed and new guards.
  `tests/binary-calls.sh -pair 11 21 -print 52 74`: status 0 (8 images, all mutations rejected). The default
  lists are repaired.
* 2026-12-24 18:30 · Stopped by the user in the middle of the loader step. The full `tests/binary-calls.sh` at 385d0c3
  was stopped with it after 17 sources, all passing up to there; no status.
* 2026-12-29 00:50 · Resumed. 638020d: `Loader.lean` (`Loaded`, `Booted`, `Image.Table.boots`, `Booted.exists`,
  `checkImageRaw_runs`, `checkImageServed_runs`). `lake build LCC`: "Build completed successfully (3027 jobs)".
  `tests/BinaryCalls.lean` passes, 102 axiom lines, all within `propext`, `Classical.choice`, `Quot.sound`. The
  external functions that write memory (goal 2): the exact statement of `checkImageWrites_terminates` and the check
  that lane elab composes it from raw text are on the board, entry of 2026-12-24 16:42.
* 2026-12-29 01:00 · 3073c60: `Starts`, `checkImageRaw_starts`, `checkImageRawWith_starts`, `checkImageWrites_starts`,
  `Booted.arena`, `Image.Table.bootable`. `lake build LCC lcc` status 0, `tools/check-proof-boundary.sh` passes,
  `tests/BinaryCalls.lean` passes (109 axiom lines).
* 2026-12-29 01:15 · 773ecd3, 0d81cd6: the first `Loaded` was false of real processes (the dynamic section and the
  table at DT_PLTGOT, see the counterexample above); now it speaks of settled bytes only. `tests/binary-loaded.sh`:
  168 images, status 0. `tests/binary-survey.sh -lines` again: 48 static, 25 with a run, 11 refused, as before.
* 2026-12-29 01:20 · 5e41d75: `Image.Table.arena`. `lake build LCC` status 0, `tests/BinaryCalls.lean` passes (112
  axiom lines).
* 2026-12-29 01:25 · 6bc96a7: `Launches` and the three `_launches` theorems. Board entry.
* 2026-12-29 01:40 · 57193ba: `Loaded.expected` with `Loaded.expects` and `Loaded.of_expected`; the loader test takes
  its bytes from the Lean definition (`tests/BinaryLoaded.lean`). `tests/binary-loaded.sh`: 168 images, status 0.
  `lake build LCC` status 0, `tests/BinaryCalls.lean` passes (117 axiom lines).
* 2026-12-29 01:52 · `tests/binary-check.sh`, `tests/binary-loop.sh`, `tests/loop-trace.sh`: status 0 each. The full
  `tests/binary-calls.sh` at 638020d was stopped by a time limit of 60 minutes on a loaded machine after 127 of its
  150 images, all passing in order (everything up to `strings.c` as PIE). The rest (`-write`, `-static`, `-refused`,
  `-unsafe`) was started again by itself; see the next entry. `tests/binary-calls.sh -run-print N` for 54, 66, 57,
  62, 50: status 1, "expanded Asm did not return"; for 44: stopped after 5 minutes.
* 2026-12-29 02:08 · The rest of `tests/binary-calls.sh` (`-write strings.c declared.c -static 37 38 40 41 42 43 47 60
  -refused jump_upper.c -unsafe overflow.c`, 24 images): status 0. With the 127 images before, every image of the
  default lists passed once at the checkers of the tip, in two runs. `tests/binary-loaded.sh tests/c/*.c
  tests/binary/*.c` with the check of the start-up code: 202 images, status 0. An upstream finding about
  bit-fields of local structures is under its heading.

## Coverage of the 84 programs of `tests/c`

Counted by `tests/binary-survey.sh` on 2026-12-29 at 0d81cd6, both images (PIE and ET_EXEC) of each program, nothing
executed. "Static" means: `checkImage` or `checkImageRaw` accepts, so `checkImageRaw_runs` and, for the library
functions that `Console.library` knows, `checkImageRaw_starts` apply to the image, under the premises listed in
"The premises of `Answers`, one by one" and provided the expanded Asm has a terminating behavior (19 has none).
"With a run" means: only `checkImageRun`, `checkImageRawWith` or `checkImageWrites` can accept, after evaluating the
Asm once within the fuel (`checkImageServed_runs`, `checkImageRawWith_starts`, `checkImageWrites_starts`).
The end-to-end statement from C text is composed by lanes elab and integration, not here.

```
programs: 84, static: 48, with a run of the Asm at best: 25, refused: 11
static:  48  01 02 03 04 05 06 07 08 11 13 14 15 16 17 18 19 20 21 23 24 25 26 28 29 32 33 34 35 37 38 39 40 41 42 43 47 48 52 56 59 60 64 69 72 73 74 83 84
run:     25  09 10 12 27 30 31 36 44 45 46 50 53 54 55 57 58 62 66 68 70 71 77 78 79 81
refused: 11  22 49 51 61 63 65 67 75 76 80 82
refused   5  not certified                                           22 51 65 75 76
refused   2  instruction without a machine form                      67 82
refused   1  call through a register that is not clean               49
refused   1  variable ticks                                          61
refused   1  function iabs                                           63
refused   1  variable trace                                          80
run      15  load through a pointer with an index                    09 27 30 36 44 45 46 54 57 58 62 66 68 71 77
run      10  store through a pointer with an index                   09 27 30 36 44 45 46 68 71 77
run       9  comparison or difference of addresses                   10 12 27 50 55 58 70 71 77
run       8  load through a pointer                                  10 12 27 36 45 46 50 71
run       4  call through a register                                 31 70 78 81
run       4  copy of bytes through an unknown address                53 62 77 78
run       3  store through a pointer                                 36 45 46
run       2  string move                                             68 77
run       1  code of __compcert_i64_dtou, __compcert_i64_utod        55
run       1  code of __compcert_i64_utod                             57
run       1  code of __compcert_i64_dtou                             79
needs     5  index                                                   09 30 44 54 66
needs     5  index + pointer                                         36 45 46 62 68
needs     3  comparison + index + pointer                            27 71 77
needs     3  comparison + pointer                                    10 12 50
needs     2  call through a register                                 31 81
needs     1  call through a register + comparison                    70
needs     1  call through a register + pointer                       78
needs     1  comparison + index                                      58
needs     1  comparison + library code                               55
needs     1  index + library code                                    57
needs     1  library code                                            79
needs     1  pointer                                                 53
```

The first three lines after the count give the programs of each kind. The lines `refused` and `run` give the check
that fails, and a program appears in every class of which it has a line. The lines `needs` give for each program with
a run all that it needs at once ("index": the two classes with an index; "pointer": loads, stores, copies of bytes
and string moves through other pointers; "library code": the conversion functions of libcompcert.a). Refused: 22, 51,
65, 75, 76 use `va_arg` or define variadic functions, 67 and 82 use `bsr`, 49 calls through a pointer read from a
structure in the caller's frame, 61 and 80 have volatile variables, 63 defines the variadic `iabs`.

What is known of these programs beyond acceptance, from the lists of `tests/binary-calls.sh` (which runs the image
and compares with the native program), from six runs by hand today, and from `ccomp -interp` of CompCert 3.17 as a
reference for the behavior in CompCert C (it does not know `strlen`, `write`, `qsort`, variadic definitions and
builtins, so it is silent about 14, 22, 27, 30, 50, 51, 65, 67, 75, 76, 82):

* Static, 48: 37 are run in the test and print and return what the native program does (01-08 11 16 17 20 21 24 26
  29 32 34, 13 18 23 25 28 33 35, 14 15 48 52 56 59 64 69 73 74 83 84). 8 are only checked statically there, because
  their runs are long (37 38 40 41 42 43 47 60). 39 is in no list; it was accepted with a run by hand before the
  takeover. 19 and 72 have no behavior in CompCert C (`ccomp -interp`: undefined behavior, a bit-field of an
  uninitialized structure in 19 and `%` on a pointer in 72), so no theorem applies to them.
* With a run, 25: 17 are accepted with their run in the test (09 10 12 27 30 31 36 53 55 58 68 70 71 77 78 79 81).
  45 and 46 were accepted by hand before the takeover (185 s and 581 s), not repeated. 44 was stopped after 5
  minutes. For 50, 54, 57, 62 and 66 the test stops with "expanded Asm did not return": the Asm has no terminating
  run in the semantics with `Console.library`. `ccomp -interp` reports undefined behavior for 54 and 66 (a bit-field
  of an uninitialized structure is written, as in 19) and for 57 (`(int) 2147483648.f`); 50 calls `qsort` with a
  callback; 62 returns in the interpreter and uses `%p`, the reason was not examined.

So the image theorems have their premise about the behavior for at most 46 of the static programs (37 of them with
a tested run) and for 19 of those with a run.
