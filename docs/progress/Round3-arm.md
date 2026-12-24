# ARM: verified compilation from Cminor to assembly

Continues [PostParity-arm.md](PostParity-arm.md). The verified ARM compiler
starts at Cminor and ends at expanded assembly, the instructions that are
printed. It covers ARMv6, ARMv7-A, -R and -M, ARM and Thumb,
both byte orders, and the soft-float and hard-float calling conventions.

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

Not ported: Constprop, CSE and Deadcode, which only optimize.

### Checks

    lake build LCC                              # passes
    lake env lean tests/ARMRtl.lean             # passes, 11 guards
    lake env lean tests/ARMCminor.lean          # passes, 45 guards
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
  kinds of the registers at labels come from an untrusted analysis. Code from
  a register allocator that respects the calling convention passes.
* **Tail calls to a function that returns its result elsewhere.** This is a
  defect of CompCert 3.17 on hard-float targets, see below.
* **Definitions of variadic functions** (calls of external ones are covered).
* **Builtins without a theorem**: `__builtin_bswap16`, `clz` and `ctz`,
  reversed accesses, barriers and `va_start`.

### Builtins

`Inline.lower_function` (Inline.lean) expands builtins into instructions
that have a semantics. `Expanded.inline_run` (ExpandedInline.lean) proves for
each of them that the code has the effect of the call:

* 64-bit addition, subtraction, negation and multiplication of 32-bit words,
  32-bit and 64-bit byte swaps, square roots, `__builtin_unreachable`;
* block copies of every size and alignment, small ones and the loop
  (`Expanded.memcpy_run`);
* volatile loads and stores: the computation of the address, and an access
  that is an event;
* annotations, annotated values and inline assembly.

Three kinds of code have no meaning in the values of this model, so the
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

`__builtin_bswap16` is refused because the simulation is false. CompCert's
semantics takes the argument modulo 2^16, so `bswap16(0x10000)` is 0, but
`rev16` swaps the bytes of both halfwords and gives 0x01000000. The C type of
the parameter is `unsigned short`, so callers normally pass a smaller value,
but nothing in Mach says so.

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
    lake env lean tests/ARMExpanded.lean        # passes, 61 guards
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
