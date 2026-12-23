# ARM: verified lowering from LTL to assembly

Continues [PostParity-arm.md](PostParity-arm.md). The verified ARM backend
starts at LTL and ends at assembly before the expansion of
pseudo-instructions. It covers ARMv6, ARMv7-A, -R and -M, ARM and Thumb,
both byte orders, and the soft-float and hard-float calling conventions.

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
`Pallocframe`, `Pfreeframe`, `Pbtbl` and builtins are expanded later, by
Asmexpand, and that step is not covered.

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
