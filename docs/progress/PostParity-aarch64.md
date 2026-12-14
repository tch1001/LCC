# AArch64 backend

The latest [whole-program simulation](#2026-12-14--complete-mach-to-asm-simulation)
covers every successful Mach translation on Linux and Apple ABIs.
The [updated integration](PostParity-integration.md) includes this proof
and the static call-site theorem through `6a95b33`. Both simulations use
the external-call interface and the abstract relocation model. The earlier
dated checkpoints below track intermediate limitations.

## 2026-12-14 — target parameters, operators, registers and calling conventions

Build from this branch with `lake build LCC.AArch64 LCC` and test with
`lake env lean tests/AArch64.lean`. Both passed, as did explicit builds of
`LCC.Target.Spec` and `LCC.AArch64.{Archi,Op,Machregs,Conventions1,ConventionsProof}`.
The target specification is identical to the shared lane at ed8874b. The
AArch64 umbrella is separate from the root until integration.

* `Archi` maps Linux to AAPCS64 and macOS to Apple. Both use little-endian
  64-bit pointers. NaN selection prioritizes signaling NaNs and FMA examines
  its addend first. The shared AST's pointer type and chunk coincide by
  reduction. Target arithmetic still needs its own floating-point hooks.
* `Op` includes 127 operation constructors, 24 conditions, six addressing
  modes, bounded shift amounts, static typing and operator analyses.
* `Machregs` implements the upstream register numbering, names, aliases,
  clobbers, and constraints for all 60 allocatable registers. The proofs cover
  completeness and an injective positive index. R29 is callee-save as in the
  upstream executable tables.
* `Conventions1` uses a remaining-register list for each bank. The layout
  proof establishes non-overlap even between stack slots of different sizes,
  nonnegative aligned outgoing slots, caller-save arguments, type compatibility
  and one location per argument for every signature and either ABI. Apple
  variadic arguments go on stack in aligned two-word Tany64 slots. As in
  CompCert, small integer arguments spilled on Apple occupy four bytes even
  where the external ABI would permit a smaller slot.
* Regression checks cover all aliases, reserved registers, mixed signatures,
  overflow of each register bank, variadic arguments, normalization and
  NaN policy. The inspected theorems in tests/AArch64.lean use at most
  propext and Quot.sound. These checks do not run a target compiler.

Next implement operation evaluation with AArch64 floating-point semantics,
then assembly generation and preservation proofs. Stack layout, target-specific
selection and downstream pass integration, execution on the target and a
whole-compiler theorem remain open. The production driver continues to reject
both AArch64 targets.

## 2026-12-14 — operator semantics

The root now imports `LCC.AArch64`. The shared `LCC.Target.Float` from
b11a9e0 supplies arithmetic and precision conversions. `Archi.nan_policy`
checks the shared selection for both Linux and macOS. `Eval` implements
all operations, conditions and addressing modes of aarch64/Op.v, preserving
the difference between failure (`none`) and an unspecified value
(`some .Vundef`). `OpTyping.type_of_operation_sound` (Lean name
`LCC.AArch64.type_of_operation_sound`) proves the type of every successful
non-move result, with arbitrary input values. `EvalProof` proves negation of
conditions, memory independence for the operations identified by the static
analysis, invariance under symbol-preserving transformations, stack shifts,
and the 64-bit offset law. Injection and less-defined-value compatibility are
still open.

Explicit `lake build` of `LCC.Target.Float` and
`LCC.AArch64.{Archi,Floats,Eval,EvalProof,OpTyping}` plus `LCC.AArch64 LCC`
passed (1901 jobs). The updated `lake env lean tests/AArch64.lean` passed
including pointer arithmetic, extension, comparison, exceptional integer
division, signaling NaN priority, NaN sign and FMA order. Inspected semantic
proofs use at most propext, Classical.choice and Quot.sound.

Next implement assembly instruction representation and immediate materialization
with a proof against execution. No AArch64 driver or executable-code claim.

## 2026-12-14 — operation generation and proof for constant loads

* `Asm` ports the physical register file and instruction set. The injection
  theorem for Mach registers excludes X16, X18, X30, SP and PC. `AsmMove`
  evaluates MOVZ/MOVN/MOVK and ORR-immediate with PC updates.
* `Immediate` implements the logical immediate automaton and the cheaper of
  a zero-filled and a ones-filled sequence of move-wide instructions.
  Move-wide operands are width-restricted by construction. `AsmgenOp` ports
  the condition tests and all 125 upstream translation patterns, including
  address relocation, extension, shifts, compare-select and conversions.
  Omakelong and Ohighlong are rejected, as in aarch64/Asmgen.v.
* `ImmediateProof` reconstructs arbitrary bit vectors in 16-bit fragments,
  proving execution through any continuation for both 32 and 64 bits.
  `AsmgenProof.transl_intconst_correct` and `transl_longconst_correct`
  (Lean namespace `LCC.AArch64.Asmgen`) connect successful `transl_op`
  to `eval_operation`, including preservation of SP and the other Mach
  registers. This theorem concerns the modeled instructions. Encodability
  of the logical-immediate automaton is currently tested.

Explicit builds of all six modules and `LCC.AArch64 LCC` passed (1907
jobs). Both `lake env lean tests/AArch64.lean` and `lake env lean
tests/AArch64Const.lean` passed. Printed axioms are a subset of propext,
Classical.choice and Quot.sound. Running `python3 tests/aarch64-constants.py`
with llvm-mc and Unicorn 2.1.2 passed 7670 constants. Each case goes through
the actual translator, a narrow test-only serializer and LLVM assembly for
aarch64-linux-gnu and arm64-apple-macos. Both produced identical bytes,
which ran under AArch64 emulation. Cases include all 1302 32-bit and 5334
64-bit logical immediates independently enumerated by rotation and repetition.
This does not test a host ABI, linkage or the full compiler.

Next complete Mach-to-Asm instruction, function and program generation and
prove the recursive translation agrees with its specification. Most assembly
semantics and the general simulation remain open. Driver selection remains
closed.

## 2026-12-14 — Mach semantics and program translation

* Stacklayout defines target bounds, outgoing area, frame link, return
  address, saved registers, locals and C stack data. The separation theorem
  also covers the final 16-byte alignment.
* Events implements standard builtin dispatch with target-specific sqrt
  and proves the external call specification. Mach defines the complete
  transition relation with explicit ABI, return address and external
  call parameters. The well-behaved traces proof uses that specification.
* Asmgen implements loads/stores, branches, register tracking, prologues
  and epilogues, including target-specific X15 handling. Symbol alignment
  and relocatability are explicit inputs. Theorems cover equivalence of
  the two code-generation recursions and the shape, signature and size
  bound of a successfully translated function.

Explicit builds of Stacklayout, Events, Mach, Asmgen, LCC.AArch64 and LCC
passed (1911 jobs). Lean checked tests/AArch64.lean including translated
programs, X15 reload, bit tests, memory accesses and invalid operands.
The new printed theorems use a subset of propext, Classical.choice and
Quot.sound. Next implement the rest of the instruction and assembly step
semantics. General semantic preservation, the earlier passes and the
printer are still open. No driver selection.

## 2026-12-14 — Assembly programs and determinacy

AsmAux and AsmSemantics cover the full unexpanded instruction evaluator.
The symbolic address split is an explicit parameter with a decomposition
law. Relocation.ofLow constructs a valid split given any low-offset function.
AsmStep models all three step rules, initial and final states, shares the
Mach argument relation on the physical register projection and proves
semantics_determinate for both ABIs, given the standard ExternalCalls
interface. The unmodeled instructions and addressing modes in upstream
aarch64/Asm.v remain unmodeled here, including expansion-only instructions.

All three explicit module builds, LCC.AArch64 and LCC passed (1914 jobs).
Lean tests/AArch64.lean passed including bounded PC-based execution of actual
translated Mach functions for multi-instruction constants, stack access,
a backwards loop, low-word extraction and floating-point arithmetic.
Also checked an invalid frame and test conditions including undefined
flags. Printed axioms of semantics_determinate, exec_instr_move and
Relocation.ofLow are a subset of propext, Classical.choice and Quot.sound.

Next lift straight-line execution to Smallstep.Star with actual instruction
fetch. General Mach simulation, earlier passes, expansion, printing and
driver support remain open.

## 2026-12-14 — Instruction fetch, frames and integer computations

* AsmExecution connects the prefix semantics to actual instruction fetch
  and Smallstep.Plus. It proves 1–2 and 1–4 instruction length bounds for
  32-bit and 64-bit integer constants respectively.
* AsmFrames uses the production transf_program and global-environment
  matching. The prologue theorem takes the actual allocation and two
  successful Mach stores. The return theorem covers a direct-offset
  return-address load with the corresponding successful loads and free.
  AsmAux separates the stores in the allocator to bound kernel reduction.
* AsmBinary proves the actual translated single-instruction cases for 26
  integer binary operators under Val.lessdef register correspondence.
  AsmStraight relates a common inductive evaluation of arbitrary straight-line
  lists of these operations and integer constants to Mach.Step and Asm.Step.
  Its conclusion ends at the return instruction and translated epilogue.

Explicit builds of all five changed modules, LCC.AArch64 and LCC passed
(1918 jobs). Lean tests/AArch64.lean passed, including a symbolic
multiply/add computation with register reuse and overflow execution. All
new printed theorems use only a subset of propext, Classical.choice and
Quot.sound. Next compose complete behavior for this fragment. General
Mach simulation, earlier passes, expansion and printing remain open.

## 2026-12-14 — Terminating main behavior

AsmLeaf proves main_frame_exists from a size of at least 16 bytes, with
the frame link at zero and return address at eight. int_main_correct
takes successful program generation, successful source initialization,
source main symbol and internal function lookup, and Computes for the
body. It proves that both Mach and generated assembly admit the same
terminating behavior and empty trace, with no target execution premise.
The theorem is parametric in ABI, relocation, return-address relation
and ExternalCalls. Uncalled functions and globals may be present.
The result is existential behavior for this fragment. It does not
assert a general forward or backward simulation.

Explicit AsmLeaf, LCC.AArch64 and LCC builds passed (1919 jobs).
tests/AArch64.lean passed including an instantiation on a symbolic
multiply/add main for arbitrary 32-bit inputs. Printed axioms for
main_frame_exists and int_main_correct are propext, Classical.choice
and Quot.sound. Next prove the forward simulation for a syntactically
identified subset without the Computes hypothesis. General simulation,
other passes, expansion, printing and driver support remain open.

## 2026-12-14 — Forward and backward simulation for integer entry functions

AsmSimulation proves Mach.semantics_receptive for all Mach programs.
integer_forward and integer_backward require successful transf_program,
the source main symbol and function lookups, and IntegerCode for the
entry function. IntegerCode accepts the straight-line operations and
return by syntax alone. No Computes derivation, successful initialization,
termination, size or fixed frame offset is assumed. AsmFrames now covers
return addresses stored at large offsets via the X16 scratch register.
The simulations still take ExternalCalls, the return address relation,
relocation and ABI parameters.

Explicit AsmFrames, AsmSimulation, LCC.AArch64 and LCC builds passed
(1920 jobs). tests/AArch64.lean passed, including backward simulation
of symbolic multiply/add and a large return-address offset check. New
printed axioms are propext, Classical.choice and Quot.sound. Next extend
the simulation to label-based control flow. Calls, memory instructions
in the body, other passes, expansion and printing are still open.

## 2026-12-14 — Control flow and looping programs

AsmLabels recursively proves that generated code preserves the first
matching label, including variable-length constant materialization.
AsmBranches connects lookup to the physical PC and proves all eight
signed/unsigned equality and inequality zero tests, including valid
pointer comparisons. AsmSimulation now covers Mlabel, Mgoto, Mjumptable
and these Mcond cases. The earlier execution lemmas now retain the
function block across fallthrough and entry. IntegerCode still expects
a final Mreturn and does not require reachable labels or termination.

All seven changed modules were built explicitly. LCC.AArch64 and LCC
passed (1922 jobs). tests/AArch64.lean passed including backward simulation
of a loop with arbitrary 32-bit input, execution with zero and ten
iterations, and a jump table. Printed axioms are in the standard set
propext, Classical.choice and Quot.sound. Next add stack slots and allow
target memory to be more defined. Calls, other memory operations, other
passes, expansion and printing are still open.

## 2026-12-14 — Stack accesses and memory extension

AsmStack characterizes all successful loadind and storeind cases for
integer, floating-point and untyped slots, covering signed, scaled and
materialized offsets. The execution proof uses Mem.extends and register
lessdef, including the case of a saved X15 whose Mach counterpart is
undefined. The forward and backward simulations now cover Mgetstack and
Msetstack in loops and across jumps. They preserve null link and return
address reads after source and target memories diverge in definedness.

Explicit AsmStack, AsmLabels, AsmBranches, AsmSimulation, LCC.AArch64 and
LCC builds passed (1923 jobs). tests/AArch64.lean passed including backward
simulation of symbolic spills with arbitrary frame sizes and offsets.
Execution covered valid and invalid accesses and the 16 KiB offset
requiring X16. Printed axioms remain propext, Classical.choice and
Quot.sound. Next cover general indexed accesses. Calls, additional
operations, earlier passes, expansion and driver support are still open.

## 2026-12-14 — General loads and stores

AsmAddress proves the lowering of all six addressing modes. It covers
large-offset constants, shifted and extended index fallback via X16,
the two ADRP paths, and the possibility that a zero shift elides a
type check. AddressPlan relates executable prefixes to the chosen
address. AsmMemory inverts every successful transl_load and transl_store
and proves the corresponding positive assembly steps under memory
extension. The two simulations now include arbitrary Mload and Mstore
syntax, with successful translation still required. The proof assumes
the abstract Relocation decomposition law and symbol preservation
obtained from actual program translation.

Explicit AsmStack, AsmAddress, AsmMemory, AsmLabels, AsmSimulation,
LCC.AArch64 and LCC builds passed (1925 jobs). tests/AArch64.lean passed,
including a signed byte load after truncation, shifted and extended
index examples, and a symbolic byte program backward simulation.
Printed axioms remain a subset of propext, Classical.choice and
Quot.sound. Next cover addition of immediates and address construction.
Calls, many operations, earlier passes, expansion and printing remain open.

## 2026-12-14 — Immediate arithmetic and address construction

AsmImmediate proves addimm32_plan and addimm64_plan for any integer,
including split 12-bit fields, subtraction of a negated immediate,
and positive and negative large values materialized in X16. The reusable
Writes relation provides non-empty execution and register preservation.
loadsymbol_plan uses the explicit symbol split for local symbols and
proves correctness of the relocatable path with an arbitrary addend.
AsmRegister and the two simulations now cover Omove (integer and FP),
Olowlong, Oaddimm, Oaddlimm, Oaddrstack and Oaddrsymbol.

Explicit AsmImmediate, AsmRegister, AsmLabels, AsmSimulation, LCC.AArch64
and LCC builds passed (1927 jobs). tests/AArch64.lean passed, including
backward simulation of an indexed stack store/load with arbitrary input
and addend and execution of signed/large immediates. New printed axioms
are propext, Classical.choice and Quot.sound. Next cover calls and return
addresses. Many operations, earlier passes, expansion and printing are
still open. The driver remains closed.

## 2026-12-14 — Calls and returns

AsmCall defines the return-address relation by translation of a
continuation with the parent cache reset. call_site proves existence,
uniqueness and agreement with the hardware return PC for each reached
translated call. StackMatch tracks these continuations across arbitrary
call depth. The resumed source return step stutters with a strictly
decreasing measure. external_step proves the trace-preserving external
call case including register and stack arguments, results, clobbers and
memory extension, under the existing ExternalCalls class.

calls_forward and calls_backward assume successful transf_program and
SupportedCode true for every internal function (eligible_defs suffices).
They use Mach semantics with the translated return-address relation and
Asm semantics with any Relocation satisfying its address law. Both ABI
choices are covered. Existing call-free results still accept arbitrary
Mach return-address relations and need syntax only for main.

Explicit AsmCall, AsmLabels, AsmBranches, AsmSimulation, LCC.AArch64 and
LCC builds passed (1928 jobs). tests/AArch64.lean passed, including a
symbolic two-function backward simulation and execution with direct and
indirect calls, real program globals, frame allocation and restoration.
Printed axioms remain a subset of propext, Classical.choice and Quot.sound.
Next handle tail calls and nonterminal returns. Mgetparam, builtins,
most operations and conditions, earlier passes, expansion, printing and
driver support remain open.

## 2026-12-14 — Tail calls and arbitrary return positions

restore_steps factors frame restoration from the final return transfer,
covering direct and materialized return slot addresses. The tail-call
simulation uses this proof before Pbr or Pbs and retains the existing
caller stack and return address. SupportedCode now handles empty suffixes,
early returns and tail calls with trailing instructions. Resolved.epilogue
proves preservation of label lookup through these sequences.

Explicit AsmFrames, AsmCall, AsmLabels, AsmSimulation, LCC.AArch64 and LCC
builds passed (1928 jobs). tests/AArch64.lean passed for symbolic and
executed direct and indirect tail calls with an earlier skipped return
and 32768-byte return address offset. Printed axioms were propext,
Classical.choice and Quot.sound. Existing simulation assumptions remain.
Next handle Mbuiltin and Mgetparam. General operations, conditions,
earlier passes, expansion, printing and driver support remain open.

## 2026-12-14 — Builtin calls

Located.fetch factors the common instruction lookup proof. AsmBuiltin
proves argument evaluation under symbol preservation, less-defined
registers and memory extension, result transfer (including nested
splitlong values), scratch and declared register clobbers. builtin_step
uses the separate Asm builtin transition and preserves its trace.
SupportedCode now allows all Mbuiltin forms in both simulation pairs.

Explicit AsmExecution, AsmLabels, AsmBuiltin, AsmSimulation, LCC.AArch64
and LCC builds passed (1929 jobs). tests/AArch64.lean passed including a
backward simulation for arbitrary builtin, argument list and result.
Printed axioms remain a subset of propext, Classical.choice and Quot.sound.
Existing ExternalCalls assumptions still apply. Next verify Mgetparam.
General operations, conditions, earlier passes, expansion of pseudo
instructions including builtins, printing and driver support remain open.

## 2026-12-14 — Incoming stack arguments

AsmParam proves the entry-cache and reload paths for Mgetparam.
AsmStack generalizes indexed loads to a base distinct from X16. The
simulation preserves the correspondence between the generator's
it1_is_parent bit and the physical X15 value across stack stores,
arithmetic and repeated parameter loads. Label lookup always returns a
suffix translated with the cache reset, as does the suspended caller.

Explicit AsmBinary, AsmStraight, AsmStack, AsmCall, AsmParam, AsmLabels,
AsmBranches, AsmSimulation, LCC.AArch64 and LCC builds passed (1930 jobs).
tests/AArch64.lean passed including symbolic backward simulation and
execution of a caller passing a ninth integer on the stack. Its callee
uses X15, overwrites it and reloads the link from a 32768-byte offset.
Printed axioms remain a subset of propext, Classical.choice and Quot.sound.
All Mach instruction families now occur in SupportedCode true, still
with restricted Mop and Mcond. Next expand these restrictions. Earlier
passes, assembly expansion, printing and driver support remain open.

## 2026-12-14 — Scalar arithmetic

AsmScalar proves less-defined arguments and actual register writes for
38 operations, covering signed and unsigned divisions at both integer
widths, multiply-add/subtract, all single and double arithmetic operations
in Mach, widening/narrowing, and all integer/FP conversions. AsmRegister
covers positive zero via XZR and arbitrary other FP constants with the
X16 literal-load clobber. Both simulation directions include these cases,
including the AArch64 floating-point NaN policies. Partial evaluations
need only be simulated when a Mach step exists.

Explicit AsmImmediate, AsmScalar, AsmRegister, AsmLabels, AsmSimulation,
LCC.AArch64 and LCC builds passed (1931 jobs). tests/AArch64.lean passed
for symbolic integer-to-double scaling and narrowing, bounded execution
including zero, NaN and nonzero constants, multiply-add and division.
Printed axioms remain a subset of propext, Classical.choice and Quot.sound.
Next handle shifted and logical operands. Comparison and select, general
conditions, earlier passes, expansion, printing and driver support remain
open.

## 2026-12-14 — Shifted operands and logical immediates

AsmShift covers all four shifts, standalone and folded into arithmetic
or logical instructions, and the zero-register encodings of integer
negation and complement. AsmLogical covers AND, OR and XOR immediates
at both widths, including the X16 materialization fallback. This brings
the Mop simulation to 106 of 127 operations.

Explicit AsmScalar, AsmShift, AsmLogical, AsmRegister, AsmSimulation,
LCC.AArch64 and LCC builds passed (1933 jobs). tests/AArch64.lean passed
including arbitrary mask/shift symbolic simulation and bounded direct and
materialized mask execution. Printed axioms remain a subset of propext,
Classical.choice and Quot.sound. Next cover bit fields, extended operands
and rounded shifts. Comparisons, select, general conditions, earlier
passes, expansion, printing and driver support remain open.

## 2026-12-14 — Bitfields and extended operands

Bitfield proves generic BitVec identities for clipping signed/unsigned
insert and extract lengths to the remaining bits. AsmField applies them
to arbitrary integer widths and all Amount32/Amount64 shifts in all
twelve bitfield operations. AsmExtended proves signed/unsigned extended
moves, addition and subtraction, covering immediate and X16 fallback
forms. This brings the simulations to 121 of 127 operation constructors.

Explicit Bitfield, AsmField, AsmExtended, AsmRegister, AsmSimulation,
LCC.AArch64 and LCC builds passed (1936 jobs). tests/AArch64.lean passed
including symbolic signed extraction followed by extended arithmetic
and execution at clipped widths and large shifts. Printed axioms remain
a subset of propext, Classical.choice and Quot.sound. Next handle rounded
shifts and conditions. Omakelong and Ohighlong are rejected by upstream
Asmgen and here. Earlier passes, expansion, printing and driver support
remain open.

## 2026-12-14 — Rounded shifts

AsmRounded proves the signed correction and arithmetic shift sequence
for Oshrximm and Oshrlximm. The proof uses the shared Val.shrx_shr_2 and
Val.shrxl_shrl_2 theorems under successful evaluation, while its target
execution handles every immediate including zero. The declared R17
clobber is accounted for separately from X16 scratch use.

Explicit AsmRounded, AsmLabels, AsmSimulation, LCC.AArch64 and LCC builds
passed (1937 jobs). tests/AArch64.lean passed including arbitrary inputs
and counts in the symbolic simulation and negative odd inputs in both
widths. Printed axioms remain a subset of propext, Classical.choice and
Quot.sound. Of 127 operations, 123 now occur in the simulations.
Ocmp, Osel and general branch conditions remain. The other two operations
are rejected by Asmgen. Earlier passes, expansion, printing and driver
support remain open.

## 2026-12-14 — Condition-code generation

AsmFlags proves signed/unsigned tests at both integer widths including
64-bit subtraction overflow, pointer comparisons and single/double
ordered and unordered floating comparisons. AsmCondEval preserves every
defined condition result through register refinement and memory extension.
AsmCond proves condition_plan and CondPlan.steps for every successful
transl_cond, including shifted operands, inverted immediates, masks and
fallback sequences. The proof gives nonempty Smallstep.Plus, register
preservation and correct flags when the comparison is defined.

Explicit AsmFlags, AsmCondEval, AsmCond, LCC.AArch64 and LCC builds
passed (1940 jobs). tests/AArch64.lean passed with signed overflow and
unordered comparison examples. Printed axioms remain a subset of
propext, Classical.choice and Quot.sound. These lemmas do not yet add
the final Ocmp, Osel or arbitrary Mcond steps to the simulations. Those
are next. Earlier passes, expansion, printing and driver support remain
open.

## 2026-12-14 — Complete operation coverage

AsmSelect proves Ocmp and Osel for every condition, both integer and
floating-point register banks, including the identical-input move
optimization. AsmCoverage checks every one of the 127 operation
constructors and every operand arity against transl_op. Consequently
SupportedOp.of_translation supplies the syntax witness used by the step
proof for every accepted operation. Omakelong and Ohighlong are rejected
by translation. The only outstanding instruction syntax restriction in
the whole-program simulation is Mcond.

Explicit AsmSelect, AsmCoverage, AsmLabels, AsmSimulation, LCC.AArch64
and LCC builds passed (1942 jobs). tests/AArch64.lean passed with symbolic
and executed conditional select and comparison examples. Printed axioms
remain a subset of propext, Classical.choice and Quot.sound. Next finish
Mcond and discharge the program coverage premise. Earlier passes,
assembly expansion, printing and driver support remain open.

## 2026-12-14 — Complete Mach to Asm simulation

AsmBranchPlan verifies Mcond, including the compare/branch path, all
optimized zero tests, and the bit-test lowering of single-bit masks.
The simulation now covers every accepted Mach instruction. AsmCoverage
derives the syntax witness from translation itself and translated_eligible
does the same for program definitions. There is no user-supplied coverage,
source behavior, initialization, termination or evaluation premise.

The principal theorems in LCC.AArch64.Asmgen are transf_program_correct
and transf_program_backward. For every successful transf_program syms p =
.ok tp, they provide Smallstep.ForwardSimulation and BackwardSimulation
respectively between Mach.semantics abi (return_address_offset syms) p
and Asm.semantics abi rel tp. Both Linux AAPCS64 and Apple ABIs are
included. ExternalCalls remains the existing interface. The input syms
specifies symbol-placement decisions. The input rel is any relocation
model satisfying the high/low address identity. The return-address
relation is computed from translated suffix lengths and used throughout
the stack simulation.

Explicit AsmBranchPlan, AsmLabels, AsmBranches, AsmCoverage,
AsmSimulation, LCC.AArch64 and LCC builds passed (1943 jobs).
tests/AArch64.lean passed including both theorem statements on arbitrary
programs, signed and unsigned large comparisons, direct bit tests, large
non-encodable masks, NaNs and same-block pointer order. Both final
theorems print exactly propext, Classical.choice and Quot.sound. No
new axioms, proof escapes or unverified driver path were introduced.

The target language is the unexpanded AArch64 semantics. Next connect
earlier pipeline stages and expansion, then printing and driver integration.
This result alone does not provide a C-to-object compiler.

## 2026-12-14 — Static call-site return addresses

Generalized the label-preservation proof so the same case analysis
proves that every instruction and code suffix preserves its translated
continuation. Asmgen.return_address_exists in AsmReturn
matches the static AArch64 Asmgenproof theorem needed by Stacking. Its
only premise is that a call followed by the given continuation occurs
as a suffix of the function. Successful translation bounds the offset
using the actual assembly prefix length. The defining return-address
relation is vacuous if translation fails.

Explicit AsmCoverage, AsmLabels, AsmReturn, AsmSimulation, LCC.AArch64
and root builds passed (1944 jobs). tests/AArch64.lean passed, including
a call after an arbitrary 64-bit constant. The new result and both
simulation theorems report only propext, Classical.choice and Quot.sound.
tests/AArch64Const.lean and tests/aarch64-constants.py passed all 7670
constant cases for identical Linux and Darwin encodings. Next connect
the preceding Stacking pass. Expansion, printing and driver integration
are also outstanding.
