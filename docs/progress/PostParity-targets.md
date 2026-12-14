# Shared target infrastructure

## Running the selected passes

Use the Lean API for non-deployed targets. The production executables
validate target requests and support code generation on x86-64 Linux.
The files below are complete executable examples, including the compiler
options and fresh identifier instances they use.

- `tests/TargetInitializers.lean` builds a selected layout, translates
  aggregate data and runs a Csyntax program that dereferences a relocation.
- `tests/TargetGlobalAgreement.lean` uses `Target.Source.selection` with
  pointers. It tests Cminor entry on the input and lowered units and
  checks failures for missing symbols and an incompatible main signature.
- `tests/TargetSimplExpr.lean` builds a program with the runtime helper
  declarations and checks both the interpreter and the guarded compiler.
- `tests/TargetCminorReplay.lean` replays an exact trace. A successful
  execution has the given behavior in the selected Cminor semantics.

Build `LCC`, then use `lake env lean tests/TargetInitializers.lean` or
the corresponding path above. `LCC.Target.SimplExpr.execute` returns
a translation error, a successful translation with no completed result
(e.g. fuel exhaustion, an unhandled action or a stuck state), or a trace,
return code and final memory. A missing result is inconclusive.

Typed inputs must already describe the selected ABI. The selected source
helpers and initializer translator can produce these parts explicitly.
No assumption here reinterprets an existing host-parsed C translation
unit as another ABI. The existing C parser and production compilation
pipeline remain specialized. The source safety and behavior theorems use
the ordinary deployed external-call and evaluation strategy interfaces.

## 2026-12-14 · Machine parameters and target enumeration

`LCC.Target.Spec` models the 39 distinct configurations of CompCert 3.17's
documented configure targets. ARM's two byte orders, five models and two ABIs
give 20. PowerPC's three models and three platforms give nine. IA32 has two,
x86-64 four, AArch64 two, and each RISC-V width has one. Aliases share a
configuration. Manual configuration is outside this set.

The inductive type excludes invalid combinations. `Target.all_complete`,
`all_nodup` and `all_length` prove exact enumeration. `Target.Ptrofs t` is a
BitVec at the target width. Its bit count equals eight times the pointer
size. `splitlong_ptr32` proves the implication required in Archi.v. PowerPC
ppc64 and e5500 demonstrate why the converse fails.

The existing Lean development unfolds x86 constants in proofs, represents
Ptrofs as BitVec 64 and uses I64 directly at pointer sites. Replacing one
file at build time would leave the others specialized. New code therefore
takes an explicit Target while the original verified compiler remains a
fixed specialization. No additional code generator is enabled.

`lake build LCC.Target.Spec` and `lake env lean tests/TargetSpec.lean` and
`lake build LCC` passed (1,890 jobs). The inspected proofs use at most propext. The tests exercise widths,
wraparound, endianness, split longs, and Cygwin. Next connect target names
and actual driver configurations, checking the deployment boundary.

## 2026-12-14 · Checked driver selection

`LCC.Target.Selection` encodes the configure aliases and the five machine
fields of CompCert's generated .ini. `ofKey_iff` and `parse_iff` are
bidirectional for arbitrary inputs. Each key and each accepted spelling
identifies a unique target. Unknown spellings and invalid tuples give none.
For RISC-V only Linux is accepted, following the documented target set.

`LCC.Driver.Target` connects these results to the existing Config and
validateTarget. `validateRequest_iff` proves that validation succeeds exactly
when the selected configuration denotes Target.built and the optional
effective name belongs to its accepted spellings. Both lcc and clightgen call
this after expanding response files. This prevents an explicit -conf or
COMPCERT_CONFIG pointing to x86-64 from overriding a request for a different
target without an error. -target still participates in CompCert's .ini search
and requires an existing configuration file. Use -conf directly for custom
filenames. The standalone lcc queries --list-targets and --target-info NAME
report which configurations have models and which can compile.

The proofs concern machine metadata and the selected name. They say nothing
about filesystem search, option tokenization, the behavior of external tools
declared in a configuration file or a new simulation theorem for another CPU.
The pre-existing search_argv uses the last occurrence.

Checks passed using the shared Lean wrapper.

- `lake build LCC.Target.Selection` and `lake build LCC.Driver.Target`.
- `lake build LCCMain ClightgenMain lcc clightgen LCC` (2,241 jobs).
- `lake env lean tests/TargetSelection.lean`. Inspected proofs use at most
  propext, Classical.choice and Quot.sound.
- `bash tests/target-selection.sh` exercised both CLIs, environment and file
  conflicts, response files, target listings, failed output creation, and
  x86-64 assembly equivalence after removing only the command-line comment.
- The unchanged tests/driver-cli.sh ran from a temporary checkout layout
  with an adjacent copy of the upstream compcert.ini and LCC pointing at
  this worktree's executable.

Next connect the width and alignment parameters to the actual C front-end
machine records and prove target-indexed memory and floating-point operations
agree with the deployed specialization.

## 2026-12-14 · Floating-point semantics

`LCC.Target.Float` implements the CompCert 3.17 Archi.v policies, including
signaling precedence for ARM and AArch64, PowerPC's FMA ordering and
signaling-preserving widening, x86's negative default, and canonical RISC-V
NaNs. `fp32` and `fp64` use the actual Flocq functions for arithmetic,
square root and FMA. Conversions use Bconv with target-specific handlers.

`choose_signaling` handles arbitrary quiet prefixes and arbitrary tails.
`arithmetic_agreement` and `conversion_agreement` prove for arbitrary
operands and targets that the results are identical or both NaNs.
`built_fp32` and `built_fp64` prove exact function equalities at the
existing x86-64 Linux specialization. These results concern executable Lean
floating operations. They do not prove the behavior of emitted instructions.

`lake build LCC.Target.Float`, `lake env lean tests/TargetFloat.lean` and
`lake build LCC` passed. The inspected proofs depend on at most propext,
Classical.choice and Quot.sound. Twelve bit-pattern checks cover signaling
and quiet values, invalid multiply, FMA ordering and precision conversion.
Next connect the target to C layout and memory operations.

## 2026-12-14 · C machine and storage layout

`LCC.Target.Machine` selects existing Cparser.Machine records using CompCert
3.17 driver/Frontend.ml's cases. In particular Cygwin uses the x86_64
machine record, independently of its Win64 calling convention. The
machine_layout and pointer_kinds theorems prove cross-layer agreement of
widths, alignments, character bit order and signedness of pointer-related
integer kinds. built_cutil proves specialization to the real Cutil scalar
kind helpers and Frontend.abi_macros.

`LCC.Target.Layout` supplies target-specific type and signature projections,
pointer access mode, chunk alignment and recursive Ctypes size/alignment
queries. A private storage projection permits reuse of the actual
Ctypes.build_composite_env without exposing a projected type to value code.
It substitutes unsigned 32-bit storage for 32-bit pointers and supplies IA32
natural alignment only where no explicit alignment is present. storage_size
and storage_align prove that the projection computes the direct target
equations on all types and environments. Layout t carries the build
certificate and original definitions, keeping layouts target-indexed.

offset_in_range and unionOffset_in_range bound ordinary fields within a
named composite's padded size. offset_in_range also proves alignment.
offset_no_overlap handles distinct fields including bitfields. Theorems
assume successful field and type lookups, plus declaration membership for
the named bounds. measure_built proves equality with the real Ctypes
environment, size and alignment queries for arbitrary definitions and types,
including propagation of build errors. This models Ctypes layout, without
claiming the whole C elaborator or ABI lowering is now parametric.

`lake build LCC.Target.Machine`, `lake build LCC.Target.Layout`,
`lake env lean tests/TargetLayout.lean` and `lake build LCC` (1,895 jobs)
passed. The inspected theorems use only the three standard axioms or fewer.
Regressions cover nested structs and unions on all targets, overridden
alignments, rejection of incomplete or duplicate definitions, signature
projection and wchar_t macros. Next implement endianness-aware integer and
opaque pointer memory operations and 32-bit split accesses.

## 2026-12-14 · Target-indexed values and memory

`Value t` carries a pointer offset of exactly t.pointerBits bits. A pointer
stored as opaque Memval.Fragment widens its offset losslessly. Extraction
verifies that the offset fits, so a malformed out-of-range fragment cannot
alias a valid offset through truncation. ofVal_toVal and toVal_inj prove
the embedding lossless. The executable offset_ptr operation has a proof
of associativity and a bridge to the existing Val.offset_ptr.

The byte-order functions reuse bytes_of_int and int_of_bytes. decode_encode_int
proves the full modulus result for arbitrary lengths. encode_val, decode_val
and load_result handle every value and memory chunk. encode_val_length and
decode_encode_val prove lengths and same-chunk read-after-write for every
target. The built specialization theorems relate the actual LCC.encode_val,
LCC.decode_val and Val.load_result to these definitions on arbitrary inputs.
The results concern memory contents. They omit blocks, permissions, memory
injections and the compiler-wide memory simulation.

`lake build LCC.Target.Memdata`, `lake env lean tests/TargetMemdata.lean`
and `lake build LCC` (1,896 jobs) passed, with only the three standard
axioms or fewer in inspected proofs. Regressions cover both byte orders,
fragment corruption and representability, pointer-width mismatch, signed
loads and wraparound on every target. Next prove the split-access theorems
on targets where ptr64 is actually false.

## 2026-12-14 · Permission-checked memory and split accesses

`LCC.Target.Memory` wraps the actual Mem state at a particular target.
Allocation, freeing, permission updates and byte operations are the original
ones. can_load and can_store prove exact permission and alignment conditions.
load_store_same, loadv_storev_same and load_store_other prove same-location
round trips and disjoint preservation. load_built, store_built, loadv_built
and storev_built establish coincidence with existing operations, including
failure, for arbitrary x86-64 Linux memory states and indexed values.

`LCC.Target.Split` handles both byte orders and arbitrary memory fragments.
The 32-bit load theorems use CompCert's less-defined relation because a
partially initialized wide location may have a defined narrow read.
The store theorem establishes the identical final memory. The four
load_int64_split, store_int64_split, loadv_int64_split and storev_int64_split
theorems in Target.Memory require a successful wide operation and
t.ptr64 = false, which holds on the actual 32-bit target constructors. The
value-addressed cases prove the intermediate pointer cannot wrap. The
original fixed-target file had only vacuous versions of these statements.

`lake build LCC.Target.Split`, `lake build LCC.Target.Memory`,
`lake env lean tests/TargetMemory.lean` and `lake build LCC` passed.
Inspected proofs use at most the three standard axioms. The regressions
exercise actual loads and stores on all targets including word order,
unaligned accesses, permissions, freeing, pointer preservation and a
32-bit overflow case where the underlying block has sufficient permissions.
Full memory injection/extension, target-wide semantics and code generation
remain open. Next connect target-specific pointer arithmetic.

## 2026-12-14 · Pointer operators and Cminor expressions

`LCC.Target.Operators` implements Value.add, sub, addl, subl, cmpu_bool and
cmplu_bool using the selected pointer width. Two general displacement
round-trip proofs include modular wraparound. Pointer comparisons distinguish
weak validity (including one-past) from cross-block validity.

`LCC.Target.Cminor.eval` executes every Cminor expression constructor and
every unary and binary opcode. It uses the actual Cminor syntax, an explicit
symbol resolver and variable environment, target memory and the selected
arithmetic. Shared numeric operations have an explicit exhaustive list.
Offset fields in the existing syntax are 64-bit. On a narrower target an
out-of-range offset fails evaluation. offset_exact and offset_sound prove
that accepted offsets are lossless, including all encodings from the target.

At the existing built target, run_iff proves equivalence to Cminor.EvalExpr
for arbitrary global environment, stack pointer, environment, memory,
expression and value. stuck_iff proves exact correspondence for the absence
of a derivation. These results do not entail a compiler simulation for a
different target or a theorem about external calls.

`lake build LCC.Target.Operators`, `lake build LCC.Target.Cminor`,
`lake env lean tests/TargetCminor.lean` and `lake build LCC` (1,900 jobs)
passed. The five inspected proofs use at most the three standard axioms.
Regressions exercise pointer add/subtract, stack/global addresses, variable
lookup, weak validity, memory reads, out-of-range constants and floating NaN
selection. Next connect expression-list evaluation and Cminor transitions.

## 2026-12-14 · Cminor transitions

LCC.Target.CminorRun operates over ordinary Cminor states. It validates
offsets when converting from the common representation, checks internal
arguments at the selected width, and returns an explicit request for both
builtin and external function actions. The continuation only advances with
an external result value and memory. In LCC.Target.CminorStep, prepare_iff
proves equivalence between completed requests on the built target and the
existing Cminor.Step relation on arbitrary states, traces and successors.
The theorem is polymorphic in ExternalCalls. runSilent_sound proves that
every successful run at this target gives a finite Step execution with empty
trace ending in the recorded return state. A run may stop without a result
on fuel exhaustion, a pending external call or a stuck state.

Explicit builds of LCC.Target.CminorRun, LCC.Target.CminorStep and LCC
(1,902 jobs) passed. lake env lean tests/TargetCminorStep.lean passed across
all 39 targets for calls, stack reads/writes, goto, external actions, width
checks and fuel. Five inspected proofs use only standard Lean axioms. No
claim of source compilation or independently verified foreign external
semantics follows. Next implement target-aware global initialization and
connect an executable program entry point to Cminor.InitialState.

## 2026-12-14 · Global initialization and Cminor programs

LCC.Target.Globalenvs specializes initialization for arbitrary Program F V,
with a checked shared offset representation and target-specific stores.
initWrite_zero justifies sharing the byte-by-byte zero fill. storeInit_addr
proves that successful address writes read back as the resolved symbol and
the original offset. initMem_genv_next and freshness corollaries hold across
targets. initMem_built proves equality with Genv.init_mem, including failures.

LCC.Target.CminorProgram provides initial, step and withEffects, allowing
the external relation to depend on the global environment. semantics_built
proves equality to LCC.Cminor.semantics for any ExternalCalls instance.
execute_sound gives ProgramBehaves with empty trace and the recorded return
code whenever execute succeeds, independent of which external effects are
chosen. execute_built instantiates the original Cminor semantics. Success
still excludes pending external actions. Other targets need their own
external semantics and a verified compiler to the corresponding assembly.

Explicit builds of LCC.Target.Globalenvs, LCC.Target.CminorProgram and LCC
(1,904 jobs) passed. lake env lean tests/TargetCminorProgram.lean passed
eight axiom checks (only the three standard axioms) and all-target
regressions including forward symbol references, mixed pointer/word
initializers, target byte order, readonly globals, malformed offsets and
invalid main. Next implement checked external memory operations and prove
their specialization at the built target.

## 2026-12-14 · External memory operations

LCC.Target.ExternalMemory.malloc accepts only target-sized integer arguments,
records that size in the pointer-width header and returns a zero-offset
pointer. malloc_exists, malloc_spec and malloc_release establish successful
allocation, exact stored size, permission coverage, and immediate release
with no permissions remaining. All results concern the CompCert abstract
allocator. copy implements size, alignment, disjointness and offset checks.
copy_contents relates destination bytes to the original source bytes.

malloc_built, release_built and copy_built give equivalences with the
existing ExtcallMallocSem, ExtcallFreeSem and ExtcallMemcpySem rules on
their corresponding argument lists, results and E0. The external dispatcher
and whole-program handler remain the next step. Explicit builds of
LCC.Target.ExternalMemory and LCC (1,905 jobs) passed. The seven axiom checks
in tests/TargetExternalMemory.lean use only the three standard axioms.
All 39 configurations passed header, overlap, alignment, null release,
invalid argument, zero allocation, successful copy and double-free tests.

## 2026-12-14 · Effect handling

LCC.Target.CminorEffects defines a handler interface for external actions,
a trace-accumulating runWith and a program-level executeWith.
executeWith_sound requires every completed callback result to be admitted by
the external relation, including trace and resulting memory. No totality
assumption is needed. The supplied memoryHandler handles allocation,
deallocation, block copies and debug actions. memoryEffects_built proves
equality with the existing external relation when using this dispatcher at
the deployed target. executeMemory_built derives a ProgramBehaves witness
from a successful run without a caller-supplied proof obligation.

Explicit builds of LCC.Target.CminorEffects and LCC (1,906 jobs) passed.
tests/TargetCminorEffects.lean checked a complete malloc, write, copy, read,
free, debug and return program across all targets. A separate verified
no-argument annotation callback checked trace order and rejection of
unhandled actions. Six inspected proofs use only standard Lean axioms.
Next extend the handlers to event values, annotations and volatile accesses.

## 2026-12-14 · Events and volatile accesses

LCC.Target.EventValues proves that event encoding is the inverse of decoding
on every accepted pair. A pointer requires a public symbol, exact stored
offset and the target's pointer type. represents_built recovers the original
EventvalMatch. LCC.Target.Volatile handles both volatile events and ordinary
memory access through the same operations. vload_built proves that existence
of a supplied volatile input producing the result is equivalent to
VolatileLoad. vstore_built gives the exact VolatileStore equivalence.

LCC.Target.CminorEvents adds typed annotations and volatile actions to the
memory handler. eventEffects_built establishes equivalence with the original
external relation when arbitrary per-action volatile inputs are available.
executeEvents uses a fixed input function of chunk, symbol and offset. It
may realize only some allowed executions. executeEvents_built gives the
original ProgramBehaves result on success. Unknown external functions remain
pending. Next add target-aware builtin and runtime dispatch.

Explicit builds of all three modules and LCC (1,909 jobs) passed. The eight
axiom checks in tests/TargetCminorEvents.lean use at most the three standard
axioms. Regressions cover all 39 configurations including event order, low
byte normalization, ordinary reads and writes through the volatile API,
private pointers, over-wide offsets and absent or ill-typed input.

## 2026-12-14 · Known builtins

LCC.Target.Builtins.Known is indexed by target. x86 supplies fmin and fmax.
PowerPC supplies select, boolean select and high-product operations. ARM,
AArch64 and RISC-V have empty platform tables in CompCert 3.17. Shared
operations use target-aware select normalization, 64-bit add/subtract and
square root. The byte-swap encoding identity is proved for any target.
lookup_sig covers every table and signature. lookup_built and eval_built
show exact agreement with the deployed lookup and semantics.

Explicit builds of LCC.Target.Builtins and LCC (1,910 jobs) passed.
tests/TargetBuiltins.lean checks six proofs with at most the three standard
axioms. All targets passed pointer selection, invalid offsets, byte swap,
runtime division, platform dispatch and signature mismatch tests. Separate
cases exercise the nine PowerPC names, selected operations and square-root
NaN handling. Next connect these functions to Cminor EF_builtin and
EF_runtime. This module alone does not lower any operation to assembly.

## 2026-12-14 · Standard Cminor calls

LCC.Target.CminorBuiltins dispatches EF_builtin and EF_runtime by name and
signature. Its semantics use the supplied external relation for unknown
functions. An undefined known operation cannot fall through to this
relation. executeStandard combines the local table, memory and event
handlers and stops on an unsupported call. standardSemantics_built proves
equality with existing Cminor semantics for arbitrary ExternalCalls.
executeStandard_sound holds independently of the unknown-function semantics,
and executeStandard_built gives a ProgramBehaves witness directly.

Explicit builds of LCC.Target.CminorBuiltins and LCC (1,911 jobs) passed.
tests/TargetCminorBuiltins.lean checks five proofs (only standard axioms),
the whole-program trace through a runtime division, byte swap and annotation,
and unsupported cases across 39 configurations. Next derive the corresponding
pre-expansion Asm behavior for successful deployed-target compilations.

## 2026-12-14 · Guarded Cminor backend

LCC.Target.Cminor.compileFor accepts the explicit program target, driver
configuration, optional target request and Cminor program. compileFor_iff
characterizes success by agreement at the deployed target and success of
the untraced Compiler.transf_cminor_program. The implementation uses the
real CompilerTrace function. compileFor_unsupported excludes any successful
foreign target. compileFor_simulation uses the existing pass-chain
preservation theorem with the new standard semantics. compiled_behavior
preserves arbitrary non-wrong behaviors. execute_compiled derives the same
terminating trace and result in generated Asm from successful execution and
compilation. The endpoint remains Asm before expansion, with the same
ExternalCalls instance. The theorem is polymorphic in compiler options and
backend oracles. No new machine-code generator is enabled.

Explicit builds of LCC.Target.Backend and LCC (1,912 jobs) passed.
tests/TargetBackend.lean checks five theorem dependencies (only standard
axioms) and executes the real compiler with default oracles. Cminor constant
main returns 42 across all configurations, with successful compilation
restricted to x86-64 Linux. Selection requires all 15 runtime declarations
even for this program. A negative test preserves its missing-helper error.
The positive fixture supplies the signatures from standard_builtin_table.
Both binaries passed tests/target-selection.sh again.

Next cover repeated volatile reads by allowing per-step inputs and prove
completeness for terminating programs using only standard actions. Target
specific backend simulations outside x86-64 Linux remain separate work.

## 2026-12-14 · Trace replay and completeness

LCC.Target.CminorReplay uses the next expected event to supply a volatile
read answer. The step's entire emitted trace must be a prefix of the
expected trace, and the final state requires no leftover events. This
supports different values on consecutive reads from the same address.
replayProgram_sound works for any supplied semantics of other calls.
replayProgram_iff characterizes terminating traces exactly when such calls
are blocked. The result quantifies over finite fuel and final memory.
replayProgram_more proves monotonicity in the budget. closed_result_unique
proves a fixed complete trace determines the return code in this setting.
replayProgram_built and replay_compiled give ordinary LCC Cminor and
pre-expansion Asm behavior on success, for arbitrary ExternalCalls.

Explicit builds of LCC.Target.CminorReplay, LCC.Target.Backend and LCC
(1,913 jobs) passed. tests/TargetCminorReplay.lean and tests/TargetBackend.lean
passed with 13 axiom checks (only standard axioms). All 39 targets rejected
missing or extra events and altered chunk, address, result, type or symbol.
The tests accept both orders of two different reads, with the corresponding
signed results. Next check target-width stack offsets in Csharpminor lowering.

## 2026-12-14 · Csharpminor to Cminor

LCC.Target.Cminorgen uses the actual Cminorgen.compilenv layout, sort,
switch and statement lowering. Its only changed bound is the pointer-width
stack limit. Successful function lowering requires the target limit and the
original lowering result. All offsets in the generated environment are
within the frame, even if declarations repeat. local_offset proves their
exact narrowing and eval_local recovers the right stack pointer and offset
from the lowered expression. local_access establishes full permissions for
each in-bounds aligned chunk of a local in the allocated frame when variable
names are distinct. locals_separated uses the existing layout proof.

translProgram_built is definitionally the original translation.
translProgram_correct recovers the source-to-target simulation at this
specialization. Target.CminorgenBackend.compileFor_simulation composes it
with the deployed backend. execute_compiled carries a successful execution
of the lowered program to Asm. For foreign targets, execute_sound concerns
the lowered Cminor behavior. A full foreign Csharpminor simulation remains
open.

Explicit builds of LCC.Target.Cminorgen, LCC.Target.CminorgenBackend and
LCC (1,915 jobs) passed. tests/TargetCminorgen.lean checked eleven proofs
with only standard axioms and all-target stack-limit boundaries, including
exact maxima and one-byte overflows. The test passes an address through a
stack slot, writes and indirectly reloads 42 in all configurations, and
only permits compilation on the deployed target. Next address pointer
casts and arithmetic at the Clight boundary.

## 2026-12-14 · External signatures and normalization

An indirect Scall to EF_malloc still used Cminor.funsig, whose size
argument was fixed to Xlong. This has been corrected for both ordinary and
tail calls, as well as program entry. LCC.Target.Signature adds efSig,
cminorSig and csharpminorSig plus the per-target result and parameter
normalization rules. lookupCall_target_iff characterizes exact signature
checking and Cminorgen.sig_preserved proves agreement on successful
Csharpminor lowering. The deployed equivalences still hold.

Explicit builds of LCC.Target.Signature, CminorRun, CminorStep,
CminorProgram, Cminorgen and LCC (1,916 jobs) passed. Five axiom checks in
tests/TargetSignature.lean use only standard axioms. Regressions exercise
an indirect call to malloc, store and release on all targets and reject the
opposite width and Xptr signatures. Next add typed C layout queries for
Clight lowering.

## 2026-12-14 · Clight memory access and operators

Layout now supports completeness, field lookup and block copy alignment.
Only a deployed layout exports an ordinary Ctypes environment. CshmgenOps
and CshmgenAccess adapt the machine-dependent operations of Cshmgen to an
explicit target, including cast classification, bitfield shifts, pointer
arithmetic, loads, stores and aggregate copies. Proofs cover exact
specialization, bitfield bounds, permitted alignments, both pointer casts
and the selected memory chunk for pointer loads and stores.

Explicit builds of LCC.Target.Layout, CshmgenOps, CshmgenAccess and LCC
(1,918 jobs) passed. tests/TargetCshmgenAccess.lean checked eleven proofs
with only standard axioms and ran every configuration through successful
field access, pointer operators and rejection of malformed accesses.
Next use these operations for recursive Clight lowering. This step covers
operators only and leaves Clight semantic preservation on new targets open.

## 2026-12-14 · Clight after local simplification

Target.Cshmgen now lowers all Clight expression, lvalue, argument, statement,
function and program constructors. translDefs accepts composite declarations
and a raw program without a checked x86 environment. translProgram also takes
an ordinary Clight.program but recomputes the target layout. Input types and
global initializer data still need to match the target ABI. Theorems prove
preservation of signatures and symbol addresses, exact specialization
including failures, and, for the deployed compiler, a simulation from
Clight.semantics2 to pre-expansion Asm. execute_sound on every target proves
termination of the lowered Cminor program. It does not establish the reverse
implication back to Clight or a Clight simulation on new targets.

Explicit builds of LCC.Target.Cshmgen, CshmgenBackend and LCC (1,920 jobs)
passed. tests/TargetCshmgen.lean checked ten proofs with only standard axioms.
A Clight program writes the size of a local struct and reads through its
pointer field on all 39 targets, returning 8 or 16. All reject duplicate
tags and wrong-width malloc. Only x86-64 Linux reaches Asm generation. Next
adapt SimplLocals, including argument normalization and debug signatures.

## 2026-12-14 · Clight before local simplification

Target.SimplLocals selects cast elision, argument normalization and debug
signatures using the explicit target. For every target, lifting choices are
identical to the reference pass. The function layout, external function
types and symbols are preserved. compileFor_iff relates the guarded
compiler directly to Compiler.transf_clight_program. The deployed forward
simulation now starts at Clight.semantics1. The all-target execution
theorem concerns the resulting Cminor program as before.

Explicit builds of LCC.Target.SimplLocals, SimplLocalsBackend and LCC
(1,922 jobs) passed. tests/TargetSimplLocals.lean checks twelve proofs
with only standard axioms. A two-function Clight program passes 511 to
an unsigned byte parameter and returns 255 on all 39 targets with debug
both enabled and disabled. It also checks AAPCS64 normalization, debug
pointer types and the conflicting parameter and temporary rejection.
Next adapt Csyntax expression simplification including volatile pointer
chunks and target-dependent constant-condition casts.

## 2026-12-14 · Cast semantics and constant conditions

Target.Conversions implements casts and truth tests on width-indexed
values with the selected NaN conversion policy. Pointer truth and casts
to Boolean are characterized by weak pointer validity. SimplExprOps
uses these operations to fold constant conditions. long_pointer_branch
proves the branch decision for an arbitrary 64-bit integer after casting
to a pointer. The same module selects volatile chunks and bitfield
locations and proves exact agreement on the deployed target.

Explicit builds of LCC.Target.Conversions, SimplExprOps and LCC (1,924 jobs)
passed. tests/TargetSimplExprOps.lean checks ten proofs with only standard
axioms and the divergent branch on 0x100000000, one-past versus invalid
pointers, volatile loads and stores and bitfield exclusions on all targets.
Next connect these operations to all SimplExpr constructors.

## 2026-12-14 · Csyntax through the Cminor interpreter and guarded compiler

Target.SimplExpr lowers every expression, statement, function and program
constructor with the target layout. The original program environment is
carried for compatibility only. It does not drive target layout decisions.
Input type annotations, signatures and initializer data must be for the
chosen ABI. Translating preserves symbols and function pointer types for
every target, and specializes exactly to the original pass at the deployed
target. lower and execute compose all four passes. On every target,
execute_sound establishes the observed Cminor behavior of the lowered
program. This is not a source simulation for the other targets.

At x86-64 Linux, lower_forward relates Cstrategy to Cminor and lower_backward
relates Csem to Cminor. execute_source derives a source behavior up to
behavior_improves. execute_safe gives the exact trace and return code when
every source behavior is safe. These results use CompilerOptions,
FreshIdentOracle, ExternalCalls and the usual StrategyDecisions assumption,
without requesting Asm generation. compileFor_iff additionally checks both
configuration and request, agreeing with Compiler.transf_c_program whenever
admitted. compileFor_simulation and execute_compiled transfer to pre-expansion
Asm with the existing backend oracles.

Explicit builds of LCC.Target.SimplExpr, SimplExprBackend and LCC (1,926 jobs)
passed. tests/TargetSimplExpr.lean checked seventeen proofs with only standard
axioms. A conditional with an assignment expression guarded by 0x100000000
cast to pointer returns 37 on 32-bit pointers and 42 on 64-bit pointers,
including RV32 and RV64. The test checks exhaustion, conflicting requests and
actual compilation only for the deployed configuration. Next address target
initializers and the ABI-sensitive constructors used to produce Csyntax.

## 2026-12-14 · Initializer storage and overlapping writes

InitData implements the target-order byte splitting and reads used to
update individual fields, and lowers typed scalar data with the target
pointer size. InitDataSize proves that normalization preserves total size,
trisection extracts exactly the requested byte counts, stores stay in
bounds and preserve the cursor invariant, and a finished list occupies
exactly the declared size. These invariants concern byte counts. A full
memory equivalence for arbitrary overlapping stores remains open.

Explicit builds of LCC.Target.InitData, InitDataSize and LCC (1,928 jobs)
passed. tests/TargetInitData.lean checks eleven proofs with only standard
axioms and every configuration's overwrite and relocation handling, both
byte orders and failures on overflow, wrong pointer width and attempted
splitting of symbolic addresses. Next specialize Cop for constant
expressions feeding the initializer translator.

## 2026-12-14 · Initializer constants after the integration snapshot

Target.Coperations handles Cop unary and binary operations over target
values. The pointer-add theorem establishes exact index scaling and
addition modulo the selected pointer width, and subtraction of pointers
to different blocks fails. Target.Initializers.constval, constvalCast
and single use these operations for constant expressions and symbolic
relocations. Every exposed result is indexed by the selected target or
checked against the corresponding layout. The deployed operations and
failure paths agree with LCC.Cop and LCC.Initializers.

Explicit builds of LCC.Target.Coperations, Constval and LCC (1,930 jobs)
passed. tests/TargetConstval.lean checks eight proofs with only standard
axioms and all 39 configurations' field addresses, element scaling,
pointer differences, large offsets, division by zero and rejection of
different-block subtraction. The integration gate selected db3e42b
before these additions. Next complete aggregate initialization.

## 2026-12-14 · Aggregate initialization after the integration snapshot

Layout.lookup recovers declared member types with checked storage sizes.
The lookup_declared theorem rules out returning projected storage types
in place of the source members. Target.Initializers.translate handles
arrays, structs, unions, bitfields and symbolic addresses. translate_size
proves the exact length in target bytes for every successful result.
translateFor_sound transfers the deployed memory theorem under its
writable, zeroed range, successful C initializer execution and translation
premises. The corresponding all-target C execution theorem remains open.

Explicit builds of LCC.Target.Layout and Initializers passed. The new
TargetInitializers regression translates nested initializers, then loads a
bitfield byte and an array element from memory. The byte is 105 on
big-endian targets and 75 on little-endian targets. The Csyntax program
reads through the stored pointer and adds both bitfields, returning 42
on every target. Invalid field names, struct kind and array lengths fail.

All 41 target modules, LCC.Driver.Target, LCCMain, ClightgenMain, LCC, lcc
and clightgen built in 2,280 jobs. The 26 tests/Target*.lean files passed
with 112 guards and 202 axiom checks, two closed and 200 using only the
three standard axioms. tests/target-selection.sh and the unchanged driver
CLI suite with the local configuration fixture passed. The ordinary
tools/check-proof-boundary.sh --scan-only passed on its 157 modules. The
integration snapshot remains db3e42b. Next show that the lowerings preserve
initial global memory on every target.

## 2026-12-14 · Csyntax to Cminor global agreement

Target.GlobalAgreement proves equality of target initial memory for
matched programs with identical symbol mappings. The proof covers failed
initialization, pointer relocations, read-only permissions and volatile
flags. It also compares function signatures at every block, including
absent functions. The relation composes across the four implemented
passes. SimplExpr.lower_globals needs only compiler options, a fresh
identifier oracle and successful lowering. SimplExpr.lower_entry proves
that checking the Cminor entry signature and initial memory directly on
the Csyntax input yields the same result as Cminor.initial after lowering.
This is the machine signature check, which does not imply every Csem
source type requirement.

Target.Source supplies selected size_t and ptrdiff_t types and eager
selection with the corresponding builtin signature. Arguments and return
values for pointer selection are Xint or Xlong according to pointer width.
select_pointer_eval proves exact pointer selection for all conditions,
blocks and representable offsets via Cminor.runKnown.

GlobalAgreement and Source built explicitly, followed by the root and
both executables in 2,282 jobs. TargetGlobalAgreement checks 13 proofs
and tests both pointer outcomes, a mismatched main signature, an
unresolved symbol and an offset too large for 32 bits on all 39 targets.
The target worktree audit now covers 43 target modules and 27 Lean tests
with 113 guards and 215 theorem queries. Two reports are axiom-free and
the others use only propext, Classical.choice and Quot.sound. This includes
work after the first `db3e42b` integration snapshot. The
[updated integration](PostParity-integration.md) includes `3003275` and
connects the entry agreement to the checked raw-source command via
`LCC.Integration.Interpret.bytes_initialized`.

Final native check used tests/run.sh with CCOMP=/home/degen2/lcc/ccomp,
RUNTIME=/home/degen2/lcc/runtime and a local copy of compcert.ini named
by COMPCERT_CONFIG. All 84 assemblies were byte-identical and all 84
executions matched stdout and exit status. Both target-selection and
driver CLI suites also passed.

The next semantic step is a target-indexed Csem global environment and
entry relation, followed by proofs for expression evaluation, nonlocal
control flow and external actions. Current all-target results include
layout, initialization size, global agreement and Cminor execution.
Only x86-64 Linux has the full Csem simulation in this worktree. The
production driver still rejects other targets. Extending the source
parser, C2C conversion and validated instruction selection remains
separate work.
