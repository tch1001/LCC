# C2C translation validation

## 2026-12-14 — Silent Csem exits and evaluation order

`C2CExit.lean` defines a well-founded proof tree over **every** Csem step.
Each internal state must make progress, be nonfinal, and admit only silent
transitions. Each leaf must be a return of the specified int to Kstop.
`Exits.program` proves the full behavior iff for a certified initial state,
including exclusion of divergence, observable events and going wrong.

`C2CExpr.lean` checks Csyntax values, plain by-value local reads, unary and
binary operations, casts, sizeof and alignof in the actual memory. It uses
Cstrategy's simple-expression steps for progress. It separately proves
preservation of evaluation and strict decrease of a structural rank for
every possible Csem expression step, including both operand orders and
exclusion of the stuck-state rule. `evalPure_exits` lifts this to arbitrary
continuations. Unsafe operations and unsupported expressions fail closed.

Commands run through the shared lean-job wrapper succeeded.

- `lake build LCC.Cfrontend.C2CExit`, `lake build LCC.Cfrontend.C2CExpr`
- `lake env lean tests/C2CExpr.lean` reports only propext, Classical.choice
  and Quot.sound on all four proofs.
- `lake build LCC` succeeds (1889 jobs). The additive modules are checked
  explicitly and are not imported by the original root.

No program translator is covered by this milestone. Next, check statements
and initial memory against real Csem states, then compare the result with
the shared typed C semantics at the actual C2C conversion. The latter file
is available locally from elab commit 3ba1999, kept out of this lane's
commits to avoid duplicating ownership.

## 2026-12-14 — C2C program validator

`LCC.Cfrontend.C2CProof.checkedConvert` runs
`C2C.convertProgramWithDebugEvents` with `C2C.process_pragma` and both
incoming states, then validates the actual output. `checkedConvert_iff`
relates success exactly to the converter result with both outgoing states
and a successful check. `checkedConvert_sound` proves that the independent
`Cparser.CSemantics.evalProgram` evaluates the typed C input to the reported
int and that all and only Csem behaviors of the output are termination with
that int and no events. `validate_sound` accepts an existing source/target
pair for composition with the driver's decomposition. Only [ExternalCalls]
is required. The target checker uses Cexec entry point and allocation,
verifies parameter absence and local uniqueness, performs actual semantic
casts and frees the local blocks. Supported statements are skip, discard of
a pure expression, sequence, branch and return of a pure expression. Only the
executed path is checked.

Built C2CStmt and C2CProof explicitly, ran `lake build LCC` (1889 jobs), and
ran `lake env lean tests/C2CProof.lean` via lean-job. All 11 frontend guards
pass, including rejection of mismatched source and target. All four theorem
probes report exactly propext, Classical.choice and Quot.sound. Import
`LCC/Cparser/CSemantics.lean` from elab 3ba1999 before building this lane.

No unconditional correctness claim is made for the converter. The proof is
an optional checked boundary, separate from the executable driver's regular
path. It does not validate arbitrary functions, loops, calls, debug events,
global objects, observable effects or diagnostics. Executed assignments and
short-circuit expressions still fail closed. Next handle isolated local
assignment statements, including RHS reads of the destination.

## 2026-12-14 — Local scalar assignments

`C2CAssign.lean` handles `Sdo (Eassign l a ty)` when l is a plain local,
a is a validated pure expression, and the real cast and memory store
succeed. `Writes.estep_inv` separates the final store from reductions of
either operand. Every earlier step is silent, strictly decreases the rank,
and preserves the original memory and store result. `Writes.exits` proves
termination for the entire tree, including RHS reads of the destination.
The statement and program theorems now include these writes.

Explicit builds of C2CAssign, C2CStmt, C2CProof and LCC succeeded. The 15
`tests/C2CProof.lean` guards pass, including shadowed names, a read-modify-
write and a rejected division by zero in a write. All five axiom probes show
only the usual three axioms. The remaining limits above apply except for
isolated assignments. Next validate short-circuit and conditional expressions.

## 2026-12-14 — Conditional, short-circuit and comma operations

`evalPure` now models the selected branch of Csyntax conditional, logical
AND, logical OR and comma expressions, including `Eparen` casts generated
by Csem. A direct `evalPure_safe` proof under arbitrary active contexts
replaces the simple-expression progress argument. The latter's separate
bridge to `Cstrategy.eval_simple_rvalue` is restricted to Cstrategy-simple
expressions as required by its specification. The rank counts the extra
parenthesis redex. Both operand orders still have the same verified result.
Unselected branches may contain failing operations.

C2CExpr, C2CAssign, C2CStmt, C2CProof and the root all built explicitly.
Both test files pass. All ten probes have the three expected axioms. The 21
frontend guards include executed and skipped divisions by zero and a
conditional assignment. Next cover C2C's normalized switch and break rules
using the extended shared typed C semantics from transforms 5efa096.

## 2026-12-14 — Normalized switch statements

Extended `evalStmt` and its all-orders proof to dispatch via
`Csem.select_switch` and `seq_of_labeled_statement`. The structural
decrease proof bounds the selected suffix and its sequence by the original
labeled statements. A distinct break outcome propagates through nested
sequences and is consumed by the switch continuation. Exposed breaks fail
the entry-point check. No arbitrary interpreter fuel was introduced.

The four switch guards use the shared typed C semantics from transforms
5efa096, which extends elab 3ba1999. They cover a later matching case over
an earlier default, fall-through, a local write, break, a negative label,
a default and a missing case. All 25 frontend guards and ten total axiom
probes pass. Explicit builds and the LCC root build passed. Import the
extended CSemantics module from 5efa096 for the switch guards. Remaining
gaps include loops, calls, global state, observable effects and general
translator correctness. Next prove direct arithmetic translation properties.

## 2026-12-14 — Direct closed integer expression conversion

`C2CDirect.lean` proves `Direct.convertExpr_correct` by induction on a
source-only closed signed-int grammar. It uses two new definitional
abbreviations of the actual private recursion worker and its node count in
`C2C.lean`. The production converter and budget are unchanged. For every
environment the complete `C2CM` translation action equals a pure return,
preserving both state and diagnostics. For every global environment, local
environment, memory and source lookup, the partial results of source and
target evaluation coincide, including undefined arithmetic. This covers
signed literals, unary plus/minus/complement/logical not, the 16 binary
Cop operators (including guarded division, remainder and shifts), casts to
int, logical AND/OR, comma, and conditional expressions. A successful
source result alone implies all-order Csem evaluation through an arbitrary
continuation by `Direct.convertExpr_exits`. No validation premise is needed.

Built C2C, C2CDirect and LCC together (1896 jobs). The new direct proof
test and the 25 frontend guards pass. Four new probes show only the
expected axioms. This does not yet prove direct statement, function or
program conversion. Next lift the direct proof through convertStmt.

## 2026-12-14 — Direct statement and function conversion

`C2CDirectStmt.lean` proves the complete `convertStmt` action for closed
skip, pure-expression discard, return, sequence and conditional bodies.
The final source location accounts for the reverse traversal of branches.
The proof relates partial statement observations for every initial source
store and machine memory. `StmtCorrect.convertMain` proves successful
`convertFundef` for `int main(void)` with this body and no locals, for
arbitrary flags, debug callback implementation, atom table and diagnostics.
It establishes the exact converted function and atom, unchanged diagnostics,
and preservation of flags and string caches. `convertFundef_correct` proves
that when this definition is installed last as main after any prefix of
functions, the target's only behavior is the source's silent successful
return. This includes constructing the initial memory using
`Genv.init_mem_exists`. The conclusion has no validator premise.

Built C2CDirect, C2CDirectStmt and LCC (1897 jobs). Both direct-proof test
files pass with nine probes reporting the three usual axioms. Local writes,
switches and unrestricted front-end environments remain in the separate
validation route. Next discharge the definition-installation premise for
the program converter.

## 2026-12-14 — Direct singleton program theorem

`Direct.convertProgram_correct` now proves both successful execution of
the real `C2C.convertProgram` and exact all-order Csem behavior for any
singleton `int main(void)` with a `ClosedStmt` body returning an int in
the source semantics, using an empty initial declaration environment and
default converter/diagnostics states. The proof handles the real singleton
cleanup and composite pass, empty literal caches, runtime-helper insertion,
and final atom lookup. It constructs initial memory to prove
that the entry state exists. It uses no validator-success assumption.
`checkedConvert_complete` proves the separate validator accepts every unit
in this class through `convertProgramWithDebugEvents` with an empty event
stream. The actual driver preloads builtins, so it continues to use the
conditional validation result. No changes to the converter's runtime path.

The dependency is now CSemantics as of integration c3423b3, including
compound-effect lowering. The compatibility lemma from that branch is
synced back here. Built all nine C2C modules explicitly together with LCC
(1898 jobs). Direct and validation checks cover all 25 frontend guards and
23 theorem probes. The next step is support for compound updates in the
validator.

## 2026-12-14 — Compound assignments and prefix updates

`C2CUpdate.update_exits` (namespace `C2CProof`) proves every Csem
evaluation order for discarded compound assignments on ordinary local
scalars with a pure right operand. The checker reads the old value, then
validates the residual arithmetic, cast and store using `evalAssign`.
This also handles prefix increments and decrements in statement position.
All ten explicit C2C modules and LCC built (1899 jobs). The five test
files passed with 29 real frontend guards, including division by zero and
uninitialized reads as negatives, and 24 standard-axiom probes. Postfix
operations still need a proof of the residual assignment under a comma.
Nested side effects, volatile accesses, loops and calls remain unsupported.

## 2026-12-14 — Postfix update validation

`Writes.comma_exits` proves all reductions of a validated assignment
under a comma until control reaches the residual value. `post_exits`
uses it to handle discarded postfix ++ and -- expressions, preserving
the saved value as well as the computed memory. The checker handles
ordinary nonvolatile locals, with nested writes still excluded. All
eleven explicit C2C modules and LCC built (1900 jobs), all five tests
passed with 32 frontend guards and 26 probes reporting only the standard
axioms. Next examine preloaded builtin declarations in the direct proof.

## 2026-12-14 — Direct conversion of the builtin prototypes

`C2CPrototype` characterizes preloaded typedefs and external function
prototypes over void, integer, float, double and pointer types. Induction
on the converter's existing type and parameter workers proves these
function signatures translate successfully with no diagnostic or state
effect. Each external declaration interns its name and emits a function.
A kernel reduction in tests/C2CPrototype.lean proves all declarations
from the driver's `initialEnvironment` meet the syntactic condition.
All twelve explicit modules and LCC built (1901 jobs), six tests passed
with 29 standard axiom probes. Next thread these proofs through global
cleanup and declaration accumulation with the debug events replayed.
The direct program theorem still requires an empty preload at this point.

## 2026-12-14 — The driver's builtin environment and debug events

`C2CCleanup.cleanup_prototypes` proves both passes of the production
cleanup preserve the final defining main and only retain supported
declarations ahead of it. It does not assume unique identifiers.
`C2CGlobals` proves the composite pass, external declarations, and
conversion of main. The finish proof in `C2CDirectProgram` now accepts
arbitrary flags with entry name main, zero-error diagnostics and a prefix
of functions. `C2CDriver.convertDriver_correct` proves actual success and
exact Csem behavior for a singleton closed main with the driver's builtin
environment, arbitrary debug events, arbitrary initial diagnostics and
all converter states with entry name main. The kernel check of the real
builtin list now lives in `driver_prototypes`. The validator is complete
on this grammar, and `validate_driver` discharges its premise on a trace.

Explicit builds and LCC passed (1904 jobs). All seven test files passed
after correcting the arbitrary-literal test to unfold the source equations.
39 probes reported standard axioms only. The statement grammar excludes
locals, loops, switches and calls. The syntactic singleton also excludes
the separate __builtin_debug declaration inserted by Unblock. Next extend
the source shape to support an extern prefix and check actual transforms.

## 2026-12-14 — Source grammar for actual transformed programs

`Direct.closedProgram` checks only typed-C syntax and supports external
prototypes ahead of main. The proof moves each declaration into the
preloaded environment without changing the actual monadic converter
action. This covers the __builtin_debug prototype from Unblock.
`convertClosed_correct` proves that this syntax and a successful signed
integer source evaluation imply the real converter succeeds, resets
diagnostics and gives precisely the silent Csem termination behavior.
`validate_closed` discharges the C2C validation obligation on a trace.
Neither theorem assumes any target evaluation or validator success.
Tests use FrontendHook.run and check the transformed two-declaration
programs. They cover defined and undefined returns and distinguish
disjoint support for locals and loops. All 16 C2C modules and LCC built
(1905 jobs), all eight test files passed with 44 guards and 44 standard
axiom probes. Next bridge stamped source variables to interned local reads
in the direct reasoning. Current local programs still require validation.

## 2026-12-14 — Direct open expressions

`C2CLocalExpr` proves translation and Csem reduction for signed-int
expressions containing arbitrary local reads. `Named` relates declarations
with interned atoms, and `Reads` relates every defined stamped read to
the corresponding concrete Csem memory load. These are assumptions on
the initial environments of `convertLocalExpr_exits`. It proves conversion
does not change the state or diagnostics and that every Csem evaluation
order reaches the expected result whenever the source has one. A missing
or uninitialized slot need not be readable on skipped paths. Arithmetic,
casts, comparisons, short-circuiting, comma and conditional expressions
are supported. Built all 17 modules and LCC (1906 jobs), nine tests passed
with 48 probes using only standard axioms. Next prove how isolated writes
preserve these relations, then discharge them at function entry.

## 2026-12-14 — Direct local effects and statements

`Live` records memory agreement, writable slots, correspondence of block
identity to stamps, and the ability to free the actual Csem local frame.
`Live.store` proves this relation survives a successful source assignment,
constructing a matching target store. `convertAssign_exits` connects the
production C2C action to all Csem evaluation orders. The direct statement
rules combine these effects with pure expressions, sequencing, conditionals,
and returns including actual free_list execution. `ScopedStmt.convert_exits`
still requires initial `Named` and `Live` hypotheses. Built 19 explicit
modules with LCC (1908 jobs). All eleven test files and 56 standard axiom
probes passed. Next construct the initial relation by allocation.

## 2026-12-14 — Allocation, interning and local function conversion

`C2CLocalAlloc` constructs a live frame from the actual
`Cexec.do_alloc_variables`. Freeing all blocks is valid in PTree
enumeration order. `C2CLocalNames` proves converting a list of automatic
int declarations interns their names, preserves regularity of the atom
table, and yields a distinct, correctly indexed target scope whenever
the source names and stamps are duplicate-free. `convertLocalMain_correct`
proves direct conversion and Csem execution of the entry function with
these locals, arbitrary assignments to them and the supported control
flow. Its assumptions are a regular starting atom table, a defined source
return and the syntactic LocalBody predicate. No allocation or local-memory
assumptions remain. This is still a function-level theorem. Built all
22 explicit modules and LCC (1911 jobs), fourteen tests passed with 68
axiom probes using only the standard axioms. Next prove regularity through
the preloaded declarations and lift this to the production program call.

## 2026-12-14 — Direct local program conversion

`C2CLocalProgram.convertLocalProgram_correct` proves actual conversion
success and unique silent Csem termination on supported local programs
assuming a regular atom table, entry name main and defined source result.
The proof propagates regularity through debug replay, global cleanup
and conversion of all preloaded declarations. It proves creation and
correctness of the actual initial memory, local frames, stores and release.
`C2CLocalCheck` gives a decidable source-only predicate `localProgram`
covering external prototypes and one main, automatic integer locals,
name and stamp freshness, reads, assignment statements, sequences, tests
and returns. `convertLocal_correct` discharges regularity for a fresh table.
`validate_local` is a corollary for the driver's successful converter trace.
No target evaluation, validator or conversion success is assumed by the
direct preservation theorem. The wrapper's implementation is unchanged.

All 24 explicit modules and LCC built (1913 jobs). Sixteen test files
passed with 59 guards and 84 probes reporting only standard axioms.
New tests cover multiple locals, transformed shadowing, initializers,
short-circuiting, and rejection of inconsistent stamps or names. Compound
effects and switch remain validation-only. Next add compound and increment
statements to the direct grammar.

## 2026-12-14 — Direct local compound assignments and increments

`C2CLocalUpdate` proves the actual compiler reads the same destination
and performs the arithmetic and store specified by the source lowering.
The direct grammar now includes all ten integer compound assignments and
prefix/postfix increments and decrements when discarded. The checker
rejects side effects in operands. An initial proof attempted both add and
subtract for each step operator, exhausting the heartbeat budget. Splitting
by the actual operator resolved this without increasing any limits.
Built all 25 explicit modules and LCC (1914 jobs), all seventeen tests
passed with 64 guards and 88 probes reporting only standard axioms. Next
prove direct conversion of normalized switch bodies.

## 2026-12-14 — Direct normalized switch proof

`C2CLocalArm` proves that converting an arm body preserves the source
operation list with any subsequent fallthrough continuation. A break
ends the switch and becomes normal completion. A return exits the whole
function. `C2CLocalSwitch` proves that signed case labels compare equally
after their conversion to unsigned 32-bit keys, that an explicit match
takes priority over a default even if it occurs later, and that the
actual conversion preserves both location updates and selected execution.
The shared local statement lemmas moved to `C2CLocalCore` so switch
reasoning and ordinary statements can both use them.

The source-only `localProgram` checker now includes normalized switches.
Five extra real frontend tests cover fallthrough, break, default, negative
labels and no-match behavior. All 28 modules and LCC built (1917 jobs).
Eighteen tests passed with 69 guards and 97 standard-axiom probes.
This is still the closed signed-int subset, with no pointer or volatile
accesses, function calls, global objects, or loops. Next examine extending
the supported top-level shape and connecting syntactic recognition to
earlier transformations.

## 2026-12-14 — Finite structured loops at statement level

`C2CLoopSemantics` adds a separate executable extension of the shared
typed-C evaluator. `CSemantics.Loops.runProgram_extends` proves every
previously successful result holds for all sufficiently high fuel.
This budget bounds the height of the source derivation only. A failed run
yields no evidence of termination or divergence.

`C2CLoopStmt`, `C2CLoopWhile` and `C2CLoopFor` connect that semantics
to the real statement converter. `Compiled` proves successful conversion
and silent Csem execution in an arbitrary continuation with a live frame
of int locals. Its four continuations describe normal completion, break,
continue and return. The proof accounts for pre-test versus post-test
order, for-loop initialization exactly once, and the increment on both
normal completion and continue. It places no bound on target execution.

All 32 explicit modules and LCC built (1921 jobs). Nineteen tests passed
with 83 guards and 106 standard-axiom probes. The new tests exercise real
frontend trees, nested loops, uninitialized reads, insufficient fuel and
unsupported effectful tests. Whole-program loop coverage still needs a
source checker and entry proof. Those are next.

## 2026-12-14 — Direct whole-program loop theorem

`C2CLoopProgram` adds `Direct.Loops.loopProgram`, a source-only syntax
test, and `convertLoop_correct`. Given acceptance, a defined
`CSemantics.Loops.runProgram n p = some r`, empty initial atom table
and the usual main entry name, the actual debug-aware conversion with
the driver's builtin environment succeeds and every Csem behavior is
exactly silent termination with r, under the usual ExternalCalls instance.
`loopProgram_of_local` proves syntax inclusion of the old local grammar.
There is no target evaluator, body simulation, or assumed initial memory
among the premises. `ConvertsBody` and `Installed` factor out the real
local allocation, conversion and installation steps while retaining
the previous checker interfaces.

Built all 33 modules and LCC (1922 jobs). Twenty tests passed with 99
guards and 116 standard-axiom probes. The new tests cover nested loops,
switches within loops, all three test positions, rejected effectful tests
and successful syntax recognition even where evaluation fails. The finite
loop theorem begins at the post-transformation typed tree. Earlier-stage
preservation for this extension, divergent execution, general control
flow, pointers, calls and global objects remain open. Next verify native
compiler regressions and record the exact shared source dependency.

## 2026-12-14 — Standalone dependency and final verification

The standalone C2C branch records the unchanged shared
`LCC/Cparser/CSemantics.lean` blob `485320002f555dd250e9d43dedfe146a99cf8d68`
from the transformation and elaboration work (as in `c3423b3`). The
combined branch already has this identical file. No other lane edits are
required to build the proofs.

Build `LCC.Cfrontend.C2CLoopProgram` for the full dependency graph and
`LCC` for the base compiler. Run each of the twenty `tests/C2C*.lean`
files with `lake env lean`. The explicit shared module, loop program and
root rebuild passed (1922 jobs), as did the native `lcc` build (662 jobs)
and `tools/check-proof-boundary.sh`. The production proof boundary tests
five pre-existing compiler proofs. The additional 116 C2C probes all use
subsets of propext, Classical.choice and Quot.sound. The only executable
translator edits are proof interfaces for existing private workers.

With `CCOMP=/home/degen2/lcc/ccomp` and `RUNTIME=/home/degen2/lcc/runtime`,
`tests/run.sh` reported 84/84 byte-identical assemblies and 84/84 matching
exit statuses and stdout. These are regression checks. The semantic
theorem covers only the recognized finite subset above. The next extension
would connect finite loop runs across the earlier typed-C transformations
and then establish frame isolation for nonrecursive internal calls.
