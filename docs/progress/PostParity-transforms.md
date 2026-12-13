# C-to-C verification

## 2026-12-14 — Cleanup projection

The input is Elab's reverse buffer. `Cleanup.programWithEvents_spec` proves
that the production implementation restores source order, filters declarations,
and records exactly the corresponding debug removals in buffer order.
`exports_eq` proves every externally visible root according to Cleanup and every
pragma survives in order. `resolution_eq` preserves complete declaration lists,
including forward declarations and enum identifiers, for each identifier in
the actual bounded pass's final reference set. The computational module exposes
five helpers and an abbreviation of its reference traversal. The production
algorithm is unchanged.

Using the shared lean-job wrapper, `lake build LCC.Cparser.Cleanup`,
`lake build LCC.Cparser.CleanupProof`, `lake build LCC` (1890 jobs), and
`lake env lean tests/TransformCleanup.lean` passed. The regression checks an
AST with two levels of reference and one dead static. The three printed
theorems depend only on propext and Quot.sound.

The results do not establish that the bounded traversal covers all possible
dependencies. No full C execution theorem follows from these list results.
Next connect Cleanup to the shared signed-int semantics, then prove a
translation validator for the actual driver transformations.

## 2026-12-14 — symbolic translation validation

The shared `CSemantics.lean` is taken verbatim from the elaboration lane at
3ba1999. `TransformProof.reifyProgram_correct` proves a symbolic execution tree
denotes exactly the integer observation of the unique main. Its statement
theorem is continuation-parametric, over arbitrary symbolic stores. A
declaration can become a separately entered local and an in-place assignment,
while reads still resolve by identifier stamp. A discarded expression forces
its evaluation before the continuation. Both sides of comparisons are checked
for identical symbolic expressions and conditional paths.
`validate_eq` and `validate_sound` require an accepted check. Success does not
imply a defined return value, which still requires a successful observation.
The checker is external to the production driver.

Explicit builds of CSemantics, TransformProof and LCC (1892 jobs) passed via
lean-job. `lake env lean tests/TransformValidation.lean` passed on real Parse,
Elab and FrontendHook.transformWithDebug calls, including nested shadowing,
conditionals, both emulation flags, short-circuiting and rejection checks.
Four printed theorems required only propext and Quot.sound.

The logic covers the closed signed integer fragment only. No claim about
structs follows from enabling their passes on scalar inputs. The symbolic
substitution and branch expansion can grow exponentially. Next prove the
per-stage driver decomposition, connect Cleanup and handle structured switches.

## 2026-12-14 — production bridge

`CleanupSemantics` proves preservation of every defined source observation
in CSemantics without a checker or any assumptions about references. The
Elab bridge also specifies the cleared buffer and exact removal stream.
The input assumption deliberately excludes pre-Cleanup trees carrying
extra static declarations such as the implicit __func__ object.

`TransformDriverProof.traceTransforms_erase` proves equality of the production
action with its trace after erasing intermediates, including failures and
the exact diagnostics, scope events and output on success.
`TransformTrace.check_sound` gives the five intermediate evaluation equalities.
`transformWithDebug_validated` requires a successful driver run and a true
external check. Actual production code has no new checks or overhead.

Both new modules and the root built (1894 jobs). Both focused Lean test
files passed. The initial test made a failed certificate indistinguishable
from a failed transformation. It now retains the Boolean and tests rejection
separately, with positive cases for all four pairs of aggregate flags.
Printed proofs use only propext, Quot.sound and, for the Elab or driver
bridges, Classical.choice. Next handle structured switches. Full declarations,
aggregate memory, function calls, debug annotations and unstructured control
remain outside the fragment.

## 2026-12-14 — structured switch observations

The new switch rule in CSemantics flattens blocks, sequences, case labels,
default, skips, expression statements, returns and breaks. It selects the
first matching elaborated 32-bit case or otherwise the default, with
fall-through stopping at the first break or return. Unsupported control
shapes are rejected across the entire switch body. Case values use Elab's
already converted integer in the typed tree. `reifySwitch_correct` proves
that symbolic dispatch over every arm and the no-match continuation agrees
with execution for every symbolic environment and continuation.

Explicit builds of CSemantics and TransformProof plus the root build (1894
jobs) passed. Both focused tests passed, including four driver runs with
fall-through, break, negative keys, earlier default, stacked labels and no
match. The symbolic proofs still require only propext and Quot.sound.
Switches with nested statements outside the listed shapes, including
unstructured control, are unsupported. Next prove grouping directly.

## 2026-12-14 — direct structured grouping

`SwitchNormProof` proves the linearization, smart sequence constructor,
case grouping, and removal of pre-label skips and debug statements preserve
the selected execution suffix for every key. It exposes nine helper definitions
from SwitchNorm without altering their implementations.
`normalizeSwitch_structured` uses exactly the production branch test and proves
both the actual monadic result (state and diagnostics unchanged) and statement
preservation for every initial store. It applies to the body handed to
normalizeSwitch after the recursive traversal. The external stage validator
covers changes across that traversal on accepted programs. The unstructured
goto branch has no direct theorem.

SwitchNorm, SwitchNormProof and LCC built (1895 jobs). TransformValidation
passed, including the new direct proof checks with only propext and Quot.sound.
Next prove packed integer initializer representation and connect to the
existing byte-swap builtin semantics.

## 2026-12-14 — packed integer initializer semantics

`PackedStructsProof.byteswapInt_encoding` proves exact reversed memory bytes
for every Int and width up to eight bytes. `swapped_read` proves all C
integer kinds recover their unsigned value using the existing Builtins0
byte-swap semantics for 16, 32 and 64 bits, or no conversion for a byte.
`transfDecl_swapped_member` lifts both facts to a field of a top-level struct
initializer handled by the real pass. It assumes the field is in the swap
set and Ceval returned the specified integer. It does not prove correctness
of constant folding, swap-set construction, generated accesses, alignment
changes or general aggregate layout.

Eight helpers were made public for proofs without changing the pass.
Explicit PackedStructs, PackedStructsProof and LCC builds passed (1896 jobs).
TransformAggregates passed 16-, 32- and negative 64-bit program checks and
an unswapped control. Three theorem checks use the standard three axioms.
Next address the fixed 256-word cap in StructPassing.loadWords, which can
truncate SP_split_args aggregates over 1024 bytes. This is not the default
x86-64 SP_ref_callee path.

## 2026-12-14 — shared effect expression lowering

Applied only the CSemantics change from 04c9426, retaining the switch rule.
The reifier uses the same effect-only lowering before the proved simple
assignment translation. Increment, decrement and compound assignment tests
pass, including a switch containing a compound update. This is restricted
to side-effect-free scalar lvalues in expression statements. CSemantics,
TransformProof, LCC (1896 jobs) and TransformValidation passed without changes
to proof footprints. Next derive the split-argument word count.

## 2026-12-14 — split arguments and the old size cap

The old loadWords passed a fixed fuel of 256 to loadWordsFuel and omitted
arguments past the first 1024 bytes for the split lvalue case. Upstream
StructPassing.ml:183–186 recurses to the end. The replacement is the exact
ceiling of the remaining length in four-byte units. This leaves the default
x86-64 SP_ref_callee path unchanged. It does not enable another ABI.

`StructPassingProof` proves the emitted expression at each index, exact length
matching the ABI classifier, and unique coverage of every source byte by
the requested spans. This is a structural result. The byte loads themselves
are the next semantic step. The regression exercises the full optional pass
on a 1025-byte struct lvalue, checks 257 formal and actual arguments, and
also checks empty spans, offsets and final partial words.
StructPassing, StructPassingProof, LCC (1897 jobs) and TransformAggregates
passed. Printed proofs use at most the usual standard three axioms.

## 2026-12-14 — split-load semantics

`StructLoadProof` specifies pointer arithmetic and evaluation of unsigned
loads, shifts and bitwise OR using a readable little-endian object with
representable base, size and signed integer offsets. Each load requires an
in-bounds, naturally aligned access. `loadWord_correct` proves every alignment
case, including unaligned assembly from bytes, and every size through four.
`loadWords_byte` proves existence of a result at each source byte's slot
and that encoding *any* such result via Memdata gives the original byte.
The prefix proof reuses PackedStructsProof.bytes_recompose.

This is a component semantics. It assumes the generated temporary already
holds the source address and that the address meets the specified alignment
conditions. It does not yet prove the address assignment, callee copy,
all ABI modes, or a Csem simulation. StructLoadProof and LCC built (1898
jobs). TransformAggregates and the three additional axiom checks passed
using only propext, Classical.choice and Quot.sound. Next verify freshness
of Rename's local names.

## 2026-12-14 — local alpha-renaming proof

The generated decimal names are injective, and a length+1 search cannot
fail even if used names have arbitrary suffixes or duplicates. TreeMap lookup
uses the actual derived identifier comparator, proved equal to the lexical
order on name followed by stamp. The proof uses a local transitivity instance.
`decls_safe` requires distinct previously unallocated identifiers and more
fuel than the list length. It proves collision freedom with earlier names
and among the output declarations, stamp preservation and agreement with
the function-body lookup environment. `decls_extend` preserves all prior
bindings. `evalExp_after_locals` proves equal evaluation over every store,
all expression fuel amounts and typed signed integer expressions if the
incoming environment preserves stamps. Coalescing of different public
declarations of one symbol, and the full scope traversal, remain outside
these direct results. Helper visibility was widened without changing code.

Rename, RenameProof and LCC (1899 jobs) built. TransformRename passes cases
with source shadowing, suffix clashes, an empty name and duplicate reservations.
All four proof checks depend on only the standard three axioms. Next prove
scalar initialization and hoisting at processDecl.

## 2026-12-14 — direct scalar declaration hoisting

`UnblockProof` proves the shared evaluator respects store equivalence,
including assignments, declarations, switch arms, and arbitrary block
continuations. The store relation compares every lookup including absent
versus uninitialized slots. `processDecl_int` characterizes the production
hoisting action, emitted assignment, declaration and scope event for a typed
integer expression. `processDecl_preserves` proves preservation before every
continuation. It assumes entry of the slot immediately before the assignment.
Moving many slots across preceding statements and the handling of arbitrary
compound literals are not established by this direct theorem. The symbolic
pass validator separately covers accepted programs end to end.

Unblock, UnblockProof and LCC (1900 jobs) built. TransformUnblock checks an
initializer referring to a prior binding, a block continuation, uninitialized
reads, a duplicate binding and the debug event. All printed proofs use at
most the standard three axioms. Next confirm every regression on final modules.

## 2026-12-14 — raw elaboration buffer and combined regression

`Cleanup.bufferFile_erase` proves action equality for the complete
`Elab.elab_file` computation, including failures and both monadic states.
`elab_file_buffer` recovers the unfiltered declarations for any successful
run. `funcArray_elab` shows the projection recognizes the actual implicit
static array initializer. `elab_file_preserved` lifts a defined observation
of the signed-integer projection to the exact cleaned result when no array
identifier is in Cleanup's reference set. The projection excludes only
static const char arrays named `__func__` with full literal initializers.
This result does not give the raw C language arbitrary global object
semantics or establish reference completeness. Next address the traversal.

Built all 18 changed or added Cparser modules explicitly and LCC (1901 jobs)
with the shared wrapper. The five tests TransformCleanup, TransformUnblock,
TransformRename, TransformAggregates and TransformValidation pass. Of 35
printed proofs, 15 use propext and Quot.sound and 20 also use Classical.choice.
TransformCleanup checks the actual parser and elaborator for implicit arrays,
a retained reference to `__func__[0]` and an unrelated static variable.

Before adding the last proof-only buffer module, built lcc (662 jobs) and
ran `bash tests/run.sh` with CompCert and its runtime from /home/degen2/lcc.
All 84 assembly outputs were byte-identical, and all 84 exit statuses and
stdout outputs matched. The regression is for the supported x86-64 target.

## 2026-12-14 — direct dependencies of all C globals

`CleanupTraversal` proves sublist extension and exact membership for every
syntax collector at every fuel. It connects direct references to both the
root sweep and the conditional sweep through `initial_cons` and `scan_cons`.
The identified dependencies of a global use the same budgets as the actual
pass. Widened helper visibility in Cleanup for use by its proof modules.

Cleanup, CleanupTraversal and LCC (1902 jobs) built. TransformCleanup passed
and its four additional axiom checks required only propext and Quot.sound.
This establishes accumulator independence, leaving syntax budget sufficiency
open. Next prove transitive reachability over these direct dependencies.

## 2026-12-14 — exact Cleanup reachability

`references_closed` proves that the production bound of one more sweep than
the length of the buffer suffices. Every sweep that leaves a missing dependency
decreases the number of inactive declarations. `Needed` is an independent
inductive reachability predicate rooted at exports. `references_iff` and
`program_iff_needed` establish exact agreement with the finite algorithm.
`dependency_resolution` preserves every matching definition and declaration
of each surviving dependency. `program_idempotent` proves a repeat invocation
in the required reverse-buffer order preserves the exact result.

CleanupReachability, LCC (1903 jobs) and TransformCleanup passed. The tests
include a cycle with and without a root, and duplicate declarations. The
five additional axiom checks use only the standard three. Reachability here
is over dependencies in the actual bounded traversal. An isolated typed
AST regression with a callback pointer and a typedef in its last parameter
shows the remaining cutoff matters. The result length drops from two to one
when the number of preceding int parameters goes from 1,000 to 1,032.
`decl_nodes` omits type nodes, giving the declaration a constant budget of
1,032. Next replace bounded syntax traversal with structural termination.

## 2026-12-14 — complete Cleanup type traversal

Cleanup now uses structural recursion on the syntax of types, initializer
lists, expressions, statements and declarations, mirroring the unbounded
OCaml traversal. This removes both the unproven declaration-derived cutoff
and the fixed 10,000-node typedef cutoff. The outer saturation budget is
unchanged, with sufficiency proved in CleanupReachability. The accumulator
proofs now recurse over syntax directly, so the exact graph results apply
to the revised pass with no syntax budget premise.

`Cleanup.addTyp_mem` and
`addVars_mem` give a syntactic characterization including arbitrary function
parameter lists. `callback_resolution` proves that a retained callback
declaration retains every provider of every parameter type reference.
This result quantifies over the entire typed AST, with no size restriction.

TransformCleanup tests the typed tree at lengths 1,000, 1,032 and 12,000,
and uses the real parser and elaborator on a generated source with 1,032
int parameters followed by a final typedef parameter. On the same raw
declarations, the previous Cleanup from 176c364 retained cb and main,
discarding T. The revised Cleanup retains T, cb and main. CompCert and
the rebuilt lcc produced byte-identical assembly for this source with
equal command arguments. Its lcc executable returned 42.

Built all 21 changed Cparser modules explicitly, LCC and lcc in a combined
build (2237 jobs). The five Transform tests passed on the final proof modules.
Of 47 checks, two use propext, 19 use propext and Quot.sound, and 26 also
use Classical.choice. Reran the full x86-64 tests/run.sh comparison with
the rebuilt lcc. All 84 assembly files matched byte for byte, all 84 exit
statuses and stdout outputs matched, and the receipt was complete and unique.

### Remaining scope

Graph reachability uses the pass's actual direct dependencies. The independent
syntax theorem here is for type references. Next extend that characterization
to all expression and statement uses, then connect global address resolution,
calls and effects to a semantics including memory. Signed-int execution and
driver validation still have the restrictions described above. Layout and
copying of complete aggregates, the generated access sequences, unstructured
switches and arbitrary control flow remain outside the direct pass proofs.
No new checker runs in the production driver.
