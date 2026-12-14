# Structured loops across the C transformations

## 2026-12-14 · Pre-hoisting typed semantics

`LCC.Cparser.CSemantics.TypedLoops` extends the loop evaluator to statement
blocks. A sibling uses the same remaining fuel as its neighbors. The first
break, continue or return bypasses the rest of the block. The declarations,
stores and simple effects follow CSemantics and the loop rules are the ones
from C2CLoopSemantics. A declared stamp cannot be entered twice on one path,
including a declaration executed on several iterations. This evaluator uses
the already elaborated enclosing block for a declaration in a for header.

Built `LCC.Cparser.TypedLoopSemantics` explicitly and launched the LCC build.
`tests/TransformTypedLoops.lean` passed seven parser-to-typed regressions,
including both kinds of loop exit, return, failed reads, nontermination and
low fuel. Both printed equations use only propext and Quot.sound. Next prove
a simulation through block flattening and local hoisting.

## 2026-12-14 · Common expression terms and actions

The first LCC build passed in 2364 jobs. Both typed and transformed
evaluators observed the same results on unchanged 03 and 04 in a local
inspection of the real parser, elaborator and transformation trace.

`LoopEffects` defines symbolic expressions and actions independent of the
spelling of stamped identifiers. `term_eval` proves their meaning for any
store. `effect_source` and `declare_source` project successful executions
into the same action semantics. `effect_target` and `clause_target` realize
the corresponding target statement if the assignment slot is live. The
proof also covers uninitialized declarations and the initial store of all
hoisted locals. It gives no general memory or aliasing model.

LoopEffects and LCC built (2365 jobs). The seven focused regressions and
eight axiom queries passed, using only propext and Quot.sound. Next lift the
simulation to whole control-flow trees, including early exits.

## 2026-12-14 · Source convergence

`LoopCode` preserves explicit sequencing, removes skips at the block list
spine, and models break, continue and return exits. `source_converges`
takes a successful pre-hoisting run at any finite fuel and a syntactic
fragment check. It proves every sufficiently deep execution of the common
tree returns the projected outcome. The threshold accommodates block
flattening that increases sequence depth. The proof covers arbitrary
incoming stores, initializers, while, do, for, nested loops and early exits.
Only skips or expression statements are permitted for normalized for-loop
initialization and increment clauses. Switch labels are outside this proof.

Built LoopCode and LoopSource explicitly and LCC (2367 jobs). All focused
source guards and ten axiom queries passed with at most propext,
Classical.choice and Quot.sound. Next prove the converse direction at the
hoisted target and compose the actual driver passes.

## 2026-12-14 · Target simulation and five-stage driver proof

`target_realizes` realizes one terminating tree execution in the actual
post-hoisting `CSemantics.Loops.run`. It preserves the availability of all
local slots at normal, break and continue exits. `LoopProof.validate`
compares the complete symbolic trees and checks the two program entry frames,
all control constructs, term operations and target slots. This comparison
does not evaluate main. A source observation is a separate premise of
`validate_converges`, which proves the target observation for all sufficiently
large fuel. No hypothesis about the target result is needed.

`LCC.Driver.FrontendHook.checkLoopTransforms` checks each transformation
against the same original block-based tree in the existing exact driver
trace. `TransformTrace.checkLoops_sound` proves convergence for all five
intermediate results, including the optional emulation passes.
`transformWithDebug_loop_validated` supplies the existential fuel needed by
the direct C2C proof. The production driver is unchanged.

All seven modules and LCC built together (2370 jobs). The focused tests
TransformTypedLoops and TransformLoopProof and the additional
TransformLoopDriverProof guards passed. All 17 axiom queries used only
propext, Quot.sound and optionally Classical.choice. Reran the real parser,
elaborator and transformation trace using the shared wrapper with
`lake env lean --run tests/TransformLoopDriverProof.lean tests/c/0[1-4]*.c`.
The four unchanged files passed, with observations 42, 30, 83 and 100.
The test reruns both evaluators at 512 as a regression. The theorem does
not require a common fuel or compare the two returned values.

The validation is forward preservation of defined signed-integer results.
This is a checked fragment and an optional companion to the production
driver. Repeated execution of a declaration, globals, calls, memory, gotos
and switches remain outside this particular proof. Next strengthen
convergence to a computable fuel bound suitable for bounded clients.

## 2026-12-14 · Computable additive fuel bound

Replaced the existential depth in the source proof with the explicit
threshold `extra s + f`. `extra` charges the block list spine, takes the
maximum of branch costs and carries the body allowance through a loop
unchanged. Induction covers recursive re-entry of a loop and the generated
skip-initialized for continuation. Both the original eventual-convergence
interface and the existential target theorem remain available.

`LoopProof.validate_bound`, `TransformTrace.checkLoops_bound` and
`transformWithDebug_loop_bound` now give the post-hoisting observation at
every fuel at least `LoopProof.targetFuel p f`. The same bound suffices for
all five intermediate outputs. A flat block of 48 updates terminates at
source fuel four, exhausts that fuel after flattening, and succeeds at the
computed target fuel. Updated the command-line regression to run the target
at its proved allowance. The checker itself still never evaluates a return.

All seven modules and LCC built (2370 jobs). All three focused tests passed
again, including the unchanged 01–04 inputs. Ten axiom checks use propext
and Quot.sound, eleven also use Classical.choice. Next address scope and
repeated block-entry restrictions without changing the elaboration API.

## 2026-12-14 · Lexical lifetime model

Added a separate `CSemantics.ScopedLoops` for trees with declarations in
repeatedly entered blocks. On normal, break and continue exits, it retains
only slots present upon entry. `lookup_restrict` proves the exact lookup
equation, including uninitialized outer slots. `LoopScopeModel` relates the
source to a state that may still have more initialized slots. The term
and action simulation lemmas preserve successful observations, including
short-circuited operations. The shared TypedLoops API is unchanged.

ScopedLoopSemantics, LoopScopeModel and LCC built (2372 jobs). The seven
TransformScopedLoops cases and four standard axiom checks passed. Repeated
initialized declarations, local writes before reads, nested for headers,
shadowing and early exits all passed. In a negative case the hoisted target
can see a previous local value while the source has an undefined read.
This demonstrates why successful source evaluation remains necessary.
Next lift the relation to all structured statements and the trace checker.

## 2026-12-14 · Lexical driver simulation

`scoped_bound` lifts inclusion of defined source reads through every
supported control-flow constructor, including re-entry into a loop body,
nested for headers, block exit on break and continue, and return.
`validate_scoped`, `TransformTrace.checkLoops_scoped` and
`transformWithDebug_loop_scoped` preserve a defined scoped observation
through the same five stages with the same additive fuel bound. This adds
no dynamic checks or result comparisons to the validator.

Explicit builds of all ten modules and LCC passed (2373 jobs).
`lake env lean --run tests/TransformScopedLoops.lean tests/c/0[1-4]*.c`
passed all guards and both evaluators on all four unchanged files. All
eight additional axiom queries use only the usual three. Together with
the preceding tests this gives 29 printed proof checks.

The scoped result starts with a typed tree. It is separate from the shared
Cabs-to-TypedLoops interface whose declarations still require a single
entry per stamp. Applying the wider rule to source bytes will need a
corresponding lexical source proof. Next expose reusable structural
equations for handoff to a scoped elaboration theorem.

## 2026-12-14 · Exact equivalence between post-hoisting stages

`LoopProof.target_shape` derives
source admissibility and zero additional fuel for every checked target.
The two typed run functions coincide there by `target_run`. Any two
accepted transformations of a common source consequently validate against
one another. `target_eq` proves exact equality of the two optional results
at every fuel, without requiring a terminating source. Agreement on failure
does not establish termination. `scoped_typed_agree` proves that, on their
common defined domain, the two source semantics yield the same result even
when using different fuel.

`transformWithDebug_loop_stages` recovers the actual intermediate trace,
debug result and diagnostic state and proves that every checked stage
agrees with the final output at any chosen post-hoisting fuel. Tests cover
both optional passes enabled on a terminating loop, a divergent loop and a
failed read at all fuel amounts from zero through fifteen.

Explicit builds of all 11 modules and LCC passed (2374 jobs). The driver
test reran on unchanged files 01–04. Of the 34 proof checks across four
focused test files, 13 depend on propext and Quot.sound, 21 also depend
on Classical.choice. No production changes or new axioms. This is the
integration handoff. Remaining work includes a source-side proof for
lexical lifetimes, support for switches nested inside loops and effects
through aliases or calls. The old non-loop checker remains available.
