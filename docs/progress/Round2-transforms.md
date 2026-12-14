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
