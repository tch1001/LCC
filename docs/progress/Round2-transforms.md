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
