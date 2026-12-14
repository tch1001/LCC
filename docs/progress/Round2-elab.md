# Cabs loop semantics and Elab validation

## 2026-12-14 • Independent bounded source evaluator

`LCC.Cparser.ElabLoopSemantics` evaluates the existing Cabs syntax with
the earlier source-name stack, integer expression and assignment semantics.
It adds structured while, do/while and for statements. Break and continue
are consumed by the nearest enclosing loop. The increment follows continue
in a for loop. A return bypasses the increment and test. Declaration groups
are expanded in source order. For-declarations have a fresh block scope.
Sibling statements share one depth budget. A failed expression, unsupported
path or exhausted budget cannot supply a termination result.

Built TypedLoopSemantics, ElabLoopSemantics and root. The typed semantics
is a local dependency sync of transforms `f7ffeea`. Skip sync-only commit
`c2be141` when integrating that branch. `tests/ElabLoopSemantics.lean`
passed twelve guards, two standard axiom queries and both unchanged files.
With fuel 128, 03_if_while.c returned 83 and 04_for_break_continue.c
returned 100. With fuel 4 both returned no observation. Next, validate
the full Cabs and typed trees and prove agreement at every fuel.
