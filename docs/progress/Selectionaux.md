# Backend.Selectionaux

`LCC.Backend.Selectionaux` ports `backend/Selectionaux.ml`, the cost and
pattern heuristics used by Cminor if-conversion.

## Covered surface

- unary and binary Cminor operation cost estimates;
- recursive expression cost and the branch-cost criterion;
- fast conditional-move classification for the x86-64 target;
- successor-pattern recognition in CminorSel statements;
- optimization and flag-dependent if-conversion heuristics.

## Lean adaptations

The target is fixed to x86-64, so `fast_cmove` uses the existing
`Archi.ptr64` definition rather than CompCert's multi-architecture string
configuration. OCaml's global `Clflags` refs are represented by the explicit
`Config` record. The source's impossible `assert false` cost cases return
zero in the total Lean function; those cases are outside the safe-expression
heuristic's normal input domain.

Focused compilation and smoke tests cover operation/expression costs,
conditional-move support, successor-pattern recognition, optimization
criteria, and both if-conversion flags.

The module remains outside `LCC.lean` to avoid competing with the parallel
agent's shared integration work.
