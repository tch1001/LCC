# Cparser.Transform

`LCC.Cparser.Transform` ports the generic C-to-C transformation framework
from `cparser/Transform.ml` and `.mli`.

## Covered surface

- fresh temporary allocation and collection;
- l-value binding for expressions with side effects;
- assignment and pre/post increment expansion;
- context-sensitive expression handling (`Val` versus `Effects`);
- recursive statement traversal, including inline-assembly operands;
- per-function temporary collection and local declaration extension;
- configurable, source-order-preserving global-program traversal.

## Lean adaptations

The OCaml module uses mutable references for the temporary list and raises
exceptions for impossible operator cases. Lean uses an explicit `TempState`
threaded through `StateM`, and those operator mappings return `Option`.
Traversal recursion is explicitly fuel-bounded, while `ProgramConfig` makes
the declaration and definition callbacks pure and testable.

The module is intentionally not imported by `LCC.lean` yet, so the shared
import list remains available for the parallel integration work.

