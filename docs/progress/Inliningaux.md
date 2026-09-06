# Inliningaux

Ported `backend/Inliningaux.ml` and `backend/Inliningaux.mli` to
[`LCC/Backend/Inliningaux.lean`](../../LCC/Backend/Inliningaux.lean).

The port provides the total APIs `inlining_analysis`, `static_called_once`,
and `should_inline`, together with the source-compatible analysis helpers and
`inlining_info` record. RTL, AST, `PTree`, and the positive finite set use the
existing Lean representations.

OCaml's mutable `Clflags` references and `C2C.decl_atom` table are represented
by the explicit `inlining_config` argument. The configuration stores existing
`Clflags` and `C2C.AtomTable` values, and the implementation calls the existing
`C2C.atom_is_static` and `C2C.atom_inline` queries. The `coq_function`/RTL
function parameter of `should_inline` is retained but intentionally unused,
matching the OCaml heuristic.

Validation: `lake env lean -DwarningAsError=true LCC/Backend/Inliningaux.lean`.
