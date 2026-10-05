# AisAnnot

`LCC.Backend.AisAnnot` is a standalone pure port of
`/home/degen2/lcc/backend/AisAnnot.ml` and `.mli`.

Completed:

- annotation fragment type with `Label`, `String`, and `Symbol`;
- total parsing of `%%`, `%here`, `%eN`, `%lN`, and bell delimiters;
- expression and lvalue argument rendering, including memory/global-address
  fragments and nested `splitlong`/`addptr` expressions;
- the source merge/newline behavior;
- JSON fragment conversion with the OCaml escaping behavior;
- explicit persistent annotation accumulation state, with source-order reads
  and reset;
- C-expression validation for floating-point and volatile parameters, plus
  unused-parameter reporting.
- pointer offsets reproduce `camlint_of_coqint`/`%ld` by formatting the signed
  low 32 bits, including truncation of wider `Ptrofs` values.

Intentional boundaries:

- `RenderResult` exposes failures and diagnostics instead of raising
  `Bad_parameter`, using regex exceptions, or writing to `Diagnostics`.
  OCaml assertion paths for float/single builtin arguments are explicit
  rendering errors.
- `State` replaces the OCaml `ais_annot_list` reference.  `add_ais_annot`
  returns an updated state and result; `get_ais_annots` returns the cleared
  state and the annotations.
- `Cparser.Cutil` is read-only input for the existing float/volatile
  predicates.  Diagnostics remain local to this module and do not alter
  `Cparser/Diagnostics.lean`.

Verification:

- `lake env lean -DwarningAsError=true LCC/Backend/AisAnnot.lean`
