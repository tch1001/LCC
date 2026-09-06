# `LCC/Lib/Camlcoq.lean`

Ports the source-facing conversion layer from `lib/Camlcoq.ml`:

- total Lean counterparts for the extracted `nat`, `positive`, `N`, and `Z`
  conversions and comparison helpers;
- 32/64-bit integer and pointer conversion names used by extracted code;
- the exact compact/canonical atom encoding from `pos_of_string`;
- explicit atom interning, externalization, canonical-mode selection, and
  fresh-identifier state in `AtomState`.

Lean's `LCC.Floats` already exposes the required bit-level float bijections, so
the OCaml runtime float wrappers are intentionally not duplicated.

Invalid host integers that cannot represent a Coq positive are totalized to
`xH`; normal CompCert callers only pass positive values. The former mutable
hash tables are explicit association lists in `AtomState`, preserving the
observable allocation behavior without process-global state.

Verification:

- `lake build LCC.Lib.Camlcoq`
- `lake env lean -DwarningAsError=true LCC/Lib/Camlcoq.lean`
- focused guards for empty canonical encoding, atom fallback/interning, and
  signed decimal conversion
