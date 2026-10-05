# Cparser.SwitchNorm

`LCC.Cparser.SwitchNorm` ports `cparser/SwitchNorm.ml`/`.mli`.

## Covered surface

- flattening and grouping switch bodies into ordered case fragments;
- normalization of structured switches;
- lowering of unstructured switches, including generated labels, case
  dispatch gotos, end labels, and loop-sensitive break rewriting;
- recursive statement and function-definition transformation;
- program-level transformation with source-order preservation.

## Lean adaptations

The OCaml global label counter is an explicit `LabelState` threaded through a
`SwitchM` computation. Unsupported unstructured switches are reported via
`Diagnostics.Diag`; the returned transformed program remains available when
diagnostics are non-fatal. Assertion-only malformed-body paths are totalized
with conservative preservation of the original node. Switch flattening, case
collection/substitution, and skip/debug recognition now recurse structurally;
they no longer stop silently at the former 10,000-step implementation bound.
Focused guards exercise inputs beyond that old cutoff.
