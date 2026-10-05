# LPMap1 sharing-aware combine

The Lean lattice port now implements CompCert's extracted sharing-aware
`LPMap1.xcombine` and routes both finite-map lattice `lub` implementations
through it.

`LCC.Lib.Lattice` adds:

- `LPMap1.CombineResult`, with the four Coq outcomes `same`, `same1`, `same2`,
  and `changed`;
- `LPMap1.optEq` and `LPMap1.treeAgree`, the pointwise lookup relation used by
  Coq's `xcombine_spec`;
- `LPMap1.XCombineSpec` and `LPMap1.resultTree`, which certify that reusing
  either input tree is semantically safe;
- source-shaped `opt_beq`, `Node_combine_l/r/2` logic, structural
  `xcombine`, and materializing `combine`;
- `xcombine_spec`, `gcombine`, `gcombine_bot`, and `gcombine_top`, which pin
  lookup behavior through both bottom- and top-defaulting map lattices.

The implementation follows `lib/Lattice.v` and the extracted
`extraction/Lattice.ml`: unchanged subtrees return `same`, `same1`, or
`same2`, while only genuinely changed nodes are rebuilt. Focused guards cover
all reuse outcomes and rebuilt-map lookups. `LPMap1.lub` and `LPMap.lub` retain
their proved lattice semantics while recovering CompCert's allocation
behavior.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Lib/Lattice.lean
lake build LCC.Lib.Lattice
```
