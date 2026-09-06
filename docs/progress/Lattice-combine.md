# LPMap1 sharing-compatible combine surface

The Lean lattice port now exposes the semantic contract of CompCert's
`LPMap1` `xcombine` result without changing the existing `lub` implementation.

`LCC.Lib.Lattice` adds:

- `LPMap1.CombineResult`, with the four Coq outcomes `same`, `same1`, `same2`,
  and `changed`;
- `LPMap1.optEq` and `LPMap1.treeAgree`, the pointwise lookup relation used by
  Coq's `xcombine_spec`;
- `LPMap1.XCombineSpec` and `LPMap1.resultTree`, which let a future sharing
  implementation certify that reusing either input tree is semantically safe;
- `LPMap1.treeAgree_combine`, `xcombine_spec`, `resultTree_agree`, and
  `resultTree_get`.

The supplied `LPMap1.xcombine` is intentionally a correctness-preserving
fallback that returns `changed (PTree.combine f m1 m2)`. The recursive
`Node_combine_l/r/2` sharing algorithm remains out of scope for this bounded
slice; clients can replace only the result-producing function once structural
sharing is worth pursuing. Existing `LPMap1.lub` and all lattice semantics are
unchanged.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Lib/Lattice.lean
```
