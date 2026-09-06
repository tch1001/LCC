# Flocq relative error

`LCC.Flocq.Reals.Relative` ports `Relative.relative_error_FLT_ex`.
It combines the existing strict `error_lt_ulp` theorem with
`ulp_FLT_le`, then converts the absolute error bound into
`round x = x * (1 + eps)` while handling `x = 0` constructively.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Reals/Relative.lean
lake build LCC.Flocq.Reals.Relative
```
