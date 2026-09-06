# CalcSqrt square-root API

This slice ports the four deliberate square-root declarations left out of
`LCC/Flocq/Reals/Raux.lean` because they depend on Mathlib's real square-root
theory. The public equivalents are now in
`LCC/Flocq/Reals/CalcSqrt.lean`, in namespace `LCC.Flocq`:

- `sqrt_ge_0 (x : ℝ) : 0 ≤ Real.sqrt x`
- `sqrt_neg (hx : x ≤ 0) : Real.sqrt x = 0`
- `sqrt_bpow (beta : Radix) (e : Int) :
  Real.sqrt (bpow beta (2 * e)) = bpow beta e`
- `sqrt_bpow_ge (beta : Radix) (e : Int) :
  bpow beta (e / 2) ≤ Real.sqrt (bpow beta e)`

The proofs use Mathlib's `Real.sqrt_nonneg`, `Real.sqrt_eq_zero'`,
`Real.sqrt_mul_self`, and monotonicity of `Real.sqrt`, together with the
existing radix-power API. The Lean `Int` exponent division matches the
flooring behavior needed by the Coq `Z.div2` statement.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Reals/CalcSqrt.lean
lake build LCC.Flocq.Reals.CalcSqrt
```
