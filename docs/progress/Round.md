# Flocq rounding-kernel structural bounds

Added two real-free invariants to `LCC/Flocq/Round.lean`, corresponding to
`Calc/Round.le_cond_incr_le` and `BinarySingleNaN.le_choice_mode_le`:

- `cond_incr_bounds` proves that `cond_incr b m` lies between `m` and
  `m + 1`.
- `choice_mode_bounds` lifts that bound through all five IEEE-754 rounding
  modes, showing that the payload-free rounded mantissa is either unchanged
  or incremented once.

The latter is the discrete mantissa invariant needed by the later
`binary_round_aux` correctness proof. It is proved without real arithmetic or
proof escapes. Verification:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Round.lean
lake build LCC.Flocq.Round
```

Both checks pass.

The alignment API now also exposes two structural invariants:
`shl_align_snd_of_le` identifies the requested exponent when alignment shifts
down, and `shl_align_eq_self_of_not_lt` proves the no-op branch when the target
exponent is not lower.

The payload-level arithmetic wrappers also expose the six structural NaN
clauses `is_nan_Bminus_l/r`, `is_nan_Bmult_l/r`, and `is_nan_Bdiv_l/r`.
These follow directly from the payload-free `SpecFloat` NaN cases and require
no real-valued correctness assumptions.

The same structural treatment now covers fused multiply-add:
`SFfma_nan_l/r/s` and `is_nan_Bfma_l/r/s` prove propagation from either
product operand or the addend.

The overflow classifier now also has the structural theorem
`binary_overflow_not_nan`, proving that every rounding-mode overflow result is
either finite or infinite and never NaN.

The fitting step now exposes the corresponding `binary_fit_aux_not_nan`
invariant: its finite branch is manifestly non-NaN, and its overflow branch
reuses the overflow classifier theorem.

The rounding kernel now proves the structural non-NaN invariant for its
intended nonnegative-mantissa inputs.  `shr_1_nonneg` and
`repeat_shr_1_nonneg` show that right shifts preserve nonnegativity;
`shr_nonneg` and `shr_fexp_nonneg` lift that fact through alignment; and
`binary_round_aux_not_nan` uses `choice_mode_bounds` to show that the final
negative-mantissa branch is unreachable.  The same result is exposed for
`binary_round_not_nan` and `binary_normalize_not_nan`, so the totalized NaN
fallback in those definitions is now ruled out structurally, without proving
the large real-valued `binary_round_aux_correct` theorem.

The payload bridge now also exposes the constructor-level invariants
`SF2B_zero_not_nan`, `SF2B_infinity_not_nan`, `SF2B_finite_not_nan`, and
`SF2B_finite_is_finite`, making the bounded finite materialization cases
available without opening the dependent implementation.

The integer validity layer is now strong enough to construct proof-carrying
payload floats without an executable boundedness re-check. Mantissa-shift and
digit bounds establish `binary_round_aux_valid_binary`, which lifts through
alignment to `binary_round_valid_binary` and
`binary_normalize_valid_binary`. The generalized
`binary_round_aux_valid_binary_of_nonneg` also covers a zero mantissa carrying
an inexact location: alignment places it at `emin`, and rounding can produce
only zero or the canonical one-bit minimum result.

The complete payload-free arithmetic layer now has validity projections under
`0 < prec` and `prec < emax`:

- `SFadd_valid_binary` and `SFsub_valid_binary` use exact normalization.
- `SFmul_valid_binary` uses `Zdigits2_mul_ge`, the bounded-float dichotomy
  `bounded_exponent_eq_emin_or_digits_eq`, and
  `SFmul_round_exponent_le` to satisfy the rounding precondition.
- `SFdiv_core_nonneg_exponent_le` proves that the division core returns a
  nonnegative quotient mantissa at or below its canonical exponent, including
  zero-mantissa gradual underflow; `SFdiv_valid_binary` consumes it.
- `SFsqrt_core_nonneg_exponent_le` proves the analogous square-root property
  from the integer-square-root bound; `SFsqrt_valid_binary` consumes it.
- `SFfma_valid_binary` sends both exact finite branches through
  `binary_normalize_valid_binary` and handles all structural branches directly.

These validity projections pair with the existing `binary_round_aux_not_nan`,
`binary_normalize_not_nan`, and structural operation NaN facts. Legitimate
operation NaNs still go through the supplied payload handler, while finite
results can no longer reach the invalid-finite fallback.

`SF2B_valid` and `SF2B_valid_non_nan` consume the proofs directly. The
fallback-free payload entry points are now `Bplus_proved`, `Bminus_proved`,
`Bmult_proved`, `Bdiv_proved`, `Bsqrt_proved`, `Bfma_proved`, and
`binary_normalize_proved`. Their matching `*_eq_proved` theorems establish
equality with every legacy API under the format hypotheses.

The existing unconstrained names remain total and unchanged for compatibility:
callers can supply malformed format parameters, for which validity is genuinely
false, so their checked fallback cannot be removed from the generic signature.
