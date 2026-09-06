# Flocq rounding-kernel structural bounds

Added two real-free invariants to `LCC/Flocq/Round.lean`, corresponding to
`Calc/Round.le_cond_incr_le` and `BinarySingleNaN.le_choice_mode_le`:

- `cond_incr_bounds` proves that `cond_incr b m` lies between `m` and
  `m + 1`.
- `choice_mode_bounds` lifts that bound through all five IEEE-754 rounding
  modes, showing that the payload-free rounded mantissa is either unchanged
  or incremented once.

The latter is the discrete mantissa invariant needed by the later
`binary_round_aux` correctness proof.  It is proved without real arithmetic,
`sorry`, or axioms.  Verification:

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
