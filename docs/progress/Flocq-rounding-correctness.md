# Flocq rounding validity slice

`LCC.Flocq.Round` now proves the validity half of the overflow/fitting path:

- `binary_overflow_valid_binary` proves that the largest finite overflow result
  is bounded under the format side conditions;
- `binary_fit_aux_valid_binary` lifts canonical input validity through the
  finite-or-overflow split; and
- `SF2B_binary_fit_aux_not_nan` proves that materializing such a result cannot
  take the proof-erased NaN fallback.

The existing real-valued rounding equations remain separate. This slice
removes a concrete proof gap in the payload materialization boundary without
claiming the full `binary_round_aux_correct` theorem.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Round.lean
lake build LCC.Flocq.Round
```
