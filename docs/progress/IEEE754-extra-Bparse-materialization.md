# Bparse proof-carrying materialization

The materialization gap in `LCC.Lib.IEEE754_extra` is closed under Flocq's
format assumptions `0 < prec` and `prec < emax`.

`bparse_SFdiv_valid_binary` proves `SpecFloat.valid_binary` for the exact
finite/finite `SFdiv` used by the negative-exponent branch. Away from `emin`,
`bparse_scaled_div_lower` and `bparse_digits_ge` show that the scaled quotient
has at least `prec` binary digits, which supplies the exponent precondition of
`binary_round_aux_valid_binary`. At `emin`, a positive quotient uses that same
committed validity lemma directly. The remaining zero-quotient case is handled
by `bparse_binary_round_aux_zero_emin_valid`: round-to-nearest-even can produce
only zero or the least positive subnormal, and both are valid. The existing
`bparse_SFdiv_not_nan` theorem supplies the independent non-NaN proof.

The generic `Bparse` signature carries no format hypotheses and is retained
for compatibility. `Bparse_proved` is the fallback-free API for well-formed
formats; its division branch materializes with `SF2B_valid_non_nan` instead of
`BSN2B'`. `Bparse_eq_proved` proves that the generic and proof-carrying parsers
agree, using `BSN2B'_eq_SF2B_valid_non_nan` at the only differing branch.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Lib/IEEE754_extra.lean
lake build LCC.Lib.IEEE754_extra
```
