# Bparse proof-carrying materialization groundwork

`LCC.Lib.IEEE754_extra` now proves the integer-only lower bounds needed to
replace `Bparse`'s legacy `BSN2B'` materializer. `bparse_scaled_div_lower`
shows that the scaled finite quotient exposes at least the requested precision,
`bparse_digits_ge` converts the power bound to a `Zdigits2` bound, and
`bparse_SFdiv_not_nan` rules out the NaN branch for the exact finite/finite
division shape used by decimal and hexadecimal literal parsing.

The final switch is intentionally not claimed yet. A complete
`SpecFloat.valid_binary` proof for that `SFdiv` result still needs the exponent
precondition consumed by `binary_round_aux_valid_binary`, including the
zero-quotient-at-`emin` branch. Until that proof exists, `Bparse` retains its
total `BSN2B'` compatibility path rather than asserting an unsupported bound.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Lib/IEEE754_extra.lean
lake build LCC.Lib.IEEE754_extra
```

