# Flocq `Digits.v` digit-addition parity slice

Status date: 2026-10-05.

This bounded slice ports the first source-order omission after `Zdigit_ext`
from upstream `flocq/Core/Digits.v` into
`LCC/Flocq/Reals/Digits.lean`:

- `ZOmod_plus_pow_digit`;
- `ZOdiv_plus_pow_digit`; and
- `Zdigit_plus`.

The public statements preserve Flocq's generic radix, truncated division and
remainder semantics, same-sign premise, and nonoverlapping-digit premise.  The
remainder proof reconstructs bounded low-order digits with `Zsum_digit`, as in
the Coq proof, and separates nonnegative and nonpositive truncated-remainder
cases.  The quotient theorem follows by the truncated quotient/remainder
decomposition, and `Zdigit_plus` applies both results after shifting by the
requested digit rank.

The next source-order omissions remain the three slice-recombination theorems:
`Zslice_slice`, `Zslice_div_pow_scale`, and `Zplus_slice`.

Validation:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Reals/Digits.lean
lake build LCC.Flocq.Reals.Digits
```

Both commands passed.  `#print axioms` for all three new theorems reports only
`propext`, `Classical.choice`, and `Quot.sound`.
