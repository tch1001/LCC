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

The follow-up slice now also ports the three source-order recombination
theorems: `Zslice_slice`, `Zslice_div_pow_scale`, and `Zplus_slice`. Their
statements retain generic radices and signed `Int` indices. The proofs use
digit extensionality, preserve truncated division for negative operands, and
derive the same-sign premise required by `Zdigit_plus`; no declaration from
this source group remains dropped.

Validation:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Reals/Digits.lean
lake build LCC.Flocq.Reals.Digits
```

Both commands passed after each slice; the focused build covers 954 jobs.
`#print axioms` for the digit-addition theorems reports only `propext`,
`Classical.choice`, and `Quot.sound`.
