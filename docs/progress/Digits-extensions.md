# Digits reconstruction and extensionality

This slice ports the next self-contained group from
`flocq/Core/Digits.v` into `LCC/Flocq/Reals/Digits.lean`:

- `Zsum_digit`, the finite weighted sum of radix digits;
- `Zsum_digit_digit`, identifying that sum with the remainder modulo the
  corresponding radix power; and
- `Zdigit_ext`, showing that all nonnegative-rank digits determine an integer.

The reconstruction proof uses the already available truncated division/modulo
identities (`ZOdiv_mod_mult`, `ZOmod_mod_mult`) and the integer division
identity. The extensionality proof chooses the radix exponent
`max |n1| |n2|`, uses `Zpower_gt_id` to bound both inputs below that power, and
then applies the reconstruction theorem to the common finite digit sum.

The remaining deliberate drops in this area—addition of digit slices and the
three slice-recombination theorems—remain separate because they depend on
additional carry/remainder lemmas.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Flocq/Reals/Digits.lean
lake build LCC.Flocq.Reals.Digits
```
