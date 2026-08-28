# Flocq Core/Digits.v → LCC/Flocq/Reals/Digits.lean

Written by the orchestrator: the porting agent completed the file (787 lines,
builds green, zero escapes) and died at a session limit while writing this doc.
Verified independently: `#print axioms` on `Zdigits2_Zdigits` and
`Zdigits_correct` → `[propext, Classical.choice, Quot.sound]`.

## Coverage
Zdigit, Zscale, Zslice, Zdigits over generic radix with the Zdigits_correct /
Zdigits_le_Zpower / Zpower_le_Zdigits bound family, per the file's doc comments.
Coq's fuel-indexed `digits2_Pnat`/`Zdigits_aux` have no Lean counterpart — the
value is defined directly (see header comment in the file).

## The bridge (the point of the task)
- `Zpos_digits2_pos (m : Pos)` — Digits.lean:737
- `Zdigits_digits2 (m : Pos)` — Digits.lean:763
- `Zdigits2_Zdigits (n : Int) : Zdigits2 n = Zdigits radix2 n` — Digits.lean:770
- `Zdigits2_pos_digits2 (m : Pos)` — Digits.lean:783

These give the B2R wave its crossing between the kernel's computable
`canonical_mantissa` (Pos.digits2/Zdigits2) and the reals-side cexp-based
`canonical`. LCC/Flocq/Bits.lean was NOT modified (bridge proved from existing
`Pos.digits2_spec`).
