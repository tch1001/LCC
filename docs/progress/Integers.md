# Integer primitives

`LCC.Lib.Integers` now includes the 32-bit and 64-bit `divmodu2` operations
from `lib/Integers.v`, together with kernel-proved `divmodu2_divu_modu`
theorems for the zero-high-word case used by x86 unsigned division. Each
proof establishes the quotient bound, then connects the `BitVec` unsigned
division/remainder operations to CompCert's `divu` and `modu` definitions.

The signed extended-division family is now ported for both `I32` and `I64`:
`divmods2` uses `Int.tdiv`/`Int.tmod` on the sign-extended two-word
numerator, and `divmods2_divs_mods` proves CompCert's result under its
nonzero-divisor and non-overflow hypotheses. The local proofs establish the
signed-word join and quotient-range facts directly in this module, without
depending on X86-private models.

The Nat-indexed `bits_le` theorem is ported for both widths: bit inclusion
over a 32- or 64-bit word implies unsigned order via the kernel theorem
`Nat.le_of_testBit`. For 32-bit words, out-of-range bits are discharged by
`bits_above`; the 64-bit analogue uses `BitVec.getLsbD_of_ge` directly.
`bits_signed` remains deferred because its CompCert statement uses the
infinite signed-integer bit function, whereas this module's `testbit` is
defined on fixed-width `Int32`/`Int64` values with `Nat` indices.

The fixed-width `Int32.ror_rol_neg` identity is also ported: rotating by a
negative amount is equivalent to rotating in the opposite direction. Its
proof discharges CompCert's `(zwordsize | modulus)` side condition with the
concrete 32-bit modulus and uses the `BitVec` bit specifications.

The first two remaining 64-bit decomposition arithmetic lemmas are now
proved: `I64.decompose_shl_1` handles shifts below 32 bits crossing from the
low half into the high half, and `I64.decompose_shl_2` handles shifts from 32
through 63 bits by moving the low half and clearing the result's low half.

The corresponding logical-right-shift pair is now proved as well:
`I64.decompose_shru_1` handles high-to-low cross-half propagation for shifts
below 32, while `I64.decompose_shru_2` moves the high half into the low half
and clears the high half for shifts from 32 through 63.

The arithmetic-right-shift pair is now covered too: `I64.decompose_shr_1`
preserves the sign-propagating high half for shifts below 32, and
`I64.decompose_shr_2` handles shifts from 32 through 63 using the sign-filled
high word and the shifted high half in the low word.

The arithmetic word-assembly pair is now covered for addition and subtraction:
`I64.decompose_add` and `I64.decompose_sub` prove the low-word carry/borrow
forms of 64-bit addition and subtraction directly from the 32-bit unsigned
carry/borrow identities and `BitVec` modular arithmetic.

The full unsigned product bridge is now proved as well:
`I64.mul'_mulhu` reconstructs the 64-bit product of two 32-bit words from
`I32.mulhu` and `I32.mul`, using the Euclidean quotient/remainder identity.

The shift-composition pair is now proved for I32 as well:
`I32.shru_shl` gives the zero-extension split for logical right-after-left
shifts, and `I32.shr_shl` gives the corresponding sign-extension split for
arithmetic right shifts.

The signed word reconstruction theorem `I64.ofwords_add''` is now also part
of the shared integer bridge, exposing a signed high word plus unsigned low
word decomposition for downstream float conversions.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Integers.lean
lake build LCC.Lib.Integers
```
