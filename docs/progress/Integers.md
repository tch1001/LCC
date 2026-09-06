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

The Nat-indexed `bits_le` theorem is also ported: bit inclusion over the
32-bit word implies unsigned order via the kernel theorem
`Nat.le_of_testBit`, with out-of-range bits discharged by `bits_above`.
`bits_signed` remains deferred because its CompCert statement uses the
infinite signed-integer bit function, whereas this module's `testbit` is
defined only on `Int32` and `Nat` indices.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Integers.lean
lake build LCC.Lib.Integers
```
