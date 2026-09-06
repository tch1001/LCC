# Integer primitives

`LCC.Lib.Integers` now includes the 32-bit and 64-bit `divmodu2` operations
from `lib/Integers.v`, together with kernel-proved `divmodu2_divu_modu`
theorems for the zero-high-word case used by x86 unsigned division. Each
proof establishes the quotient bound, then connects the `BitVec` unsigned
division/remainder operations to CompCert's `divu` and `modu` definitions.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Integers.lean
lake build LCC.Lib.Integers
```

The signed extended-division (`divmods2`) family remains future work.
