# Integer primitives

`LCC.Lib.Integers` now includes the 32-bit `divmodu2` operation from
`lib/Integers.v` and a kernel-proved `divmodu2_divu_modu` theorem for the
zero-high-word case used by x86 unsigned division. The proof establishes the
quotient bound, then connects the `BitVec` unsigned division/remainder
operations to CompCert's `divu` and `modu` definitions.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Integers.lean
lake build LCC.Lib.Integers
```

The corresponding 64-bit and signed extended-division lemmas remain future
work.
