# Float operation properties

The real-free counterparts of CompCert's `add_commut` and `mul_commut` are
now exposed as `*_real_free` for both `Float` (binary64) and `Float32'`
(binary32). They are proved through
the real-free `Bplus_commut`/`Bmult_commut` layer and preserve CompCert's
condition that at least one operand is non-NaN, so architecture-specific NaN
selection never has to choose between two payloads.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Floats.lean
lake build LCC.Lib.Floats
```
