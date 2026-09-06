# Bounded all-successor interpreter exploration

`LCC.Driver.Interp` now exposes `explore_all_fuel`, a total executable
enumerator for the interpreter's `Mode.All` successor frontier. It records
source/target state IDs, reduction rules, termination codes, stuck states, and
the remaining frontier when the explicit round bound is exhausted.

The bound is intentional. CompCert's OCaml driver deduplicates states with a
structural comparison, while Lean's `Csem.state` contains proof-carrying
memory fields and has no executable equality. This port therefore preserves
every successor instead of silently merging states; a future target-specific
state comparator can be verified and supplied without changing the stepping
kernel.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Driver/Interp.lean
lake build LCC.Driver.Interp
```
