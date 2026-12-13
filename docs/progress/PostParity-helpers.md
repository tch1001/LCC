# Post-parity x86-64 Linux runtime

## 2026-12-14 — scalar conversions

`LCC.Runtime.Conversions` models the arithmetic in the SysV versions of
`runtime/x86_64/i64_{utod,utof,dtou}.S`. `utod_builtin` and `utof_builtin`
prove both outputs for every 64-bit word, including conversion to single
without intermediate rounding to double. `dtou_builtin` proves the
double-to-unsigned implementation whenever LCC assigns an unsigned result.
LCC's Flocq semantics supplies the signed conversions and floating-point
instructions with round-to-nearest-even arithmetic. The 2^63 threshold was
proved from its literal bits. The high branch uses a separate exact
subtraction proof because the existing 32-bit bias theorem needs a threshold
at most 2^53.

`lake build LCC.Runtime.Conversions LCC` succeeded (1,890 jobs).
`lake env lean tests/RuntimeConversions.lean` passed all ten boundary tests.
All three builtin theorems report only `propext`, `Classical.choice` and
`Quot.sound`. No failing commands remain. At this checkpoint these are
arithmetic results only. Next prove the byte-level branches and ABI results
against the SysV external-call step. The library, linker and physical
machine remain outside the compiler theorem.
