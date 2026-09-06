# Splitting port

`LCC.Backend.Splitting` ports the live-range splitting phase of
`backend/Splitting.ml`, including mutable live-range unification, backward
live-range analysis, and register renaming.

The union-find `repr` operation now uses a range-table-size fuel bound for
path compression. The monadic Kildall loop also uses the existing
`PrimIter.num_iterations` bound from CompCert's iteration layer. Public APIs
are unchanged; malformed direct states and fuel exhaustion have deterministic
total fallbacks, while well-formed compiler states follow the original
algorithm.
