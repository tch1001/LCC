# 2026-12-14 — x86-64 Linux generated-code benchmark

## Runner checkpoint

Added [the opt-in runner](../../tests/benchmarks/RUNTIME.md) and fault
injection tests. In the bench worktree at the parity checkpoint with cached
LCC `0e319d0d…`, Ubuntu GCC 11.4.0 and the local CompCert checkout
`/home/degen2/lcc`, Python tests passed 6/6. The documented detached
checkout command with CPU 15, two pairs and **no case filter** passed 25
programs, 75 preflights and 100 timed executions. LCC emitted 16 literal
range warnings for the raytracer. Its image matched. Screening uncovered
two signed shift sanitizer failures before case selection (see runner notes).
No compiler, proof or integration changes. These checks are empirical.
Next run ten pairs per case and profile the largest discrepancies outside
the timing interval. Optimiser implementation stays deferred until pipeline
formalisation.
