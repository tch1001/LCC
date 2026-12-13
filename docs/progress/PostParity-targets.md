# Shared target infrastructure

## 2026-12-14 · Machine parameters and target enumeration

`LCC.Target.Spec` models the 39 distinct configurations of CompCert 3.17's
documented configure targets. ARM's two byte orders, five models and two ABIs
give 20. PowerPC's three models and three platforms give nine. IA32 has two,
x86-64 four, AArch64 two, and each RISC-V width has one. Aliases share a
configuration. Manual configuration is outside this set.

The inductive type excludes invalid combinations. `Target.all_complete`,
`all_nodup` and `all_length` prove exact enumeration. `Target.Ptrofs t` is a
BitVec at the target width. Its bit count equals eight times the pointer
size. `splitlong_ptr32` proves the implication required in Archi.v. PowerPC
ppc64 and e5500 demonstrate why the converse fails.

The existing Lean development unfolds x86 constants in proofs, represents
Ptrofs as BitVec 64 and uses I64 directly at pointer sites. Replacing one
file at build time would leave the others specialized. New code therefore
takes an explicit Target while the original verified compiler remains a
fixed specialization. No additional code generator is enabled.

`lake build LCC.Target.Spec` and `lake env lean tests/TargetSpec.lean` and
`lake build LCC` passed (1,890 jobs). The inspected proofs use at most propext. The tests exercise widths,
wraparound, endianness, split longs, and Cygwin. Next connect target names
and actual driver configurations, checking the deployment boundary.
