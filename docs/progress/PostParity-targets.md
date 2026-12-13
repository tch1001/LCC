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

## 2026-12-14 · Checked driver selection

`LCC.Target.Selection` encodes the configure aliases and the five machine
fields of CompCert's generated .ini. `ofKey_iff` and `parse_iff` are
bidirectional for arbitrary inputs. Each key and each accepted spelling
identifies a unique target. Unknown spellings and invalid tuples give none.
For RISC-V only Linux is accepted, following the documented target set.

`LCC.Driver.Target` connects these results to the existing Config and
validateTarget. `validateRequest_iff` proves that validation succeeds exactly
when the selected configuration denotes Target.built and the optional
effective name belongs to its accepted spellings. Both lcc and clightgen call
this after expanding response files. This prevents an explicit -conf or
COMPCERT_CONFIG pointing to x86-64 from overriding a request for a different
target without an error. -target still participates in CompCert's .ini search
and requires an existing configuration file. Use -conf directly for custom
filenames. The standalone lcc queries --list-targets and --target-info NAME
report which configurations have models and which can compile.

The proofs concern machine metadata and the selected name. They say nothing
about filesystem search, option tokenization, the behavior of external tools
declared in a configuration file or a new simulation theorem for another CPU.
The pre-existing search_argv uses the last occurrence.

Checks passed using the shared Lean wrapper.

- `lake build LCC.Target.Selection` and `lake build LCC.Driver.Target`.
- `lake build LCCMain ClightgenMain lcc clightgen LCC` (2,241 jobs).
- `lake env lean tests/TargetSelection.lean`. Inspected proofs use at most
  propext, Classical.choice and Quot.sound.
- `bash tests/target-selection.sh` exercised both CLIs, environment and file
  conflicts, response files, target listings, failed output creation, and
  x86-64 assembly equivalence after removing only the command-line comment.
- The unchanged tests/driver-cli.sh ran from a temporary checkout layout
  with an adjacent copy of the upstream compcert.ini and LCC pointing at
  this worktree's executable.

Next connect the width and alignment parameters to the actual C front-end
machine records and prove target-indexed memory and floating-point operations
agree with the deployed specialization.

## 2026-12-14 · Floating-point semantics

`LCC.Target.Float` implements the CompCert 3.17 Archi.v policies, including
signaling precedence for ARM and AArch64, PowerPC's FMA ordering and
signaling-preserving widening, x86's negative default, and canonical RISC-V
NaNs. `fp32` and `fp64` use the actual Flocq functions for arithmetic,
square root and FMA. Conversions use Bconv with target-specific handlers.

`choose_signaling` handles arbitrary quiet prefixes and arbitrary tails.
`arithmetic_agreement` and `conversion_agreement` prove for arbitrary
operands and targets that the results are identical or both NaNs.
`built_fp32` and `built_fp64` prove exact function equalities at the
existing x86-64 Linux specialization. These results concern executable Lean
floating operations. They do not prove the behavior of emitted instructions.

`lake build LCC.Target.Float`, `lake env lean tests/TargetFloat.lean` and
`lake build LCC` passed. The inspected proofs depend on at most propext,
Classical.choice and Quot.sound. Twelve bit-pattern checks cover signaling
and quiet values, invalid multiply, FMA ordering and precision conversion.
Next connect the target to C layout and memory operations.
