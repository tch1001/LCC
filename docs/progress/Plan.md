# `LCC/Driver/Plan.lean`

Adds the bounded IO boundary for the pure `CompilationPlan` schedule.

`PlanExecutor` is a typed callback record for preprocessing, C compilation,
interpretation, assembly, and linking. The executor resolves named artifacts,
allocates temporary paths using each artifact's retained `.i`/`.s`/`.o` suffix,
passes those resolved paths through callbacks, and removes temporary files
after success or failure. Stdout is accepted only as a preprocess destination;
it is rejected as a file input or as a later-phase output. Temporary artifacts
must be produced before use, and their stable identities prevent separate
sources from aliasing one another even when their allocation suffixes match.

The action-order predicate is kernel-reduced and covered by `#guard`
contracts for a complete compile/link chain, named external inputs, stdout
preprocessing, stdout misuse, temporary aliasing, and a two-source compile/link
ordering.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Driver/Plan.lean
lake build LCC.Driver.Plan
```
