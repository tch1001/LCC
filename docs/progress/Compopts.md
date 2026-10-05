# Compopts

`LCC.Driver.Compopts` covers all ten extraction parameters from
`driver/Compopts.v`, in source order. The `CompilerOptions` typeclass replaces
extracted reads of mutable `Clflags` references while retaining the original
unit-taking query APIs.

`compilerOptions_query_spec` proves every query is exactly its corresponding
record field, and a focused executable guard exercises all ten fields with a
mixed configuration. There are no residual declarations in `Compopts.v`.

Verification:

- `lake env lean -DwarningAsError=true LCC/Driver/Compopts.lean`
- `lake build LCC.Driver.Compopts`
