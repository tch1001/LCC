# Wave 133 — PrintClight

Final parent integration: Pipeline now supplies the C2C-backed per-global literal lookup; the full library/executable build passes.

## Scope

Owned files: `LCC/Cfrontend/PrintClight.lean` and
`LCC/Driver/CompilerTrace.lean`.

## Implemented

- Replaced the unit-wide Clight literal mode with an `Ident`-indexed lookup in
  both `PrintClight.PrintConfig` and `CompilerTrace.RenderConfig`.
- Kept conservative backwards-compatible defaults: an omitted lookup classifies
  every global as `No_literal`.
- `PrintClight.printGlobvar` now queries the literal kind for the current global
  identifier, matching the source printer's `C2C.atom_literal id` behavior.
- Added focused guards proving that one ordinary byte-array global remains a
  composite initializer while another global in the same configuration prints
  as a quoted string.  A trace-level guard checks that `renderEvent` forwards
  the per-global lookup unchanged.
- Pass sequencing and all compiler projection proofs are unchanged.

## Parent integration API

`CompilerTrace.RenderConfig.clightLiteral` now has type
`Ident → PrintCsyntax.LiteralKind`.  The pipeline should supply the C2C table
lookup, preserving the source rule that only `String_literal` selects quoted
printing and that `Wide_string_literal` remains a composite initializer:

```lean
clightLiteral := fun id =>
  match Cfrontend.C2C.atom_literal declAtom id with
  | .String_literal => .String_literal
  | _ => .No_literal
```

The previous scalar assignment `clightLiteral := .No_literal` no longer
typechecks; omitting the field retains that behavior through the default.

## Validation

- `lake env lean -DwarningAsError=true LCC/Cfrontend/PrintClight.lean` passes.
- `lake env lean -DwarningAsError=true LCC/Driver/CompilerTrace.lean` passes.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cfrontend.PrintClight`
  passes all 54 focused jobs.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Driver.CompilerTrace`
  passes all 157 focused jobs.

## Remaining boundary

The concurrently owned pipeline still needs the C2C-backed function above.
No pipeline file was edited in this task.
