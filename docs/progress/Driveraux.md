# Driveraux

`LCC.Driveraux` ports `driver/Driveraux.ml`, the unverified driver support
layer used for external tools and intermediate files.

## Covered surface

- external command invocation with inherited streams or captured stdout;
- verbose command logging and GNU/Diab response-file fallback;
- safe temporary-file creation/removal and input-file existence checks;
- source-derived output names and explicit `-o` handling;
- deferred linker actions with source-order preservation;
- `explode_comma_option`, matching OCaml `Str.split` by dropping the option
  prefix, omitting leading/trailing empty fields, and retaining internal ones.
- response-file writing now uses the CompCert GNU and Diab quoting rules
  independently, rather than applying one common double-quoted format.

Lean makes process effects explicit through `IO`; the response-file mode and
the former mutable action list are represented by `Config` and `ActionState`.
The x86/Linux default leaves response files disabled, matching the current
target configuration.

The module remains outside `LCC.lean` until the driver integration wave is
coordinated with the parallel frontend/backend agents.

The comma-option splitter is now total as well: its character-list traversal
is an ordinary structural definition, with the existing prefix-dropping and
empty-field behavior unchanged.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Driver/Driveraux.lean
```
