# Debug information collector

`LCC.Debug.DebugInformation` ports the stateful bookkeeping from
`debug/DebugInformation.ml`:

- compiler-unit type, definition, local-variable, scope, range, label, and
  section tables are persistent fields of `State`;
- mutable OCaml lookup tables are explicit association lists with source
  replacement/removal behavior;
- `Dependencies` makes the builtin typedef table and debug-name printer
  explicit;
- the complete state-passing `Implem` record and `default_debug` callbacks are
  available without process-global references.

`insert_type` uses a total fuel bound and reports malformed lookup situations
through `Option`; the existing C type input is finite and no proof escape is
introduced. `DebugInformationAdapter` connects this state to `Dwarfgen`.

Verification:

- strict warning-as-error compilation;
- standalone build and forbidden-proof scan;
- no edits to active frontend/backend files or `LCC.lean`.
