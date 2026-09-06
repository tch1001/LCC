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

`insert_type` uses a conservative bound derived from the generated structural
representation of the finite C type, covering nested parameter and attribute
walks without an arbitrary machine-sized constant. It reports malformed
lookup situations through `Option`; no proof escape is introduced.
`DebugInformationAdapter` connects this state to `Dwarfgen`.

Verification:

- strict warning-as-error compilation;
- standalone build and forbidden-proof scan;
- no edits to active frontend/backend files or `LCC.lean`.
