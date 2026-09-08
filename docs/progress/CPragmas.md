# CPragmas port

`LCC.Cfrontend.CPragmas` ports `cfrontend/CPragmas.ml` as a pure state
transformer.

Completed:

- `section` pragmas, including optional initialization/uninitialized names,
  writable/executable flags, and near/far/default access modes;
- `use_section` pragmas, including comma/semicolon separators, C identifier
  validation, atom interning, unknown-section diagnostics, and empty-list
  warnings;
- `reserve_register` pragmas with register-name lookup and callee-save
  validation;
- explicit reset and diagnostic ordering.

The adapter state contains `Sections.State`, `Atoms.Table`, reserved machine
registers, and retained diagnostics. `LCC.Cfrontend.C2C` imports this module
and lifts the pure hook into its `PragmaHook` monad as
`C2C.process_pragma`, which projects `C2C.State` onto `CPragmas.State` and
replays the retained messages as `Diagnostics` errors and warnings at the
current location.
