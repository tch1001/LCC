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
registers, and retained diagnostics. The parallel `C2C` file is not imported
because it is still under construction; once it is buildable, this pure hook
can be lifted directly into its `PragmaHook` monad.
