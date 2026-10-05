# PrintXTL port

`LCC.Backend.PrintXTL` ports `backend/PrintXTL.ml`, the diagnostic printer
used around register allocation.

Completed:

- typed pseudo-register and fixed-location rendering;
- optional allocation annotations and liveness-set output;
- all XTL instruction forms, including parallel moves, builtins, and jump
  tables;
- CompCert-compatible descending CFG block order and successor elision;
- a pure string-producing `print_function` API, with no mutable formatter
  state or filesystem effects.

`print_function` also accepts an explicit atom resolver (defaulting to the
existing `$<id>` rendering) and threads it through operations, addressing,
calls, externals, and builtin/debug symbols, matching `Camlcoq.extern_atom`.

The module is intentionally unverified glue, as in CompCert, and builds
independently of the in-flight register allocator and C-parser files.
