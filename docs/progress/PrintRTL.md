# PrintRTL port

`LCC.Backend.PrintRTL` ports `backend/PrintRTL.ml` and the small
`PrintAST` helper subset it consumes (`name_of_chunk`, `name_of_external`,
and builtin argument/result renderers).

Completed:

- RTL register, register-list, register-or-symbol and successor rendering;
- all RTL instruction forms, including builtins and jump tables;
- function/program traversal over `PTree.elements`, matching CompCert's
  reverse CFG dump order;
- pure `print_if`, returning `(filename, contents)` instead of writing an
  OCaml output channel.

The printer is intentionally unverified glue, as in CompCert. It has no
untrusted declarations or proof escapes and builds independently of the in-flight C parser
foundation files.
