# PrintCminor port

`LCC.Backend.PrintCminor` ports `backend/PrintCminor.ml`.

Completed:

- C-like expression precedence and associativity for every Cminor unary and
  binary operator;
- constants, loads, address expressions, signatures, and identifier quoting;
- structured statements, calls, builtins, switches, loops, blocks, labels,
  and returns;
- internal and external functions, global variables, initialization data,
  and program-level main selection;
- pure string-producing `print_program`/`print_if` APIs.

The expression printer is structurally terminating: its recursive precedence
walk is driven by a kernel-checked fuel bound computed from the input
expression's tree height, with the public `print_expr` API unchanged.

The formatter's line-breaking hints are represented by deterministic spaces;
the module remains unverified diagnostic glue, as in CompCert.
