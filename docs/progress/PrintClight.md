# PrintClight port

`LCC.Cfrontend.PrintClight` ports `cfrontend/PrintClight.ml`.

Completed:

- Clight1/Clight2 temporary and parameter naming;
- Clight expression constants, operators, casts, fields, addresses, and
  precedence;
- assignments, calls, builtins, structured conditionals, while/for loops,
  switches, labels, and returns;
- function declarations/definitions, composite declarations, globals, and
  initialization data;
- pure `print_program`, `print_if`, and `print_if_2` APIs with explicit
  naming/literal configuration.

The OCaml formatter's break hints are represented by deterministic spaces;
the printer remains unverified glue, as in CompCert.

The expression and statement printers now use explicit structural fuel rather
than Lean's `partial` escape. Expression height bounds precedence-aware
recursive rendering, while mutually recursive statements and switch cases use
the corresponding syntax-tree height; the existing `renderExpr`, `print_stmt`,
and `printCases` APIs and output branches are preserved.
