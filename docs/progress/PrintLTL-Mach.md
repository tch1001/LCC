# PrintAST, PrintLTL, and PrintMach ports

This slice adds the reusable backend printer helpers and the LTL/Mach dump
printers:

- `LCC.Backend.PrintAST` ports the common names for types, chunks, external
  functions, builtins, and fixed-width decimal padding;
- `LCC.Backend.PrintLTL` ports `backend/PrintLTL.ml`, including locations,
  stack slots, CFG blocks, branches, and jump tables;
- `LCC.Backend.PrintMach` ports `backend/PrintMach.ml`, including stack/
  parameter accesses, labels, calls, builtins, and jump tables.

All printers are pure string-producing glue; their `print_if` functions
return an optional `(filename, contents)` pair so the future driver owns
filesystem effects. No proof escape or untrusted declaration is introduced.
