# PrintAST

`LCC.Backend.PrintAST` ports the reusable helpers from `common/PrintAST.ml`:
type, extended-type, memory-chunk, and external-function names, plus recursive
builtin argument, argument-list, and result renderers.

The Lean port is pure: formatter output is returned as `String`, and atom and
value/register names are supplied through callbacks. Numeric and floating-point
rendering uses the existing pure `PrintAsmaux` helpers. External names and
debug atoms reproduce OCaml `%S` escaping byte-for-byte, including UTF-8 and
control bytes. Builtin pointer offsets follow the extracted printer's
`Ptrofs.int` through `camlint_of_coqint` path and therefore render the signed
low 32 bits. Focused guards cover escaping, atom propagation, integer widths,
nested builtin arguments/results, and pointer-offset truncation. The module
verifies with `lake env lean -DwarningAsError=true LCC/Backend/PrintAST.lean`.
