# PrintAST

`LCC.Backend.PrintAST` ports the reusable helpers from `common/PrintAST.ml`:
type, extended-type, memory-chunk, and external-function names, plus recursive
builtin argument, argument-list, and result renderers.

The Lean port is pure: formatter output is returned as `String`, and atom and
value/register names are supplied through callbacks. Numeric and floating-point
rendering uses the existing pure `PrintAsmaux` helpers. The module verifies with
`lake env lean -DwarningAsError=true LCC/Backend/PrintAST.lean`.
