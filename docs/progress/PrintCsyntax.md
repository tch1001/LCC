# PrintCsyntax port

`LCC.Cfrontend.PrintCsyntax` ports `cfrontend/PrintCsyntax.ml` as pure
string-producing glue.

Completed:

- C declarators, attributes, calling conventions, and composite declarations;
- C-like expression precedence and all Csyntax expression forms;
- typed values, pointer hooks, builtins, inline assembly, and expression
  lists;
- statements, loops, switch cases, labels, gotos, and function declarations;
- global definitions, initialization data, literal handling, and program
  printing with explicit atom/static/literal configuration.

Formatter break hints are rendered as deterministic spaces. The module is
unverified diagnostic glue, matching the status of the OCaml source.
