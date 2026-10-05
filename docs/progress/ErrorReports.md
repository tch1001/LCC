# `LCC/Cparser/ErrorReports.lean`

Ports the diagnostic layer from `cparser/ErrorReports.ml` as pure Lean glue.
It includes the sliding `Zero`/`One`/`Two` token buffer, explicit lexer
positions and parser stack spans, source extraction, whitespace compression,
sanitization, middle shortening, `$n` stack-fragment substitution, generated
state-message lookup, and the final `file:line:column` report format.

Positions and extraction use UTF-8 byte offsets, matching OCaml
`Lexing.position`. Sanitization is likewise byte-oriented: every byte outside
printable ASCII becomes `.`, while invalid or split-code-point spans retain
the source reporter's non-fatal `???` fallback.

The verified LR interpreter in this repository exposes a proof-oriented parse
result rather than Menhir's OCaml checkpoint type. Therefore the module
defines a small `Checkpoint` containing exactly the state number and source
spans needed by the OCaml reporter. The future driver can populate it from its
pre-parser state without modifying the verified parser.
