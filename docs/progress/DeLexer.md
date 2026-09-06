# `LCC/Cparser/DeLexer.lean`

Ports the pure terminal-to-C spelling table from `cparser/deLexer.ml`.
`tokenText` covers the keywords, identifiers, literals, operators, braces,
pragma, and EOF terminals emitted by CompCert's generated parser. `delex`
reconstructs the OCaml utility's space-separated output, rejects a sentence
ending in `PRE_NAME`, and reports unknown terminals through `Except`.

The original file is also a stdin script; stdin/stdout orchestration is left
to the eventual Lean driver. The module is standalone and has no interaction
with the active lexer, pre-parser, elaborator, or printer files.
