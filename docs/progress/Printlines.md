# Printlines port

`LCC.Printlines` ports `lib/Printlines.ml` as an explicit immutable file
buffer.

Completed:

- filesystem-backed `openfile` and explicit `close`;
- forward, backward, and absolute line positioning with failure when a line
  does not exist;
- copying inclusive source-line ranges with prefixes;
- CompCert's conversion of carriage return, vertical tab, and form feed to
  spaces, plus its final newline on EOF;
- pure `ofString` construction for tests and callers that already have file
  contents.

Lean returns the copied text and updated buffer from `copy`, replacing the
OCaml mutable channel cursor. This module remains independent of the active
assembly-printer integration.
