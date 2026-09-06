# `LCC/Cparser/DeLexer.lean` runtime slice

This slice completes the bounded runtime behavior of CompCert's
`cparser/deLexer.ml` utility.  The existing pure `delex` mapping remains the
source of truth for terminal spelling and diagnostics.

- `withoutLineEnding` removes the one newline included by Lean's stream
  `getLine`, matching OCaml `input_line`.
- `delexLine` is a pure one-line adapter. It treats the stream's empty-string
  EOF marker as an error while preserving a real blank line (`"\n"`) as a
  valid empty sentence.
- `run` reads one line from standard input, writes the decoded text and one
  newline to standard output, and turns EOF/decoder failures into
  `IO.userError` values.

The implementation is total and uses no `unsafe`, `partial`, `sorry`, or
axioms. Focused `#guard` checks cover normal output, blank input, and EOF.
