# C parser bridge

`LCC.Cparser.Parse` ports the file/text parsing bridge from
`cparser/Parse.ml` up to the Cabs AST boundary.

It now provides:

- translation-phase checks for backslash-newline and trigraph-backslash-
  newline sequences;
- `tokens_stream`, combining the existing lexer, typedef pre-parser, and
  adjacent string-literal merger;
- construction of the infinite EOF-terminated buffer expected by the
  kernel-checked Menhir interpreter;
- `parse_string`, `parse_file`, and `parse_preprocessed_text` entry points
  with explicit `Except`/`IO` effects.
- `transform_program`, including CompCert's implied `Unblock` rule, optional
  partial/full switch normalization, packed-struct and struct-passing passes,
  the always-on final renaming pass, and diagnostic checkpoints after each
  enabled pass.

The remaining `Parse.preprocessed_file` stage is Cabs elaboration and its
diagnostic/timing wrapper; it must wait for the active `Elab` integration.
The parser bridge still returns the verified parser's `List definition` Cabs
result, while `transform_program` independently exposes the later C-level
pipeline for callers that already have an elaborated `LCC.C.program`.
