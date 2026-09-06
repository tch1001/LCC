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

The remaining `Parse.preprocessed_file` stages—Cabs elaboration and the
optional Unblock/SwitchNorm/PackedStructs/StructPassing/Rename pipeline—must
wait for the active `Elab`/`C2C` integration. This module therefore returns
the verified parser's `List definition` Cabs result rather than claiming the
later C-level `program` result.
