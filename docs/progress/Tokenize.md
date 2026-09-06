# Tokenize

`LCC.Tokenize` ports `lib/Tokenize.ml`, the configuration-string lexer used
by the driver configuration reader.

It preserves CompCert's token classes: ASCII identifier sequences with
embedded `-`/`.`, single-character punctuation, whitespace separation, and
single- or double-quoted strings. Double-quoted escapes for tab, newline,
carriage return, backslash, and quote are decoded; unterminated quotes are
tolerated at end of input as in the generated OCaml lexer.

The implementation is pure and standalone, with no mutable lexer buffer.
