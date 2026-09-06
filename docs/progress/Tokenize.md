# Tokenize

`LCC.Tokenize` ports `lib/Tokenize.ml`, the configuration-string lexer used
by the driver configuration reader.

It preserves CompCert's token classes: ASCII identifier sequences with
embedded `-`/`.`, single-character punctuation, whitespace separation, and
single- or double-quoted strings. Double-quoted escapes for tab, newline,
carriage return, backslash, and quote are decoded; unterminated quotes are
tolerated at end of input as in the generated OCaml lexer.

The implementation is pure and standalone, with no mutable lexer buffer.

The scanner is now total: the structural list walks remain ordinary `def`s,
while the double-quote escape path and top-level suffix walk use explicit
fuel.  The fuel-exhaustion behavior is unreachable from the public
length-derived entry point and provides a deterministic fallback for malformed
direct worker calls.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Tokenize.lean
```
