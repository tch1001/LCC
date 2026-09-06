# Readconfig

`LCC.Readconfig` ports `lib/Readconfig.mll`.

The port preserves the configuration-file grammar: comments, identifier keys,
whitespace-separated values, line continuations, adjacent quoted/unquoted
fragments, single-quote literal text, double-quote shell escapes, and
line-numbered diagnostics for malformed lines, unterminated quotes, and a
lone terminal backslash. Duplicate keys use the latest binding, matching
OCaml `Hashtbl.add` plus `find_opt`.

OCaml's mutable process-wide table is an explicit `Table`; `parse` is pure and
`read_config_file` adds the filesystem boundary through `IO`. The module is
ready for the subsequent `Configuration` driver integration and remains
outside `LCC.lean` for now.

The parser is now total. Value scanning consumes explicit fuel bounded by the
remaining value text, and comment/line/binding recursion consumes fuel bounded
by the original file contents. The existing public APIs and all source-shaped
diagnostics are preserved; the fuel-exhaustion diagnostic is only a defensive
fallback for unreachable malformed direct-worker calls.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Readconfig.lean
```
