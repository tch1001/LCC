# Responsefile

`LCC.Responsefile` ports `lib/Responsefile.mll`/`Responsefile.ml`.

## Covered surface

- GNU-style response-file lexing with whitespace, single/double quotes, and
  backslash escapes;
- recursive `@file` expansion with order preservation and cycle detection;
- explicit `IO` file access through `expandargv`, plus a typed `expandArgs`
  helper for pure result inspection;
- GNU and Diab argument quoting helpers.

`LCC.Commandline.parse_cmdline_expanded` now expands response files before
parsing the argv range, matching CompCert's command-line entry path. An
executable smoke test covers nested files, quoting round trips, cycle errors,
and expanded command-line parsing. These support modules remain outside
`LCC.lean` until driver integration is coordinated with the parallel wave.

The response-file implementation is now total as well. GNU scanning uses
explicit input-length fuel, and `@file` expansion is an iterative worklist:
each pending argument carries its current response-file ancestry, preserving
CompCert's branch-local cycle detection and left-to-right expansion order
without a fixed nesting limit. File errors and cycle errors remain reported
through the existing typed `Except` boundary.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Responsefile.lean
```
