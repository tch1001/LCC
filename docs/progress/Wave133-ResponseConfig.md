# Wave 133: response files and configuration

`LCC.Lib.Responsefile` now matches the local OCaml `Str` edge behavior for
response-file arguments containing a quoted newline: `@foo\nignored` expands
`foo`, because `.` stops and `$` matches before the newline.  A pure guard pins
both the quoted GNU token and the filename selected for nested expansion.
Diab quoting no longer treats form feed as a trigger; its trigger set now
matches `Responsefile.mll` exactly.

`LCC.Driver.Configuration` now follows the local Unix `Filename` behavior for
absolute paths, directory separators, `./` concatenation, and the literal
`exe_dir/../share` search path.  Configuration construction also validates
`stdlib_path` immediately after `has_standard_headers`, preserving the OCaml
top-level binding/error order.  Focused guards cover each corrected edge.

No public signatures or proof contracts changed.  Filesystem search still
uses metadata existence, corresponding to the source's `Sys.file_exists`, and
response-file cycle detection remains branch-local and path-string based.

Checks passed:

- `lake env lean -DwarningAsError=true LCC/Lib/Responsefile.lean`
- `lake env lean -DwarningAsError=true LCC/Driver/Configuration.lean`
- `lake build LCC.Lib.Responsefile` (2 jobs)
- `lake build LCC.Driver.Configuration` (3 jobs)
- `git diff --check` and the forbidden-construct scan on both owned modules

Per the Wave 133 scope, no full build or driver integration test was run.
