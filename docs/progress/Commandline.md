# Commandline

`LCC.Lib.Commandline` ports `lib/Commandline.ml`, retaining the precedence
and error behavior needed by the CompCert driver and diagnostics.

## Covered surface

- exact, strict prefix, strict suffix, and source-shaped `_Regexp` patterns;
- the `Str` regexp forms used by CompCert: anchors, character classes,
  wildcards, escaped literals, repetition, escaped groups, and alternation;
- `Set`, `Unset`, `Self`, `String`, `Integer`, `Ignore`, and `Unit` actions;
- exact-pattern precedence, state-threaded argument parsing, inclusive
  `parse_array` bounds, argv-style `parse_cmdline`, and structured errors;
- `longopt` and `longopt_int`, including invalid-integer diagnostics.

OCaml's mutable refs and exception-based callbacks become explicit caller
state and `Except CmdError`. A standalone executable smoke test covers mixed
flags, regex matching, grouped alternatives, strict unknown-argument
handling, and invalid integer arguments. The module remains outside
`LCC.lean` until the driver integration wave is coordinated.

The finite regexp parser and matcher are now total. Regex parsing consumes
fuel derived from the pattern text, and AST/input backtracking consumes a
pattern-and-input-derived bound while retaining the source-shaped successful
match paths. Character classes support inclusive ranges such as `[0-9]` and
`[a-zA-Z]`, plus negated classes such as `[^0-9]`, matching the `Str` forms
used by the driver. Argument parsing and the action algebra remain unchanged.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Lib/Commandline.lean
```
