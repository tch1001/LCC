# Wave 132 — parser diagnostics

Final integration: the stable lexer and frontend dependencies are built.
`lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean` passes, and the
combined 2,119-job library/executable build includes this module.

## Scope

This wave continued the structured syntax diagnostics from checkpoint 129 in
`LCC/Cparser/Parse.lean`. The lexer, generated parser modules, root imports,
and existing progress files were left unchanged.

## Implemented

- Verified-parser failures now inspect the failing state's generated LR action
  row and report every terminal with an immediate shift or reduce action.
- Terminal classes are rendered with source-oriented spellings such as `int`,
  `;`, `identifier`, and `end of input`.
- The report describes these as immediate state actions, not as reconstructed
  stack expectations: `ParseResult.Fail_pr_full` still does not expose the
  semantic stack needed to follow reduction chains or substitute `$n` source
  fragments.
- Existing parser entry points and successful behavior are unchanged.

## Guards

Focused guards pin the initial state's positive `int`/EOF actions, rejected
`return` action, and the corresponding malformed token-stream report.

## Verification

Passed before a concurrent dependency rebuild invalidated cached artifacts:

```text
lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean
git diff --check -- LCC/Cparser/Parse.lean docs/progress/Wave132-ParserDiagnostics.md
```

The required serialized focused build was attempted once:

```text
flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cparser.Parse
```

It was blocked before reaching `Parse.lean` by concurrent, separately owned
failures in `Cprint.lean` and `Cutil.lean`, plus a heartbeat timeout rebuilding
`Lexer.lean`. Those files were not modified here. The wave-wide baseline root
build is also not a validation target because it currently fails in the
separately owned Elab totalization work.
