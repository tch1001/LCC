# Wave 132 — PrintCsyntax

Scope: `LCC/Cfrontend/PrintCsyntax.lean`, compared directly with
`cfrontend/PrintCsyntax.ml` from `/home/degen2/lcc`.

## Completed

- Preserved the pre-existing dirty `printGlobdecl` change that emits
  `static`/`extern` forward declarations for global variables.
- Reproduced OCaml `Format` `%S` escaping for annotation text, inline assembly
  text, debug names, and clobber names.  Escaping operates on UTF-8 bytes and
  covers quotes, backslashes, newline, tab, carriage return, backspace, and
  decimal escapes for other non-printable bytes.  Global string-literal
  payloads retain their separate already-C-escaped quoting path.
- Made composite initializers follow `print_composite_init`: every ordinary
  initializer has a trailing comma, while `Init_space` emits only its comment
  and following break.  This avoids the invalid `{ ..., /* skip n */, ... }`
  form produced by the former unconditional intercalation.
- Made `name_function_parameters` print a function definition's parameters
  even when `cc_unproto` is true, matching the OCaml helper.  The declarator
  printer still uses `cc_unproto` for function *types*, as the source does.
- Added focused guards for escaped `%S` text, mixed `Init_space` composite
  initialization, and an unprototyped function definition with a named
  parameter.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Cfrontend/PrintCsyntax.lean`
  — passed.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cfrontend.PrintCsyntax`
  — passed, 52 jobs.
- `git diff --check -- LCC/Cfrontend/PrintCsyntax.lean` — passed.
- OCaml 4.07.1 `Printf.sprintf "%S"` on the guard's quote/backslash/control
  sample produced exactly `"line\n\"quoted\"\\tail\001"`.
- The system C compiler accepted the representative corrected initializer
  `int a[3] = { 1, /* skip 3 */ 2, };` with `-fsyntax-only`.
- No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or
  `partial` definition was added.

## Remaining limitations

- The deterministic string printer still flattens OCaml `Format` boxes into
  spaces instead of reproducing width-sensitive line wrapping and indentation.
- The per-compilation-unit `atom_is_static` / `atom_literal` wiring lives in
  the concurrently edited `LCC/Driver/Pipeline.lean`; this task did not edit or
  validate that integration path because it is outside the assigned scope and
  the shared root build currently has an unrelated pre-existing Elab failure.
- No `C2C` source was edited.
