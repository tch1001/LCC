# Wave 134 — diagnostic and dump printers

## Scope

- Owned modules: `LCC/Cfrontend/PrintClight.lean`,
  `LCC/Cfrontend/PrintCsyntax.lean`, and `LCC/Cparser/Cprint.lean`.
- Source oracles: upstream `cfrontend/PrintClight.ml`,
  `cfrontend/PrintCsyntax.ml`, and `cparser/Cprint.ml`.
- Added test: `tests/printer-smoke.sh`.

## Implemented

- Restored Clight forward declarations for internal functions.  This matches
  upstream `print_fundecl` and keeps dumps valid when a function is called
  before its definition.
- Made Clight string-literal globals remove one terminal NUL initializer,
  matching `PrintCsyntax.chop_last_nul`.  The former output turned the bytes
  `['A', 0]` into the three-byte source literal `"A\000"` for a two-byte
  array; it now emits `"A"`.
- Aligned Clight scalar and composite global initializers with the shared
  Csyntax printer.  Scalar singletons no longer receive unnecessary braces,
  ordinary aggregate elements retain upstream's trailing comma, and
  `Init_space` comments no longer create an invalid empty initializer between
  two commas.
- Exposed the existing `Format.%S`-compatible byte-string quoting helper from
  `PrintCsyntax` and reused it for Clight inline-assembly templates and
  clobbers.  Quotes, backslashes, controls, and non-ASCII UTF-8 bytes no
  longer leak into invalid C tokens.
- Prevented adjacent prefix operators from merging into another C token in
  all three printers.  For example, the AST for `- -x` now prints `- -x`
  instead of `--x`.  This deliberately improves on upstream, whose `- -x`
  parse dump currently changes the expression into pre-decrement.
- Preserved full wide-character values in `Cprint` hexadecimal escapes.
  Values above `0xff` no longer wrap modulo 256 (`0x20ac` now remains
  `\x20ac`).
- Escaped quotes and backslashes in `Cprint` line-directive filenames.
- Added in-module exact-output guards and a public-API smoke test.  The smoke
  test also sends the generated C through `cc -std=gnu11 -Wall -Wextra
  -Werror -fsyntax-only`.

## Validation

- `bash -n tests/printer-smoke.sh` — passed.
- `git diff --check -- LCC/Cfrontend/PrintClight.lean
  LCC/Cfrontend/PrintCsyntax.lean LCC/Cparser/Cprint.lean
  tests/printer-smoke.sh` — passed.
- A focused system-compiler probe accepted the corrected wide literal
  `L"" "\x20ac" ""` with the smoke test's warning and language flags.
- The first serialized module build reached a concurrent failure in
  `LCC/Lib/FSetAVLplus.lean`.  Before the parent coordination warning arrived,
  a temporary shared `FSetAVLplus.olean` was generated from `HEAD` to check the
  printer source slices; that snapshot check is not counted as live-tree
  validation.  A subsequent ordinary targeted Lake invocation rebuilt the
  then-current live `FSetAVLplus` and successfully built all three printer
  targets (55 jobs, with only pre-existing `FSetAVLplus` linter warnings),
  superseding the temporary object.
- The first full smoke invocation stopped after the successful target build
  because its generated Lean probe referred to `Ctypes.cc_default`; the
  declaration actually lives in namespace `LCC`.  The test now uses
  `cc_default` and preserves Lean's stdout diagnostics on failure instead of
  silently deleting them with the temporary C output.
- Final focused validation passed:

  ```sh
  bash -x tests/printer-smoke.sh
  ```

  This completed the serialized 55-job printer build, every generated Lean
  guard and exact-output check, and `cc -std=gnu11 -Wall -Wextra -Werror
  -fsyntax-only` over the generated C.

## Remaining formatting gaps

- OCaml `Format` soft breaks in expressions, argument lists, declarators,
  initializers, and extended assembly are still flattened to spaces.  Long
  output remains deterministic and parseable but does not reproduce the
  default formatter margin or width-dependent indentation.
- `PrintClight` and `PrintCsyntax` still flatten upstream's forced vertical
  statement/function/composite layout.  This is a readability/parity gap,
  not a C tokenization gap in the focused cases covered here.
- Upstream diagnostic pseudo-syntax such as `builtin name(...)` and
  `<unknown builtin>(...)` is retained; these forms are not intended to be
  round-tripped as ordinary C.

## Cache provenance handoff

The aggregate build exposed one stale-artifact issue caused by a direct Lean
validation command run before the parent coordination warning.  The command
wrote package outputs without Lake's package-qualified module root:

```sh
~/.elan/bin/lake env lean -DwarningAsError=true \
  LCC/Cparser/Cprint.lean \
  -o .lake/build/lib/lean/LCC/Cparser/Cprint.olean \
  -i .lake/build/lib/lean/LCC/Cparser/Cprint.ilean
```

Equivalent direct commands were run for `PrintCsyntax` and `PrintClight`, but
ordinary Lake builds subsequently regenerated both of those modules and their
C IR.  `Cprint` was skipped because its directly written `.olean` was newer:
the `.olean`/`.ilean` are timestamped 03:32, while `Cprint.c`, its object, hash,
trace, and setup files remain timestamped 03:27–03:28.  The C IR exports
`initialize_LCC_LCC_Cparser_Cprint`, while consumers built against the direct
`.olean` request `initialize_LCC_Cparser_Cprint` and unqualified declaration
symbols.

The parent should invalidate only the generated Cprint artifacts, then let
Lake rebuild Cprint and all affected reverse dependencies under the shared
lock.  No baseline object should be copied into the live build tree:

```sh
rm -f \
  .lake/build/lib/lean/LCC/Cparser/Cprint.olean \
  .lake/build/lib/lean/LCC/Cparser/Cprint.ilean \
  .lake/build/lib/lean/LCC/Cparser/Cprint.olean.hash \
  .lake/build/lib/lean/LCC/Cparser/Cprint.ilean.hash \
  .lake/build/lib/lean/LCC/Cparser/Cprint.trace \
  .lake/build/ir/LCC/Cparser/Cprint.c \
  .lake/build/ir/LCC/Cparser/Cprint.c.hash \
  .lake/build/ir/LCC/Cparser/Cprint.c.o.export \
  .lake/build/ir/LCC/Cparser/Cprint.c.o.export.hash \
  .lake/build/ir/LCC/Cparser/Cprint.c.o.export.trace \
  .lake/build/ir/LCC/Cparser/Cprint.setup.json
flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build LCC.Cparser.Cprint
```

The failed `CompilerTrace` guard should be updated to the intentional current
printer output:

```text
unsigned char const ordinary[2] = { 65, 0, };
unsigned char const stringlit[2] = "A";
```

This follows upstream `print_composite_init` (space after `{`, trailing comma)
and `string_of_init (chop_last_nul il)`; no printer rollback is needed.

Parent recovery observed at 03:38: ordinary Lake generation refreshed
`Cprint.olean`, `Cprint.ilean`, hashes, C IR, and trace together.  The inspected
`Runtime.c`, `C2C.c`, and `Elab.c` reverse consumers then consistently
requested `initialize_LCC_LCC_Cparser_Cprint`, matching the regenerated
`Cprint.c` export.  `CompilerTrace.lean` lines 398–399 were also updated to the
two intended strings above.  No worker-side artifact rewrite or rebuild was
performed for this observation.
