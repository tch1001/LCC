# Wave 132 — Lexer source positions

## Scope

Audited `LCC/Cparser/Lexer.lean` against `cparser/Lexer.mll`, focusing on
`Lexing.position`, the two-token diagnostic buffer, line-marker remapping, and
non-ASCII literals.

## Implemented

- Added `SourcePosition`, `TokenSpan`, and `LocatedPreToken`.  Offsets and
  columns are UTF-8 byte based, matching OCaml's `pos_cnum`/`pos_bol` rather
  than Lean character indices.
- Added `runLocated` and `runBytesLocated`.  Both preserve the existing token
  payloads, warnings, strict byte decoding, and public `run`/`runBytes` APIs;
  the new entry points pair every token, including EOF, with a half-open span.
- Kept logical filename/line remapping from `# n "file"` while retaining
  absolute offsets into the original preprocessed text.
- Preserved `Lexer.mll`'s `#pragma` span convention: the start is after the
  already-consumed `#`, and the end is after the directive newline.
- Added focused guards for a multibyte string literal, line-marker remapping,
  byte-input spans, and equality of the located token/warning projection with
  the legacy lexer on comments, directives, and a non-ASCII literal.

## Build-cost correction

An initial implementation enlarged the legacy `StateT` with byte positions
and updated it for every consumed character.  Because the module has many
compiled lexer guards, Lean duplicated that recursive state machinery during
elaboration/code generation: two processes grew to roughly 16–17 GB and ran
for more than ten minutes.  That implementation was fully removed.

The final implementation is a separate opt-in scanner wrapper that reuses the
existing rules and legacy state.  Warning-as-error full-file compilation
returned to about 3.6 seconds and 804 MB on this host.

## Integration and limitations

- `Cabs.loc` remains unchanged and line-only.  `Preparser`/`Parse` can consume
  `runLocated` later to populate `ErrorReports.Position` and the two-token
  span buffer; those modules are separately owned in this wave.
- Existing lexical failures still use `LexError` and therefore expose only
  filename/line (strict UTF-8 decode failures additionally retain their
  absolute byte offset in the message).  This slice does not change legacy
  diagnostic rendering.
- Span recovery computes offsets from source suffixes and is intentionally
  isolated from `run`; it does not increase the cost of callers that do not
  request locations.

## Verification

```text
lake env lean -DwarningAsError=true LCC/Cparser/Lexer.lean
flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cparser.Lexer
git diff --check -- LCC/Cparser/Lexer.lean docs/progress/Wave132-Lexer.md
```
