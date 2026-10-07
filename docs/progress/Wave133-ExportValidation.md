# Wave 133 — Export validation

Scope: `LCC/Export/ExportBase.lean`, `LCC/Export/ExportClight.lean`, and
`tests/export-smoke.sh`.  Runtime wiring was not modified.

## Serializer parity fixes

An upstream `clightgen` was built in `/tmp` from a copy of
`/home/degen2/lcc`, leaving the source-of-truth tree untouched.  A probe with
negative 32-bit and 64-bit initializers, a negative address offset, globals,
an internal call, and a generated temporary exposed three content differences:

- signed `Int.repr` and `Int64.repr` arguments lacked the parentheses required
  by upstream and by Coq parsing;
- `Ptrofs.repr` used the signed view of a pointer-sized bit vector instead of
  upstream's unsigned residue;
- `Init_addrof` printed its target as a raw positive instead of using the atom
  printer (for example `_values`).

`ExportBase` now emits upstream forms such as `(Int.repr (-1))`,
`(Int64.repr (-2))`, and `(Ptrofs.repr 18446744073709551612)`, and routes
`Init_addrof` identifiers through `ident`.  After applying exactly these fixes
to the previously generated Lean probe, its complete output is byte-equal to
upstream after removing whitespace; all remaining raw diff was pretty-printer
line wrapping and indentation.

API note: `ExportBase.initData` now takes `(atom : Ident → String)` before the
`InitData` value.  Its only repository caller was `printVariable`, which was
updated in the same file.

## Smoke coverage

`tests/export-smoke.sh` checks canonical and short identifier modes,
lexicographic source-identifier definitions, generated `_t'1` names, signed
integer syntax, unsigned pointer offsets, symbolic relocation targets, and the
final `Clight.program` envelope.  Setting `UPSTREAM_CLIGHTGEN` additionally
checks the key serialized fragments against an upstream executable.

The smoke test also performs a real Coq typecheck when Coq/Rocq and the local
CompCert `.vo` files are available.  The development checkout stores modules
under nested logical paths while installed generated files use the flat
`compcert` path, so the test creates temporary import-only adaptations of
`Ctypesdefs.v`, `Clightdefs.v`, and the generated prologue.  The generated
definitions and program body are unchanged.

The ambient shell did not expose `coqc` or `rocq`, but the default opam switch
provides Coq/Rocq 9.1.1.  The smoke's actual Coq typecheck passed with that
toolchain.  Before the signed-literal fix, the same check failed at
`Int.repr -1` because Coq parsed it as subtraction.

## Validation

- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Export.ExportBase`
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Export.ExportClight`
- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Export/ExportBase.lean`
- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Export/ExportClight.lean`
- `bash -n tests/export-smoke.sh`
- end-to-end smoke with upstream comparison and Coq typechecking passed using
  the current executable plus a temporary postprocessor containing exactly the
  final serializer changes; the parent-owned `clightgen` executable still
  needs relinking before the checked-in smoke runs directly against it.

No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or partial
definition was added.
