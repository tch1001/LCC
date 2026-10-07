# Wave 134 — Coq export parity

Scope: `LCC/Export/ExportDriver.lean` and `tests/export-smoke.sh`.

## Runtime fix

`ExportDriver.renderProgram` now passes the atom-state-derived first unused
identifier to `ExportClight.printProgram`.  The CLI runtime already supplied
this value, but the pure driver entry point did not, so generated Clight
temporaries were serialized as raw positive numbers instead of upstream-style
`_t'1` names.  A focused guard covers both the temporary definition and its
use in `fn_temps`.

## Coq export regression

The export smoke probe now exercises:

- Clight and Csyntax output;
- canonical and short identifier modes for each AST mode;
- negative 32-bit and 64-bit integers;
- positive and negative pointer relocations and symbolic relocation targets;
- positive and negative single- and double-precision floating initializers;
- struct and union composites, signed and unsigned bitfields, nested volatile
  qualification, and an aligned composite;
- generated Clight temporary names and both program envelopes.

All four generated modules are adapted only at their import prologues for the
development checkout's nested CompCert logical paths, then compiled by real
Coq/Rocq.  When `UPSTREAM_CLIGHTGEN` is set, the same four variants are also
generated upstream and checked for the representative serialized fragments.

## Validation

Passed:

- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build
  LCC.Export.ExportDriver`
- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Export/ExportDriver.lean`
- `bash -n tests/export-smoke.sh`
- `bash tests/export-smoke.sh`
  (`export smoke checks passed (four Coq typechecks passed)`)
- `UPSTREAM_CLIGHTGEN=/tmp/lcc-upstream-export-wave133/clightgen
  UPSTREAM_COMPCERT_CONFIG=/tmp/lcc-upstream-export-wave133/compcert.ini
  bash tests/export-smoke.sh`
  (upstream fragment parity and four Coq typechecks passed)

An earlier broader locked build was attempted with
`flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build
LCC.Export.ExportDriver LCC.Export.Runtime clightgen`, but concurrent changes
forced unrelated foundational rebuilds that failed in `LCC.Lib.FSetAVLplus`
and `LCC.Cparser.Lexer`.  Neither failing file is in this topic's scope.  The
later focused locked build of the changed export module passed after those
concurrent edits settled.

No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or partial
definition was added.  No production-readiness claim is made from this smoke
coverage.
