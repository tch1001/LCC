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

## Candidate 2 production option-parity audit (read-only)

This audit exercised `/tmp/lcc-wave134/candidate2/clightgen` directly while
the parent candidate validation was running.  The audited executable had
SHA-256
`3b4f219afd0c0684f1e4a5a8db8c7b7d3f164c11b70a0f73fe7fae2653a3205d`.
Commands used `/home/degen2/lcc/compcert.ini` unless the command was
specifically testing configuration lookup.  Reproduction inputs, stdout,
stderr, generated `.v` files, dependency files, dumps, and Coq-compiled
copies are retained under `/tmp/lcc-wave134/export-option-audit`.

No Lean source was changed and no Lake build was started for this audit.

### Accepted-option trace

The complete accepted parser surface was traced from `ClightgenMain.lean`,
`LCC/Export/ExportDriver.lean`, `LCC/Driver/CommonOptions.lean`, and
`LCC/Driver/Frontend.lean` into `LCC/Export/Runtime.lean` and exercised by
representative candidate invocations:

- `-version` and `--version` print the version and exit successfully;
  `-help` and `--help` print usage and exit successfully.  These options have
  CompCert's immediate-exit semantics, so a later bad option is not parsed:
  `--version -unknown` and `--help -unknown` both returned 0.
- `-conf ARG` and `-target ARG` participate in configuration-file discovery
  before normal option parsing, after which their arguments are intentionally
  ignored by the parser.  An explicit valid `-conf
  /home/degen2/lcc/compcert.ini` compiled successfully.  Missing `-conf` and
  missing `-target` selections both returned 2 with `cannot find compcert.ini
  configuration file`.  `-stdlib ARG` updates the CompCert include root;
  `-v` prints the external preprocessor command; `-timings` prints parsing,
  elaboration, emulation, and CompCert-C-generation timings.
- `-std=c99`, `-std=c11`, and `-std=c18` select diagnostics behavior and are
  forwarded to the GNU preprocessor.  A C11 `_Alignas` fixture reached export
  in short-identifier mode.  Standards are ASCII-case-normalized.  Other
  values are rejected; `-std=c17` returned 2 with `wrong -std option`.
- `-flongdouble`, `-fstruct-passing`, `-fvararg-calls`,
  `-funprototyped`, `-funstructured-switch`, `-fpacked-structs`, and
  `-finline-asm`, plus every corresponding `-fno-...` spelling, update the
  front-end feature gates consumed by C2C.  `-fall` enables all seven and
  `-fnone` disables all seven.  Positive and negative probes confirmed the
  gates for long double, struct passing, vararg calls, old-style calls,
  non-structured switches, packed structs, and inline assembly.
- `-fbitfields` is an intentional compatibility no-op because bitfields are
  native: its result was byte-identical to the unflagged bitfield export.
  There is no accepted `-fno-bitfields`; it returned 2 as an unknown option.
- `-I ARG`, `-IARG`, `-D ARG`, `-DARG`, `-U ARG`, `-UARG`, `-Wp,...`,
  `-Xpreprocessor ARG`, and `-include ARG` are forwarded to preprocessing.
  Exact and attached include paths, a forced include, macro definition,
  macro undefinition, comma-expanded `-Wp`, and `-Xpreprocessor` were all
  observed in compiled results.
- On the GNU-toolchain configuration, `-M`, `-MM`, `-MF`, `-MG`, `-MP`,
  `-MT`, `-MQ`, `-MD`, `-MMD`, `-nostdinc`, `-imacros`, `-idirafter`,
  `-isystem`, `-iquote`, `-P`, `-C`, `-CC`, and
  `-finput-charset=...` are also forwarded.  Dependency stdout, explicit
  dependency files/targets, `.d` side effects, all four include-search forms,
  comment-preserving preprocessing, line-marker suppression, and UTF-8 input
  selection were exercised.  `-nostdinc` correctly made `<stdio.h>`
  unavailable.
- `-Wfatal-errors`, `-Werror`, `-Wall`, `-w`,
  `-fdiagnostics-show-option`, `-fno-diagnostics-show-option`,
  `-fmax-errors=...`, `-fdiagnostics-format=...`, `-Werror=...`,
  `-Wno-error=...`, `-Wno-...`, and other `-W...` spellings are routed to
  the diagnostics state.  Unknown ordinary `-W...` options emit the expected
  ignored-option warning.  The diagnostics caveats below are exceptions.
- `-clight` selects the default Clight path; `-csyntax` selects the Csyntax
  serializer.  `-canonical-idents` selects the default canonical atom replay;
  `-short-idents` selects process-local compact identifiers.  Explicit
  `-clight` and explicit `-canonical-idents` were each byte-identical to the
  default on a simple pointer fixture.
- `-normalize` runs `SimplExpr`, `SimplLocals`, then `Clightnorm` only on the
  Clight path.  The normalized Clight module records `normalized := true`,
  differs from the unnormalized output, and names the introduced temporary
  consistently in its definition and `fn_temps`: canonical mode emitted
  `_t'1 := 128%positive`, while short mode emitted `_t'1 := 66%positive` for
  the audited fixture.  Csyntax does not have a normalization transform.
- `-o ARG` and attached `-oARG` select the final output.  One `-o` with
  multiple inputs is rejected as ambiguous.  Response files (`@file`) are
  expanded before configuration and option parsing and successfully selected
  mode, naming, and output in the audit.
- `-dprepro`, `-dparse`, `-dc`, and `-dclight` write the preprocessed,
  parsed-C, CompCert-C, and Clight-C dumps respectively; `-dall` enables all
  four.  Clight `-dall` produced `.i`, `.parsed.c`, `.compcert.c`, and
  `.light.c`; Csyntax `-dall` produced the first three but no `.light.c`.
  Dump destinations follow CompCert's basename-in-current-directory rule.
- `.c`, `.i`, and `.p` are the only accepted input suffixes.  `.c` enters the
  external preprocessor.  `.i` and `.p` enter parsing as already-preprocessed
  C.  `-E` on `.c` emits preprocessing output; dependency-producing `-M` and
  `-MM` also imply `-E`.

### Canonical-mode blocker

Canonical atom discovery/replay is currently a production blocker because it
is the default naming mode.  Representative programs pass front-end feature
checks and export in `-short-idents` mode, but the same programs abort before
either serializer in canonical mode.  The candidate returned 2 with
`canonical atom discovery/replay mismatch` for all of these:

```text
cd /home/degen2/lcc/lean-c-compiler
export COMPCERT_CONFIG=/home/degen2/lcc/compcert.ini
/tmp/lcc-wave134/candidate2/clightgen -fstruct-passing -o /tmp/struct.v tests/c/77_struct_roundtrip.c
/tmp/lcc-wave134/candidate2/clightgen -csyntax -fstruct-passing -o /tmp/struct-csyntax.v tests/c/77_struct_roundtrip.c
/tmp/lcc-wave134/candidate2/clightgen -fpacked-structs -o /tmp/packed.v tests/c/66_layout_bounds.c
/tmp/lcc-wave134/candidate2/clightgen -funstructured-switch -o /tmp/switch.v tests/c/58_switch.c
/tmp/lcc-wave134/candidate2/clightgen -o /tmp/knr.v tests/c/64_knr.c
/tmp/lcc-wave134/candidate2/clightgen -o /tmp/printf.v tests/c/15_printf.c
/tmp/lcc-wave134/candidate2/clightgen -std=c11 -o /tmp/alignas.v tests/c/72_c11_alignas.c
/tmp/lcc-wave134/candidate2/clightgen -std=c11 -DWAVE_LEVEL=4 -DWAVE_NAME=sol -o /tmp/macro.v tests/c/84_preprocessor_conditionals.c
```

Adding `-short-idents` made each case succeed; struct, packed, switch, and
old-style-call probes also succeeded in both Clight and Csyntax short-ID
modes.  The same canonical error in both export modes locates the observed
failure before serialization, in the discovery/replay check.  Simple pointer,
forced-header, long-double, and inline-assembly fixtures can pass canonical
mode, so the failure is input dependent rather than an unconditional mode
failure.

The feature flags themselves do work before this blocker: without
`-fstruct-passing`, `-fpacked-structs`, or `-funstructured-switch`, the
corresponding fixture reports the expected unsupported-feature error;
enabling the flag advances it to canonical replay (or successful short-ID
export).  `-fno-vararg-calls` and `-fno-unprototyped` similarly reject their
fixtures, while their default-enabled short-ID forms succeed.  `-fall`
reaches the same canonical mismatch on the struct fixture and succeeds with
`-short-idents`; `-fnone` rejects the vararg fixture.

### Silent or mode-specific no-ops

- `-normalize` with `-csyntax` returns success but is byte-identical to plain
  Csyntax output.  The option is accepted globally but has behavior only in
  Clight mode.
- `-dclight` with `-csyntax` returns success and creates no `.light.c` dump.
  Consequently Csyntax `-dall` silently omits the requested Clight dump.
- `-E` on `.i` or `.p` returns success but does not preprocess to stdout; it
  proceeds to normal `.v` compilation.  `-dprepro` on those suffixes likewise
  creates no preprocessed dump because the inputs bypass preprocessing.
- `-fdiagnostics-color` and `-fno-diagnostics-color` are accepted but do not
  update diagnostics state.  They are compatibility no-ops.
- Invalid values such as `-fmax-errors=bogus` and
  `-fdiagnostics-format=bogus` are accepted with status 0 and no diagnostic.
  `-Werror=not-a-real-warning` is also silently accepted, unlike an unknown
  ordinary `-Wnot-a-real-warning`, which emits an ignored-option warning.
- `-fbitfields` is the documented intentional no-op described above.

### Generated-Coq validity

The exact candidate passed the repository export smoke test:

```text
CLIGHTGEN=/tmp/lcc-wave134/candidate2/clightgen \
COMPCERT_ROOT=/home/degen2/lcc \
COMPCERT_CONFIG=/home/degen2/lcc/compcert.ini \
bash tests/export-smoke.sh
```

Result: `export smoke checks passed (four Coq typechecks passed)`.  This is a
real `coqc`/Rocq check of Clight and Csyntax in canonical and short-ID modes,
covering signed pointer/global relocations, struct and union composites,
bitfields, nested `volatile` qualification, alignment, positive and negative
single/double initializers, and normalized Clight temporary names.

To validate the option-specific successful paths independently of the
default-mode blocker, 13 additional generated short-ID modules were adapted
only at their import prologues and compiled with `coqc`: Clight exports for
inline assembly, forced-header inclusion, long double, preprocessor macros,
packed structs, C11 alignment, struct passing, non-structured switch, and
old-style calls; and Csyntax exports for packed structs, struct passing,
non-structured switch, and old-style calls.  All 13 compiled successfully.

These checks establish serializer validity for the generated modules that
the candidate actually emits.  They do not support a production-readiness
claim: the default canonical mode still rejects the representative programs
listed above before a `.v` file can be generated.

## Canonical replay root-cause fix

### Before

Candidate 2
(`3b4f219afd0c0684f1e4a5a8db8c7b7d3f164c11b70a0f73fe7fae2653a3205d`)
failed the default canonical mode before serialization for the representative
struct-passing, `printf`, K&R, and preprocessor-macro fixtures recorded above.
The same sources exported with `-short-idents`, and both Clight and Csyntax
reported the same `canonical atom discovery/replay mismatch`.

A scratch comparison of discovery and replay tables identified the exact
cause.  Discovery allocated unit-local names `__stringlit_1` through
`__stringlit_N`.  The old canonical replay preloaded those names into the
atom table but cleared C2C's string-literal cache.  Consequently
`gensym_string_literal` correctly treated the preloaded names as occupied and
allocated different names: `__stringlit_2` for the struct fixture,
`__stringlit_5` through `__stringlit_8` for `printf`, `__stringlit_11`
through `__stringlit_20` for K&R, and `__stringlit_3` and
`__stringlit_4` for the macro fixture.  Those replay-only names then used the
sequential fallback, and the strict canonical validation correctly rejected
the mixed table.  The investigation artifacts are under
`/tmp/lcc-wave134/canonical-root`.

### Fix

- `C2C.convertProgram` now delegates to a single private conversion core
  after performing its unchanged per-unit reset of `stringNum`, `decl_atom`,
  `stringTable`, and `wstringTable`.
- `C2C.convertProgramWithLiteralCache` is a bounded export-replay entry point
  using the same conversion core and the same diagnostics and pragma reset,
  but retaining a caller-supplied unit-local literal cache.  This avoids
  duplicating C2C's conversion pipeline and preserves normal driver reset
  semantics.
- Canonical export replay converts the discovered narrow/wide literal-cache
  identifiers and literal-only `decl_atom` metadata to canonical identifiers,
  then reuses them.  C2C therefore sees cache hits for the same literals and
  never reruns fresh-name selection against its own preloaded names.
- Process-wide canonical atoms are compacted only for the discovery pass so
  source-name occupancy remains visible without collisions between huge
  canonical positives and discovery's sequential fallback.  Replay still
  accumulates the real canonical table across multiple inputs.
- `allAtomsCanonical` remains unchanged and is still checked after replay.
  Any undiscovered replay allocation still receives a sequential identifier
  and fails validation; the fix does not suppress or bypass the check.
- Both untimed and timed export front ends now carry
  `ElabState.attributeRegistry` into discovery and replay C2C states, matching
  the current `FrontendHook` handoff.  A focused guard checks that a custom
  attribute classification survives canonical replay-state construction.

### Diagnostics parity

Clightgen now uses the same bounded parsers as the main driver for
`-fmax-errors=...`, `-fdiagnostics-format=...`, and `-Werror=...`.
Non-numeric maximum-error values, unknown formats, and valid-format prefixes
with trailing junk are rejected exactly as by `Driver`; negative limits map
to the documented unlimited value.

Clightgen initializes diagnostics color directly from stderr TTY status and
`TERM`, without importing `Pipeline`.  `-fdiagnostics-color` does not force
ANSI output onto a redirected stream, `-fno-diagnostics-color` clears TTY
auto-detection, and front-end messages use the diagnostics worker's terminal
renderer.

### Regressions and validation

`tests/export-smoke.sh` now exports all four former failures in default
canonical mode through both Clight and Csyntax and compiles all eight modules
with real Coq/Rocq.  Together with the existing canonical/short and
Clight/Csyntax matrix, the script performs twelve generated-module Coq
typechecks.  It also checks strict diagnostic-option rejection and verifies
that two source files compiled in one clightgen process receive
`__stringlit_1` then `__stringlit_2`, preserving process-wide freshness.

Passed:

- `bash -n tests/export-smoke.sh`
- `git diff --check -- LCC/Cfrontend/C2C.lean
  LCC/Export/ExportDriver.lean LCC/Export/Runtime.lean ClightgenMain.lean
  tests/export-smoke.sh`
- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build
  LCC.Cfrontend.C2C LCC.Export.ExportDriver LCC.Export.Runtime clightgen`
- `COMPCERT_CONFIG=/home/degen2/lcc/compcert.ini
  COMPCERT_ROOT=/home/degen2/lcc bash tests/export-smoke.sh`
  (`export smoke checks passed (twelve Coq typechecks passed)`)
- The same smoke command with
  `UPSTREAM_CLIGHTGEN=/tmp/lcc-upstream-export-wave133/clightgen` and its
  snapshot configuration; upstream fragment parity and all twelve Coq checks
  passed.
- Manual TTY/non-TTY diagnostics checks: auto-color appeared on a pseudo-TTY,
  `-fno-diagnostics-color` removed it, and `-fdiagnostics-color` did not force
  color on redirected stderr.

The validated local executable has SHA-256
`a10e88e831eb1ed16d49092178b2f31f1e61e7cb146f78c5ebf776efc0f25e3a`.
No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or partial
definition was added.  This closes the audited canonical blocker but is not a
standalone production-readiness claim.

## Pending command-line diagnostic gate

### Before

The previously validated executable
`a10e88e831eb1ed16d49092178b2f31f1e61e7cb146f78c5ebf776efc0f25e3a`
printed command-line diagnostics but cleared their message queue before
checking `num_errors`.  With `-Werror -Wwave134-unknown`, a `.c` input later
returned 2 only after preprocessing and leaked the internal runtime marker
`lcc: front-end errors (already reported)`.  Already-preprocessed `.i` and
`.p` inputs were more serious: the later diagnostics reset could erase the
pending command-line error and permit compilation to continue.  The original
reproduction artifacts are under `/tmp/lcc-export-cli-error.31IlTE`.

### Fix and regression

`ClightgenMain.runClightgen` now returns status 2 immediately when parsed
command-line diagnostics contain errors, after rendering those diagnostics
and before clearing their messages or invoking `Clightgen.run`.  This matches
the main driver's gate and does not suppress or reinterpret diagnostics.

`tests/export-smoke.sh` exercises the gate with the same
`-Werror -Wwave134-unknown` command for `.c`, `.i`, and `.p` fixtures.  Each
must return exactly 2, retain the unknown-warning diagnostic, emit neither the
front-end summary nor the internal already-reported marker, and create no Coq
output.  A separate missing-header `.c` fixture verifies that a genuine
external-preprocessor failure still returns 2, identifies the missing header,
does not leak the internal marker, and creates no output.

### Validation

Passed:

- `bash -n tests/export-smoke.sh`
- `git diff --check -- ClightgenMain.lean tests/export-smoke.sh`
- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build ClightgenMain
  clightgen`
- Focused executable checks for `.c`, `.i`, and `.p` pending diagnostics and
  the real missing-header preprocessor failure; artifacts are under
  `/tmp/lcc-wave134/export-cli-gate-final`.
- `flock /tmp/lcc-wave134-build.lock bash tests/export-smoke.sh`
  (`export smoke checks passed (twelve Coq typechecks passed)`).

The rebuilt local executable has SHA-256
`0c16d59d9bc7b7e8c358b56384fbf03501d53c8345e2b391ea0f7daa0c12c55d`.
No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or partial
definition was added.  This focused fix and its smoke coverage do not by
themselves establish production readiness.
