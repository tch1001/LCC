# Clightgen executable runtime

`LCC/Export/Runtime.lean` and `ClightgenMain.lean` connect the already-ported
pure `ExportDriver` command-line contract and Coq serializers to an executable
`clightgen` target.

Implemented runtime behavior:

- response-file expansion, configuration lookup, help, version, validation,
  multiple inputs, `-o` ambiguity checks, and source-order execution;
- `.c` preprocessing, `.i`/`.p` direct compilation, `-E`, `-dprepro`, and
  guaranteed deletion of generated preprocessor temporaries;
- the existing parse/elaboration/C2C front end with its configured diagnostics,
  plus `-dparse` and `-dc` dumps;
- Csyntax export, or the verified `SimplExpr` then `SimplLocals` Clight path;
- optional `Clightnorm` normalization and `-dclight` output;
- canonical atoms by replaying pure C2C over the elaborated C tree with a
  canonical table, and sequential short atoms for `-short-idents`;
- process-wide atom-table threading across multiple inputs, matching Camlcoq's
  persistent tables rather than restarting identifier allocation per file;
- process-wide elaborator stamp threading, while per-unit elaboration and C2C
  tables are reset at the same boundaries as the OCaml frontend;
- source-derived `.v` names, explicit `-o`, and per-input output writes.

The canonical C2C replay matters beyond pretty-printing: raw identifiers in
`Init_addrof` and `EF_debug` are canonical in the actual exported AST.  The
discovery pass's diagnostics are printed once; a replay failure also prints
its own diagnostics.

The executable imports only the command-line/export modules and direct
front-end APIs.  It does not pull the broad verified backend compiler closure
or the externally owned `LCC/Driver/Pipeline.lean` module into the native
clightgen closure.

Wave 132 builds the executable and validates nested response files,
configuration failures, multi-input output, output naming, cleanup, and
canonical/short generated identifiers. Generated Clight temporaries now have
OCaml-compatible `_t'1` names. The existing Lean trace
printer has one compilation-unit-wide literal-printing mode rather than
C2C's per-atom literal mode.  Dynamic configuration can choose external
preprocessor settings, but this checkout's verified architecture and ABI are
still the statically selected x86-64 target. `-timings` reports Parsing,
Elaboration, Emulations, and CompCert C generation, including reached phases
on failure. Runtime IO and front-end glue are not part of the
compiler-correctness theorem. The detailed Wave 132 receipt is in
`docs/progress/Wave132-ClightgenRuntime.md`.
