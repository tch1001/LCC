# `LCC/Export/ExportDriver.lean`

Ports the pure planning boundary from `export/ExportDriver.ml`:

- export mode (`-csyntax`/`-clight`) and normalization;
- canonical/short identifier selection;
- preprocessing, trace-output, and output-file flags;
- `.c`, `.i`, and `.p` input dispatch;
- pure output naming and preprocessing/export plan generation;
- explicit immutable state replacing command-line refs and deferred actions;
- serializer selection for the Csyntax and Clight exporters;
- Clight normalization is applied when requested, with explicit atom state
  controlling the generated temporary namespace.
- `.i`/`.p` inputs now suppress the `-dprepro` trace artifact exactly like
  upstream `process_i_file`, which enters `compile_c_file` directly and never
  runs the preprocessor; `.c -dprepro` continues to retain its `.i` output.

Filesystem IO, parsing, and the C-to-Clight transformation remain explicit
callback/driver boundaries; the command-line decisions, normalization, and
serialization are pure.

Verification:

- `lake build LCC.Export.ExportDriver`;
- strict warning-as-error compilation;
- embedded option-order, filename, mode, and plan guards;
- no shared imports or active parallel-agent files modified.
