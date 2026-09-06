# `LCC/Export/ExportDriver.lean`

Ports the pure planning boundary from `export/ExportDriver.ml`:

- export mode (`-csyntax`/`-clight`) and normalization;
- canonical/short identifier selection;
- preprocessing, trace-output, and output-file flags;
- `.c`, `.i`, and `.p` input dispatch;
- pure output naming and preprocessing/export plan generation;
- explicit immutable state replacing command-line refs and deferred actions;
- serializer selection for the Csyntax and Clight exporters.

Filesystem IO, parsing, and the Clight transformation remain explicit
callback/driver boundaries; the command-line and pipeline decisions are pure.

Verification:

- `lake build LCC.Export.ExportDriver`;
- strict warning-as-error compilation;
- embedded option-order, filename, mode, and plan guards;
- no shared imports or active parallel-agent files modified.
