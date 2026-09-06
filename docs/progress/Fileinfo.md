# Fileinfo

`LCC.Backend.Fileinfo` ports `/home/degen2/lcc/backend/Fileinfo.ml` as a
standalone, pure module.

Completed:

- explicit persistent filename numbering with first-use `.file` rendering;
- `reset_filenames` and `close_filenames`, including reset of the Diab
  `last_file` marker;
- GNU `.loc` and Diab `.d2file`/`.d2line` rendering, including the OCaml
  first-use/repeated-file behavior and `option_g`/empty-file guards;
- CompCert-compatible names where practical (`enter_filename`, `print_file`,
  `print_file_line`, and `print_file_line_d2`), with returned state and text
  instead of an output channel or global mutation;
- C-string quoting used by the directives.

The `Printlines.filebuf` dependency is intentionally not imported. This
module performs no filesystem IO: `pref` is accepted by the line renderers
for source compatibility, but source-line comment copying is an explicit
boundary limitation. `PrintAsmaux.lean` and `Printlines.lean` are left
unchanged.

Verification:

- `lake env lean -DwarningAsError=true LCC/Backend/Fileinfo.lean`
