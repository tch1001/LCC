# Fileinfo

`LCC.Backend.Fileinfo` ports `/home/degen2/lcc/backend/Fileinfo.ml` as a
standalone, pure module.

Completed:

- explicit persistent filename numbering with first-use `.file` rendering;
- `reset_filenames` and `close_filenames`, including reset of the Diab
  `last_file` marker;
- GNU `.loc` and Diab `.d2file`/`.d2line` rendering, including the OCaml
  first-use/repeated-file behavior and `option_g`/empty-file guards;
- `option_S`/`option_dasm`-gated `Printlines` cursors backed by explicit source
  contents, with source lines appended after GNU and Diab directives;
- CompCert-compatible names where practical (`enter_filename`, `print_file`,
  `print_file_line`, and `print_file_line_d2`), with returned state and text
  instead of an output channel or global mutation;
- C-string quoting used by the directives.

The module performs no filesystem IO: callers preload `State.source_files`,
and missing files reproduce the source's failed-open behavior by retaining an
explicit empty cursor. Duplicate registrations shadow older filename numbers
and cursors like `Hashtbl.add`/`Hashtbl.find`.

Verification:

- `lake env lean -DwarningAsError=true LCC/Backend/Fileinfo.lean`
