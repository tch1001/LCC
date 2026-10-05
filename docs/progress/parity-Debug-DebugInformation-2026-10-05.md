# `DebugInformation` parity — 2026-10-05

## Source-file collection order

CompCert's `DebugInformation.ml` stores every source path in
`Set.Make(String)`. Consequently, `compute_diab_file_enum`,
`compute_gnu_file_enum`, and `all_files_iter` traverse unique paths in lexical
order. The Lean collector previously used a duplicate-free list with new paths
prepended, so GNU `.file` directives and Diab file-number allocation depended
on source discovery order.

`add_file_member` now implements ordered, duplicate-free insertion for source
paths. `add_file` uses it, preserving the upstream set traversal order in
`State.all_files`, including the list passed directly to the GNU assembly
adapter. A kernel `#guard` covers out-of-order insertion and duplicate
suppression.

## Validation

- `lake env lean -DwarningAsError=true LCC/Debug/DebugInformation.lean`
- `lake build LCC.Debug.DebugInformation`
- `git diff --check -- LCC/Debug/DebugInformation.lean docs/progress/parity-Debug-DebugInformation-2026-10-05.md`

The focused Lake build passed; its replayed dependency output contains existing
`LCC/Cparser/Cutil.lean` linter warnings, while the changed module passes the
separate warning-as-error check.
