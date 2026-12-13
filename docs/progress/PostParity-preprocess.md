# Preprocessing proof work

## 2026-12-14 • Physical source

`LCC.Cparser.Preprocess.physical_iff` proves soundness and completeness of
the first two translation phases for an ASCII C99/C11 subset. The specification
uses separate `Normalizes` and `Splices` derivations. The checked path rejects
lone CR, non-ASCII or disallowed controls, missing final newlines, and final
splices. Empty files are permitted. The default compiler still uses GCC.

Both modules, `lake build LCC` (1891 jobs) and
`lake env lean tests/PreprocessPhysical.lean` passed with the shared
`lean-job` wrapper. The theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. No open build failure. Next implement preprocessing token
recognition, comment replacement, directive interpretation and the frontend
bridge. No claim about the result of GCC or its environment.
