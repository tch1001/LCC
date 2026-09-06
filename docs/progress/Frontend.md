# Frontend preprocessing

`LCC.Frontend` ports the preprocessing portion of `driver/Frontend.ml`.

The port includes CompCert version and ABI macro construction, GNU and
generic preprocessing command-line actions, pure preprocessor command-vector
construction, stdout/file redirection, verbose/response-file configuration,
and removal of a named output after a failing preprocessor command. Actions
thread the existing `CommonOptions.State`, so `-I` also preserves CompCert's
forwarding of both exact `-I <dir>` and prefix `-I<dir>` include paths to the
assembler.

The verified lexer, pre-parser, and LR parser are now connected by
`LCC.Cparser.Parse`, which produces Cabs definitions from preprocessed text or
files. The remaining `parse_c_file` orchestration is Cabs elaboration and C2C
conversion, intentionally left for the frontend integration slice while the
parallel `Elab`/`C2C` work is completed.
