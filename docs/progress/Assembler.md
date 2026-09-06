# Assembler

`LCC.Assembler` ports `driver/Assembler.ml`.

Assembler option actions thread `Clflags.assembler_options` explicitly,
preserving GNU's full `-Wa,<opt>` forwarding, `-Xassembler` ordering, and the
Diab comma-expansion behavior. `assemble_command` is pure and mirrors CompCert's configured
assembler, output flag, reversed accumulated options, and input-file order;
`assemble` adds the external-process boundary and removes the output on a
nonzero exit.
