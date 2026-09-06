# `LCC/X86/AsmToJSON.lean`

Ports the x86 `AsmToJSON.ml` stub. CompCert's x86 implementation intentionally
does not serialize assembly to JSON, so `print_if` and `pp_mnemonics` are
no-ops. The two OCaml mutable references are represented by an explicit
`State`, with pure setters for driver integration.
