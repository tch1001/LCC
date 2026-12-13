# Post-parity lexer

## 2026-12-14 — adjacent string literals

`LCC.Cparser.LexerProof.Merge` proves `mergeRun_sound`, `Joined.contents`,
`concatStringLiterals_sound` and `concatStringLiterals_eof` for the real
post-classification code. The specification groups maximal runs in source
order and retains the first location. The right-to-left compatibility rule
drops the encoding constraint of an empty tail. Non-string tokens pass
through verbatim. These statements assume success and do not assert
completeness of error handling. Named scanner internals in Lexer.lean were
made public so separate proof modules can refer to them. The implementation
and the driver calls are unchanged.

Explicit builds of Lexer, LexerProof.Merge, LexerProof and LCC (1,891 jobs)
passed. `lake env lean tests/LexerProof.lean` reported only standard axioms,
at most propext, Classical.choice and Quot.sound. No open build errors.
Next prove source consumption, lexical classification and EOF for the String
tokenizer, then connect the two stages through separate pre-parser proofs.

## 2026-12-14 — lexical rules

The Common, Literal, Number and Trivia modules establish successful-match
soundness and consumed widths from the scanner functions themselves. Numeric
matches decompose into a maximal preprocessing number and an integer,
decimal floating or hexadecimal floating spelling with exact payloads.
Literal bodies decompose into ordinary characters and escaped characters,
with forward encoding for each configurable character width. A block comment
ends at its first terminator. Line comments end at EOF or a newline. Logical
locations follow newlines, pragmas and line markers, including oversized
line numbers. The grammars share the compiler's character classes, digit
values, suffix inventory, optional string convention and negative directive
guards. These results do not establish equivalence to the OCaml lexer.

All four modules, LexerProof and LCC (1,895 jobs) built. The expanded
tests/LexerProof.lean axiom checks report only standard axioms. No open
build errors in these modules. Next connect identifiers, punctuators and
the main token loop to the lexical relation.
