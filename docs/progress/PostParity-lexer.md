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
