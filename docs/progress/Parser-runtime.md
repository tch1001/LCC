# Parser runtime

The parser bridge now derives Menhir's `log_fuel` from the finite token stream
instead of using one fixed exponent. `parser_log_fuel` retains the historical
baseline of `50` and adds `Nat.log2 (tokens.length + 1)`. The policy is total,
kernel-reducible, and monotone in the token-list length, as shown by
`parser_log_fuel_mono`; larger streams therefore receive a larger step budget
at the logarithm's boundaries and never receive less, while the exponent
remains logarithmic in the stream size.

`parse_tokens` and `parse_string_with_fuel` are explicit-fuel entry points for
callers that have their own parser budget. The ordinary `parse_string` path
lexes and classifies once, then uses `parser_log_fuel` for the verified LR(1)
interpreter. Focused guards cover the historical 50 baseline, growth at 64
tokens, explicit-fuel parsing, and the ordinary `int x;` path.
