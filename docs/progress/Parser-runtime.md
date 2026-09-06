# Parser runtime fuel boundary

`LCC.Cparser.Parse` no longer hard-codes parser fuel to `50`. The new public
`parse_tokens` boundary accepts an explicit logarithmic fuel exponent, while
`parse_string` derives a size-sensitive default from the token stream. This
keeps the parser kernel-checked and removes the old input-size-independent
limit from the normal driver path.

The explicit boundary is useful for callers that already have a verified
parse-tree size bound. The default is deliberately an executable policy, not
a replacement for such a proof: a future driver can pass its own bound
directly to `parse_tokens` when it has one.

Verification:

```text
lake env lean -DwarningAsError=true LCC/Cparser/Parse.lean
lake build LCC.Cparser.Parse
```
