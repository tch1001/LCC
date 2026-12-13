# Post-parity parser work

## 2026-12-14 — The finite Menhir input

`LCC/Cparser/ParserWord.lean` proves that every derivation headed by
`translation_unit_file'nt` ends in exactly one EOF. The kernel checks
the EOF discipline of every production against the generated tables. A
mutual induction over Menhir trees and tree lists then gives the property
for every derivation. Two such prefixes of the same infinite buffer
necessarily have identical finite words and residual buffers.

`Parse.lean` relates its array-backed cursor to a word followed by an
infinite EOF buffer and proves that diagnostic spans cannot affect successful
results. `ParseTokensProof.lean` uses both Menhir correctness and completeness.
For either public token wrapper, returning an AST is equivalent to the
existence of a grammar derivation with exactly that semantic value and size
at most `2 ^ logFuel`. The word goes through the first EOF, inserting one
when absent. For terminated lists `parse_tokens_exact` proves this for the
entire input. Successful parses are monotone in fuel.

Checks completed using the shared `lean-job` wrapper. Explicit builds of
`LCC.Cparser.ParserWord`, `LCC.Cparser.Parse`, `LCC.Cparser.ParseTokensProof`
and root `LCC` (1,891 jobs) passed. `lake env lean tests/ParserBoundary.lean`
passed all positive, negative, early EOF, implicit EOF and low-fuel cases.
The EOF theorem uses `propext` and `Quot.sound`. All four tested wrapper
theorems use only these and `Classical.choice`.

This first checkpoint is independent of lexer and preparser correctness.
It gives no totality bound for the driver's fuel policy. Next, check the
preparser's relationship to raw tokens, prove local name-resolution rules
and compose through the actual text wrappers.

## 2026-12-14 — Conservation through the real recursive preparser

`Preparser.St` and its action monad are now indexed by the input stream.
The proof field states that the emitted array followed by the remaining
input recovers the original tokens after erasure of identifier classes.
The lookahead, consumption and deferred retagging primitives each preserve
this invariant. It is erased in generated code. Retagging reads the name
and location from the actual array slot. The public entry points check
that the remaining input is empty and supply EOF on direct calls that
lack it. Lexer input already includes EOF.

`PreparserProof.classifyDetailed_sound` (in the `Preparser` namespace)
and `classify_sound` prove the public postcondition, with
`Classified.identifier` recovering the possible tags and preserving the
exact spelling and location at a given position. `classifyDetailed_eof`
preserves single-final-EOF input. The lookup, memoization, variable versus
typedef discrimination, forced tag for declarators and other namespaces,
builtin scope, declaration, shadowing, and saving and restoring a context
around an arbitrary successful action have separate rule proofs. These
are local semantic results. They do not establish the C scope or declaration
chosen at every position of the whole recursive grammar.

Explicit builds of `Preparser`, `PreparserProof`, `Parse`, `ParseTokensProof`
and root `LCC` (1,892 jobs) passed. The extended `tests/ParserBoundary.lean`
checks duplicate and implicit EOF, redeclarations, struct tags and nested
shadowing. All tested theorems use subsets of the three standard axioms.
Next, connect the lexer/preparser/merge chain to the source-text APIs and
specify the source phase check.
