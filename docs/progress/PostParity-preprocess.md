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

## 2026-12-14 • Preprocessing tokens

`tokens_sound` derives `Tokenizes` from a successful scan. The proof composes
`physical_iff` with maximal paths through a shared lexical automaton and
longest punctuator recognition independent of search order. The automaton
describes ASCII C11 preprocessing tokens with explicit spaces, newlines and
one replacement space per comment. The theorem shares the bounded opening
table with the executable. It does not cover universal character names in
identifiers, arbitrary source encodings, header-name context, or convert
preprocessing numbers into C constants.

Both token modules, `lake build LCC` (1893 jobs) and
`lake env lean tests/PreprocessTokens.lean` passed. Only the three standard
axioms occur in `tokens_sound`. No open build failure. Next build phase 4
macro expansion, then directive interpretation, inclusion and frontend use.

## 2026-12-14 • Object and function macro expansion

`expand_sound` constructs fuel-independent derivations of `Expands`.
These use a forward relation for balanced argument collection, argument
prescan, simultaneous substitution and rescanning. `Expands.normal` proves
that no output spelling names an enabled or disabled macro, or an unsupported
operator. This intentionally restrictive subset rejects recursive expansion
and any use of a function macro without its own complete argument list.
It does not implement variadics, pasting, stringizing or context-sensitive
predefined macros. Fuel bounds derivation height, not total work or memory.

Both macro modules, `lake build LCC` (1895 jobs) and
`lake env lean tests/PreprocessMacros.lean` passed. Both theorems use only
the three standard axioms. No open build failure. Next implement directive
syntax and its state semantics, inclusion and the frontend bridge.
