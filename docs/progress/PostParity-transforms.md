# C-to-C verification

## 2026-12-14 — Cleanup projection

The input is Elab's reverse buffer. `Cleanup.programWithEvents_spec` proves
that the production implementation restores source order, filters declarations,
and records exactly the corresponding debug removals in buffer order.
`exports_eq` proves every externally visible root according to Cleanup and every
pragma survives in order. `resolution_eq` preserves complete declaration lists,
including forward declarations and enum identifiers, for each identifier in
the actual bounded pass's final reference set. The computational module exposes
five helpers and an abbreviation of its reference traversal. The production
algorithm is unchanged.

Using the shared lean-job wrapper, `lake build LCC.Cparser.Cleanup`,
`lake build LCC.Cparser.CleanupProof`, `lake build LCC` (1890 jobs), and
`lake env lean tests/TransformCleanup.lean` passed. The regression checks an
AST with two levels of reference and one dead static. The three printed
theorems depend only on propext and Quot.sound.

The results do not establish that the bounded traversal covers all possible
dependencies. No full C execution theorem follows from these list results.
Next connect Cleanup to the shared signed-int semantics, then prove a
translation validator for the actual driver transformations.
