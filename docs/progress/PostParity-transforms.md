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

## 2026-12-14 — symbolic translation validation

The shared `CSemantics.lean` is taken verbatim from the elaboration lane at
3ba1999. `TransformProof.reifyProgram_correct` proves a symbolic execution tree
denotes exactly the integer observation of the unique main. Its statement
theorem is continuation-parametric, over arbitrary symbolic stores. A
declaration can become a separately entered local and an in-place assignment,
while reads still resolve by identifier stamp. A discarded expression forces
its evaluation before the continuation. Both sides of comparisons are checked
for identical symbolic expressions and conditional paths.
`validate_eq` and `validate_sound` require an accepted check. Success does not
imply a defined return value, which still requires a successful observation.
The checker is external to the production driver.

Explicit builds of CSemantics, TransformProof and LCC (1892 jobs) passed via
lean-job. `lake env lean tests/TransformValidation.lean` passed on real Parse,
Elab and FrontendHook.transformWithDebug calls, including nested shadowing,
conditionals, both emulation flags, short-circuiting and rejection checks.
Four printed theorems required only propext and Quot.sound.

The logic covers the closed signed integer fragment only. No claim about
structs follows from enabling their passes on scalar inputs. The symbolic
substitution and branch expansion can grow exponentially. Next prove the
per-stage driver decomposition, connect Cleanup and handle structured switches.
