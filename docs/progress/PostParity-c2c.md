# C2C translation validation

## 2026-12-14 — Silent Csem exits and evaluation order

`C2CExit.lean` defines a well-founded proof tree over **every** Csem step.
Each internal state must make progress, be nonfinal, and admit only silent
transitions. Each leaf must be a return of the specified int to Kstop.
`Exits.program` proves the full behavior iff for a certified initial state,
including exclusion of divergence, observable events and going wrong.

`C2CExpr.lean` checks Csyntax values, plain by-value local reads, unary and
binary operations, casts, sizeof and alignof in the actual memory. It uses
Cstrategy's simple-expression steps for progress. It separately proves
preservation of evaluation and strict decrease of a structural rank for
every possible Csem expression step, including both operand orders and
exclusion of the stuck-state rule. `evalPure_exits` lifts this to arbitrary
continuations. Unsafe operations and unsupported expressions fail closed.

Commands run through the shared lean-job wrapper succeeded.

- `lake build LCC.Cfrontend.C2CExit`, `lake build LCC.Cfrontend.C2CExpr`
- `lake env lean tests/C2CExpr.lean` reports only propext, Classical.choice
  and Quot.sound on all four proofs.
- `lake build LCC` succeeds (1889 jobs). The additive modules are checked
  explicitly and are not imported by the original root.

No program translator is covered by this milestone. Next, check statements
and initial memory against real Csem states, then compare the result with
the shared typed C semantics at the actual C2C conversion. The latter file
is available locally from elab commit 3ba1999, kept out of this lane's
commits to avoid duplicating ownership.
