# Wave134 IntervalSets

## Scope

- Owned source: `LCC/Lib/FSetAVLplus.lean`, extended to the two affected proof
  sites in `LCC/Backend/Allocproof.lean` after the interval implementation
  stopped unfolding to a list traversal.
- Replaced the interval operations' full `TreeSet.toList` / generic `filter`
  traversals with direct recursion over the bundled size-balanced tree.
- Preserved the existing public API and theorem statements.

## Changes

- Added ordered pruning for `mem_between`, `elements_between`, and
  `for_all_between`, matching the branch decisions in CompCert's
  `FSetAVLplus.v`.
- Implemented `partition_between` as the pruned inside set paired with the
  original set minus that inside set. This is deliberately conservative: it
  avoids constructing raw trees or assuming internal balancing invariants.
- Proved raw traversal soundness and completeness from the bundled tree's
  ordering proof and the existing monotonicity hypotheses.
- Re-established the existing `mem_between_1`, `mem_between_2`,
  `elements_between_iff`, `for_all_between_iff`, and partition specifications
  without `sorry`, custom axioms, decision-procedure proof escapes, or unsafe
  code.
- Added executable kernel-checked regressions for inclusive lower/upper
  boundaries, exact retained elements, partition complement, and a predicate
  failure at the upper boundary.
- Replaced two `Allocproof` implementation-unfolding arguments with
  `mem_between_2`. The register proof uses `select_reg_l_monotone` and
  `select_reg_h_monotone`; the location proof lifts
  `select_loc_l_monotone` and `select_loc_h_monotone` through
  `equation_by_loc`. Thus both executable callers whose proofs changed supply
  the monotonicity required for pruning.
- Audited all Lean call sites: executable interval calls in `Allocation.lean`
  use only the register or location selector pairs above, and their semantic
  proofs invoke the public interval specifications with the corresponding
  monotonicity lemmas. Generic wrappers remain available, as upstream, but
  complete interval semantics require the specification hypotheses.

## Validation

- `flock /tmp/lcc-wave134-build.lock lake env lean LCC/Lib/FSetAVLplus.lean`
  succeeded.
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.FSetAVLplus`
  succeeded (`6/6`, warnings only).
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Backend.Allocproof`
  succeeded (`46/46`, warnings only).
- `flock /tmp/lcc-wave134-build.lock lake build LCC` rebuilt the allocator
  chain successfully, including `LCC.Backend.Regalloc`, but the root target
  remained red at the unrelated current `LCC.Driver.CompilerTrace.lean:390`
  mixed-literal rendering guard. `CompilerTrace.lean` is outside this task's
  authorized files and was not modified.

## Remaining gaps

- No end-to-end allocator benchmark was run in this worker; no production or
  asymptotic-performance claim is made.
- `elements_between` rebuilds the retained elements through
  `Std.TreeSet.ofList`, and `partition_between` uses the standard set
  difference for the complement. A future change could port raw join/concat
  operations only if their balance and ordering invariants are proved against
  the current `Std` implementation.
