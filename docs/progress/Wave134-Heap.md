# Wave134 Heap

## Scope

- Owned implementation file: `LCC/Lib/Heaps.lean`.
- Upstream reference inspected: `/home/degen2/lcc/lib/Heaps.v`.
- No Kildall, root status, pipeline, profile, or generated parser files changed.

## Changes

- Replaced the unbalanced recursive BST insertion with CompCert's Okasaki
  top-down splay `partition` and root insertion.
- Preserved the public `SplayHeapSet` and `PHeap` APIs and all existing
  membership/minimum/maximum specifications.
- Proved partition membership preservation, side-of-pivot ordering, and BST
  preservation for every rotation branch; `insert_bst` now follows from those
  partition invariants.
- Replaced the one-level recursive `deleteMin` and `deleteMax` with CompCert's
  rotation-aware forms and reproved subset, exact membership, and BST
  preservation specifications for both directions.
- Added executable guards over 64 ascending and 64 descending `Pos` insertions.
  Root-shape guards catch restoration of the old ordered linear-path insertion;
  four full-drain guards check minimum and maximum drains from both insertion
  orders against the complete expected sequence.

## Scale Probe

A scratch-only deterministic probe counted recursive deletion calls while
fully draining ascending heaps. It compared the removed one-level `deleteMin`
against the rotation-aware implementation on the same splay-inserted trees:

| Elements | Old visits | Rotated visits |
| ---: | ---: | ---: |
| 64 | 2,080 | 142 |
| 128 | 8,256 | 294 |
| 256 | 32,896 | 609 |
| 512 | 131,328 | 1,231 |

This is an operation-count probe, not an end-to-end compiler benchmark. The
old counts follow the ordered left-spine quadratic series; the rotated counts
remain near-linear over the measured range.

## Validation

- `flock /tmp/lcc-wave134-build.lock lake env lean LCC/Lib/Heaps.lean`
  succeeded, including all eight executable guards.
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.Heaps` succeeded
  (`Build completed successfully (6 jobs)`).
- `git diff --check -- LCC/Lib/Heaps.lean` succeeded.
- No `sorry`, custom axioms, `native_decide`, `bv_decide`, or unsafe proof
  escapes occur in the changed module.

## Remaining Gaps

- This establishes the ordered-insertion performance fix, not that heaps were
  the allocator's root cause; parent profiling must determine end-to-end impact.
- No production-readiness claim is made from the focused module checks.
