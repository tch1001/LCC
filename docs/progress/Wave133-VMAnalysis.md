Integration note: fresh pass profiling subsequently localized the timeout to the register-allocation ORACLE for function atom $71, before its validator starts. The heap and interval-set findings below are static candidates, not established causes of this specific timeout. Earlier optimization passes complete quickly.

Final dynamic refinement: atom $71 resolves to main in the VM frontend table. The measured stall is in that function's allocation oracle, after inlining, not in Allocation.check_function. Profile the oracle's own splitting/liveness/coloring/spill phases next.

# Wave 133 VM compilation performance analysis

## Scope and constraints

This is a read-only analysis of the current shared tree and the cached native
compiler. I made no project edits, ran no build, implemented no profiling, and
did not commit. I ran exactly one bounded compiler invocation, with a 90-second
timeout, as requested.

The current tests/c/48_vm.c is 195 lines. It deliberately contains two dense
switches: 16 arithmetic/comparison cases in binop (lines 31-51) and the 30-opcode
VM dispatch in run (lines 54-83, with 16 arithmetic cases sharing one body).
The emitters are already split into separate functions because earlier versions
showed a very strong single-function-size effect (comments at lines 97-101).

## Bounded baseline

Cached compiler:

    .lake/build/bin/lcc
    SHA-256 81a81df255ee7ee804c30127fae4094d295ccf542352e8f69b5061aa167fb889
    size 19,846,816 bytes
    mtime 2026-10-06 02:34:07.227410112 +0800

Only compile invocation:

    /usr/bin/time -v timeout --signal=TERM --kill-after=5s 90s \
      .lake/build/bin/lcc -S tests/c/48_vm.c \
      -o /tmp/lcc-wave133/VMAnalysis-baseline.s

Result:

| Metric | Result |
|---|---:|
| timeout exit | 124 |
| wall time | 90.00 s |
| user CPU | 89.79 s |
| system CPU | 0.08 s |
| CPU utilization | 99% |
| maximum RSS | 42,336 KiB |
| major page faults | 0 |
| minor page faults | 28,806 |
| voluntary context switches | 17 |
| involuntary context switches | 35,232 |
| filesystem outputs | 40 |
| final assembly file | absent |

This is sustained user-space computation with modest memory and negligible I/O,
not a memory blow-up or filesystem stall. The high involuntary-switch count
also reflects the heavily shared worker VM, so absolute wall time should not be
treated as a clean benchmark; the nearly equal user and wall times still make
the CPU-bound diagnosis robust.

Existing project measurements provide the scale curve:

- docs/progress/Wave132-PositivePerformance.md reports the reduced cached
  backend benchmark at K=10/20/40 as 0.61/2.06/12.57 s, around 32 MiB RSS.
  At K=40, disabling inlining, CSE, or redundancy still took
  10.88/12.06/12.36 s. No one optional optimization accounts for the curve.
- docs/progress/Corpus-2.md records an older K=10/20/40/80 curve of
  2.4/6.4/37.7/316.7 s with roughly flat 34-38 MiB RSS, and an older K=40 run
  whose frontend dumps had completed by 1.36 s out of 40.47 s.
- docs/progress/Wave132-Corpus.md records the current 48_vm timing out at
  180 s. The new bounded run independently reproduces the failure at 90 s.
- The Wave 132 positive-integer fixes are present: the Pos.ofNat code path is
  compiled specially and Inlining.posAdd is logarithmic. They should not remain
  the leading explanation for the residual curve.

There is no stage timing in this cached compiler: LCC/Driver/Compiler.lean
lines 134-135 define Compiler.time as the identity. A profiler is being added
separately; this report does not duplicate that work.

## Ranked findings

### 1. High confidence: every all-nodes Kildall worklist is built as a degenerate BST

This is the strongest concrete asymptotic defect.

- LCC/Lib/Heaps.lean lines 5-12 explicitly say that CompCert's SplayHeapSet was
  replaced by a simpler unbalanced binary-search tree.
- Raw.insert at lines 49-57 performs ordinary recursive BST insertion with no
  rotation or balancing. findMin/deleteMin and findMax/deleteMax at lines 59-81
  walk one spine.
- LCC/Backend/Kildall.lean lines 1734-1736 build heapAllNodes by folding all
  PTree keys into that heap.
- LCC/Lib/Maps.lean lines 1083-1087 specify that PTree.fold visits keys in
  increasing order.

Therefore, for n CFG nodes, heapAllNodes inserts a monotone sequence into an
unbalanced BST. The heap becomes a right spine. Its construction costs
1 + 2 + ... + n = Theta(n^2), deterministically, before the dataflow transfer
function does useful work. For NodeSetForward, pick/deleteMax at
Kildall.lean lines 1786-1788 also walk that spine and can add another
Theta(n^2) drain. NodeSetBackward gets cheap minimum deletion on this initial
shape, but still pays the quadratic construction and may receive non-monotone
dynamic insertions.

The defect is multiplied across the backend:

- ValueAnalysis.analyze: LCC/Backend/ValueAnalysis.lean lines 180-186,
  NodeSetForward. It also calls Liveness.last_uses first.
- Liveness: LCC/Backend/Liveness.lean lines 75-78, NodeSetBackward.
- Constprop calls ValueAnalysis: LCC/Backend/Constprop.lean lines 173-180.
- CSE calls ValueAnalysis independently: LCC/Backend/CSE.lean lines 458-468.
- Deadcode calls ValueAnalysis again and then its own backward solver:
  LCC/Backend/Deadcode.lean lines 174-178 and 224-228.
- Splitting: LCC/Backend/Splitting.lean lines 288-294.
- Register allocator liveness: LCC/Backend/Regalloc.lean lines 471-479,
  potentially repeated after spills.
- Allocation validator: LCC/Backend/Allocation.lean lines 1171-1174,
  explicitly using fixpoint_allnodes.
- Linearize reachability: LCC/Backend/Linearize.lean lines 18-22.

OrderedPositive adds an amplifier: LCC/Lib/Ordered.lean lines 61-71 converts
both Pos operands through toNat for every comparison. That adds
bit-length-dependent work to every comparison along the already linear spine.
It is secondary to the missing balancing, not the root cause.

Why it matches the measurements:

- It predicts superlinear growth in the size of one CFG while keeping live
  memory modest.
- Splitting a large function reduces the sum of squares, exactly matching the
  observed sensitivity to single-function size.
- It is shared by many passes, explaining why disabling any one optional
  optimization only slightly helps.
- Dense switches increase CFG size and propagation, but the defect applies
  even before switch-specific processing.

Recommended fix direction: restore a genuine splay/balanced heap, or provide a
proved wrapper around an efficient ordered set with the existing NodeSet
interface. A bulk allNodes construction that exploits already ordered PTree
keys would remove the immediate quadratic build, but add/pick still need a
balanced representation. This should be the first implementation target after
the separate profiler confirms stage attribution.

### 2. High confidence: FSetAVLplus interval operations discard tree ordering

This is a direct performance regression from the Coq source and is especially
likely to hurt Allocation.check_function.

Lean implementation:

- LCC/Lib/FSetAVLplus.lean lines 518-520 implements mem_between as
  s.toList.any, traversing/converting the set rather than searching the tree.
- elements_between at lines 523-525 invokes generic filter.
- for_all_between at lines 528-530 converts the whole set to a list.
- partition_between at lines 533-536 performs two filters.

The source implementation is deliberately different:

- /home/degen2/lcc/lib/FSetAVLplus.v lines 33-53 says mem_between avoids
  irrelevant subtrees; raw_mem_between follows only the one possible subtree
  after a failed bound test.
- The same source's raw_elements_between at lines 123-163 prunes an entire
  left or right subtree when it falls outside the interval and joins only the
  retained range.

Allocation uses these operations in its equation-set validator:

- reg_unconstrained and loc_unconstrained:
  LCC/Backend/Allocation.lean lines 560-582.
- substitution range extraction: lines 584-630.
- type compatibility range checks: lines 638-645.
- the backward validator invokes these operations throughout its per-node
  transfer, then LCC/Backend/Allocation.lean lines 1171-1174 runs that transfer
  as a dataflow analysis over every block-shape node.

If m equations are live, the Lean mem_between and for_all_between paths are
O(m) on a miss or late hit instead of an ordered-tree path. Range extraction
also traverses the whole set and may rebuild a set. Repeating this at many CFG
nodes gives an O(n*m) component, quadratic when the equation set grows with
function size. It composes with finding 1 because Allocation also uses the
degenerate NodeSetBackward worklist.

Recommended fix direction: port the raw ordered-tree interval traversal
semantics, or implement equivalent range/split operations over Std.TreeSet
while preserving the existing proved interface. Profile Allocation analysis
and validator time separately from the regalloc oracle to quantify this item.

### 3. Medium confidence: switch sets/maps introduce quadratic behavior

Two executable stand-ins replace ordered maps/sets with linear structures:

- LCC/Common/Switchaux.lean lines 32-48 defines ZSet as List Int. mem is
  contains, add performs another mem, and min/max fold the full list.
- normalize_table at lines 55-61 calls mem and then add, which repeats mem.
  Normalizing k distinct cases is Theta(k^2).
- LCC/Common/Switch.lean lines 84-103 represents ZNMap as Int -> Nat and every
  set as another equality-testing closure.
- split_between at lines 185-192 builds a k-deep closure chain.
- validate_jumptable at lines 202-205 performs a lookup for every table slot;
  the dense validation path at lines 229-237 can therefore take Theta(k^2).

This is relevant because 48_vm intentionally has two dense switches. However,
their present sizes (approximately 16 and 30 opcode values) are too small to
make this the leading explanation for a 90-second timeout by themselves.
Switch lowering can magnify later CFG/dataflow costs, while these local
quadratic pieces are still worth replacing with a balanced Int set/map or a
dense array representation.

### 4. Medium-low confidence: assembly output accumulation can be quadratic

LCC/Backend/PrintAsmaux.lean lines 117-120 stores the entire output as one
String. emit at lines 153-155 updates it with st.buf ++ s for every small
printer fragment. If String append copies the accumulated left operand, total
printing work is Theta(B^2) in emitted byte count B and creates heavy temporary
allocation.

This is a real risky accumulation pattern, but the bounded run produced no
final assembly and offers no proof that it reached the printer. Rank it behind
the worklist and allocation defects. Once per-pass timing exists, a useful
controlled check is backend-to-Asm time versus Asm rendering time. If material,
replace the monolithic repeated append with chunk accumulation or a builder,
then concatenate once.

### 5. Lower confidence: Tunneling has a quadratic worst-case fixed-point loop

LCC/Backend/Tunneling.lean lines 41-61 folds over the complete LTL code, removes
at least one block when changed, and repeats with initial-code-size fuel. A
program exposing only one newly removable conditional per round takes
Theta(n^2) tree visits. This algorithm follows the source structure and typical
cases may converge in few rounds, so it is a profiler target rather than an
immediate diagnosis. Dense VM control flow makes it reasonable to measure.

## Attribution plan for the separate profiler

The most discriminating stage boundaries are:

1. Each call to ValueAnalysis and its nested Liveness.last_uses, because three
   separate optimization passes repeat it.
2. Deadcode's own backward analysis.
3. Splitting analysis.
4. Regalloc liveness, including the number of spill/retry rounds.
5. Allocation validator analysis, with counters for mem_between,
   elements_between, and for_all_between calls and equation-set sizes.
6. Linearize reachability.
7. Tunneling rounds.
8. Asm rendering/output accumulation as a distinct final stage.

Useful complexity counters, without requiring sampling support, are:

- CFG node count at each solver entry.
- heap insertion comparison count and maximum heap depth during allNodes.
- solver picks and reinsertions.
- interval-query count, set cardinality, and elements visited.
- switch case/table size.
- emitted assembly byte count and emit call count.

The key falsifiable prediction is that current heapAllNodes depth equals its
node count for ordinary PTree code maps. If timing clusters in the listed
solver stages and comparisons grow quadratically with per-function CFG size,
finding 1 is confirmed. If Allocation dominates beyond that shared cost,
interval-element visits should expose finding 2.

## Bottom line

The first defect to address is not another VM-specific heuristic: it is the
unbalanced replacement for CompCert's splay heap combined with increasing
PTree traversal. It imposes a deterministic Theta(n^2) setup on almost every
backend dataflow pass and sometimes a quadratic drain as well. The allocation
validator's whole-set interval scans are the next strongest source-level
regression. Together they explain the observed superlinear single-function
curve, flat memory, and weak response to disabling individual optimization
passes substantially better than the small dense switches alone.
