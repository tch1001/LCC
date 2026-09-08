# Cminorgen stack-slot order: porting Coq's `Mergesort`

## The problem

`cfrontend/Cminorgen.v` sorts a function's stack-allocated locals by
increasing size before laying them out:

```coq
Module VarSort := Mergesort.Sort(VarOrder).       (* Coq.Sorting.Mergesort *)
Definition build_compilenv f :=
  assign_variables (PTree.empty Z, 0) (VarSort.sort (Csharpminor.fn_vars f)).
```

`VarOrder.leb` compares only the *size* component, so on a function whose
locals all have the same size every comparison returns `true` and the result
is decided entirely by the shape of the sorting algorithm.

The Lean port used `List.mergeSort`, which is **stable**; Coq's
`Coq.Sorting.Mergesort` is a bottom-up mergesort over an explicit stack of
pending merges, and `merge_stack` folds that stack *newest entry first*, so
it is not stable.  For three equal-key elements:

```
sort [c;b;a]
  iter_merge:  [Some [c]] → [None; Some [c;b]] → [Some [a]; Some [c;b]]
  merge_stack: merge [a] (merge [c;b] []) = [a;c;b]
```

Coq yields `[a;c;b]`; Lean's stable sort yields `[c;b;a]`.  This was the
whole of the residual `.s` difference in `tests/c/11_struct_value.c` and
`tests/c/12_struct_ptr.c` — see `docs/progress/Frontend-e2e.md` §(b).

Confirmed against the reference compiler with `ccomp -dcminor`
(`12_struct_ptr.c`, locals declared `c, b, a`, all 16 bytes):

```
"main"() : int { stack 48; ...
  int32[&16 + 0] = 3;      /* c at offset 16 */
  int32[&32 + 0] = 2;      /* b at offset 32 */
  int32[&0  + 0] = 1;      /* a at offset 0  */
```

i.e. the layout order really is `a, c, b`.

## The fix

`LCC/Lib/Mergesort.lean` (new) is a line-by-line port of
`Coq.Sorting.Mergesort`'s `Module Sort`, parameterised by the boolean order
instead of by a module:

| Coq | Lean |
| --- | --- |
| `merge` | `LCC.Mergesort.merge` |
| `merge_list_to_stack` | `LCC.Mergesort.mergeListToStack` |
| `merge_stack` | `LCC.Mergesort.mergeStack` |
| `iter_merge` | `LCC.Mergesort.iterMerge` |
| `sort` | `LCC.Mergesort.sort` |
| `flatten_stack` | `LCC.Mergesort.flattenStack` |
| `SortedStack` | `LCC.Mergesort.SortedStack` |
| `LocallySorted leb` | `LCC.Mergesort.LocallySorted` |
| `Permuted_merge`, `Permuted_merge_list_to_stack`, `Permuted_merge_stack`, `Permuted_iter_merge`, `Permuted_sort` | `merge_perm`, `mergeListToStack_perm`, `mergeStack_perm`, `iterMerge_perm`, `sort_perm` |
| `Sorted_merge`, `Sorted_merge_list_to_stack`, `Sorted_merge_stack`, `Sorted_iter_merge`, `LocallySorted_sort` | `sorted_merge`, `sorted_mergeListToStack`, `sorted_mergeStack`, `sorted_iterMerge`, `sort_sorted` |

Notes on the port:

- Coq's `merge` is a `Fixpoint` with a nested `merge_aux` fixpoint purely to
  get structural recursion.  The Lean definition is the plain two-argument
  recursion with `termination_by l₁ l₂ => l₁.length + l₂.length`; the
  extensional behaviour (in particular, `if le a₁ a₂` is *non-strict*, so on
  equal elements the head of the first list wins) is identical.
- The permutation theorems are stated in Lean's usual orientation
  (`(sort le l).Perm l`) rather than Coq's (`Permutation l (sort l)`).
- Sortedness needs only totality of `le`, exactly as in Coq, and therefore
  concludes `LocallySorted` (a locally declared inductive; Lean core has no
  `List.Chain'`) rather than `List.Pairwise`.  Nothing in CompCert uses it —
  `Cminorgenproof` only ever needs the permutation — but it is cheap and
  keeps the port faithful.
- The file is core Lean only: no Mathlib import, no `sorry`, no `axiom`, no
  `native_decide`/`bv_decide`.

`LCC/Cfrontend/Cminorgen.lean`:

- `import LCC.Lib.Mergesort`;
- `VarSort.sort variables := Mergesort.sort VarOrder.leb variables`;
- new `VarSort.sort_perm : (sort variables).Perm variables`, the
  instantiation of `Mergesort.sort_perm` at `VarOrder.leb` (the analogue of
  `VarSort.Permuted_sort`).

`LCC/Cfrontend/Cminorgenproof.lean` used the sort only through a permutation
fact, at `build_compilenv_sound` and `build_compilenv_domain`; both
`List.mergeSort_perm fn.fn_vars VarOrder.leb` occurrences became
`VarSort.sort_perm fn.fn_vars`.  No other proof changed.

`LCC.lean` needs `import LCC.Lib.Mergesort` added to its `LCC.Lib` block
(that file is owned elsewhere and was not edited here).

## Result

- `lake build` green; `#print axioms LCC.Compiler.transf_c_program_correct`
  still `[propext, Classical.choice, Quot.sound]`.
- `tests/run.sh`: 35/35 run matches unchanged; `11_struct_value` and
  `12_struct_ptr` no longer differ in stack-slot assignment.  See the table
  in `docs/progress/Frontend-e2e.md` for their current classification (any
  residual difference is register allocation, class `registers`).
