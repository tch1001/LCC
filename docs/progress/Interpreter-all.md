# Bounded all-successor interpreter exploration

`LCC.Driver.Interp` now has three bounded `Mode.All` APIs:

- `explore_all_fuel` is the original, API-compatible non-deduplicating
  frontier enumerator.
- `explore_all_fuel_with` implements OCaml `Interp.ml`'s per-level `StateMap`
  behavior using a caller-supplied `StateComparator`.
- `execute_all_fuel` performs `fixup_main`, world-memory initialization, and
  semantic initial-state construction before starting the comparator-driven
  exploration at state `0.1`.

## StateMap parity

The comparator-driven path traverses current states and their reductions in
source order. At each level it starts target numbering at 1, assigns an ID at
the first occurrence of a state, and points every equal later successor at
that ID. The representative retains the first successor's state and world,
matching the OCaml code's `StateMap.find`/`StateMap.add` and reversed
`nextstates` accumulator. Transition records include their source time because
IDs are intentionally local to a level.

`StateComparator.same` is not an unchecked heuristic. Its proof fields require
reflexivity and prove that every `true` result implies Lean equality;
`StateComparator.same_eq_true_iff` derives the exact equivalence. Therefore an
implementation cannot merge unequal states, and it cannot miss
propositionally equal states. No representation, pretty-printing, or string
comparison is used.

The bounded report preserves:

- source-ordered transition rules and observable traces;
- callback-owned output once per processed state, with nonempty chunks kept as
  numbered output records and all bytes concatenated in `capturedOutput`;
- terminal codes with the exact state and world;
- stuck states with the exact state/world, callback output, and innermost stuck
  expression diagnostics;
- the numbered frontier and whether exploration completed or exhausted fuel.

## Remaining concrete-equality boundary

There is deliberately no concrete `StateComparator` in this module.
`Csem.state` contains `Csem.cont.Kcall` contexts of type `expr → expr`, while
`Mem` contains function-valued access maps and proof fields. `Mem.mkmem_ext`
handles proof irrelevance once the data fields are equal, but the repository
does not currently provide an executable, extensional equality decision for
those function-valued data. A backend or extraction boundary must therefore
supply an executable comparator together with the required proofs. Until then,
the legacy `explore_all_fuel` remains available and never merges states.

Verification passed on 2026-10-05. An isolated root build directory avoided
interference from concurrent builds in the shared worktree:

```text
lake -KbuildDir=.lake/build-interp env lean -DwarningAsError=true LCC/Driver/Interp.lean
lake -KbuildDir=.lake/build-interp build LCC.Driver.Interp
```
