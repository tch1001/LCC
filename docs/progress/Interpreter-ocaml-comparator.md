# Concrete OCaml interpreter comparator

`LCC.Driver.Interp` now contains a concrete executable port of the runtime
state comparator in `driver/Interp.ml`, alongside the proof-carrying
`StateComparator` path introduced by commit `3391453`.

## Comparator coverage

The port exposes the source-shaped entry points `some_expr`, `rank_cont`,
`compare_cont`, `compare_mem`, `rank_state`, `mem_state`, and
`compare_state`. Comparisons return `Ordering`; `.lt`, `.eq`, and `.gt`
correspond to the sign of the OCaml comparator result.

The implementation explicitly models extracted OCaml runtime structure
instead of deriving ordering from the Lean declarations. This matters because
OCaml numbers immediate constructors before heap-block constructors, while
Lean's constructor order does not encode that representation rule. In
particular, the implementation covers:

- extracted `positive`, `N`, `Z`, unary `nat`, and CompCert machine integers;
- proof-erased binary32 and binary64 values, including NaN payloads;
- values, memory values, quantities, C types and attributes, operators,
  external functions, expressions, expression lists, statements, labeled
  statements, functions, and function definitions;
- lists, options, tuples, records, strings, environments, `PTree`, `PMap`,
  and the nested `PMap (ZMap memval)` memory-content representation.

`compare_cont` follows the source's explicit constructor ranks and field
order. For `Kcall`, it applies each context closure to `some_expr` before
comparing the resulting expression, exactly as `Interp.ml` does.

`compare_state` first compares `nextblock` numerically, using the behavior of
`Camlcoq.P.compare`. It then compares the source-selected state fields, the
continuation, and finally `mem_contents`. `compare_mem` intentionally ignores
`mem_access` and all proof fields because the OCaml source intentionally does
so. `rank_state Stuckstate = 4` and `mem_state Stuckstate = none` are explicit
total Lean extensions of source cases that use `assert false`; interpreter
stepping reports a stuck transition before it can enter the next-level map.

## Concrete All-mode API

Two new APIs use this comparator without manufacturing an equality proof:

- `explore_all_fuel_ocaml` performs bounded, source-ordered, per-level
  deduplicating exploration.
- `execute_all_fuel_ocaml` performs whole-program preparation and seeds the
  initial state as `0.1` before invoking that exploration.

Each generated level starts numbering at 1. The first state in source order
whose comparison result is `.eq` owns the representative ID and world; later
matches point to that ID without replacing the representative. Current
frontiers and reductions retain source order, as do transition records,
callback output records, termination reports, and stuck reports. Callback
bytes are also retained in `capturedOutput`.

The existing APIs are unchanged:

- `explore_all_fuel` remains the compatibility, non-deduplicating explorer;
- `explore_all_fuel_with` and `execute_all_fuel` retain their exact
  proof-carrying `StateComparator` contract.

## Equality boundary

The concrete comparator is an OCaml runtime equivalence, not a decision
procedure for Lean propositional equality. An `.eq` result cannot be used to
construct `left = right`:

- memory permissions are omitted by design;
- a `Kcall` function value is observed only at `some_expr`;
- extracted proof fields do not participate in runtime comparison.

Consequently the concrete All-mode API may merge propositionally unequal Lean
states, just as the OCaml `StateMap` may. Code requiring a proof that no
unequal states are merged must continue to use `StateComparator`. This is the
remaining concrete-equality boundary; it is intentional rather than a missing
runtime representation case.

Focused guards cover all continuation ranks, sampled `Kcall` contexts,
memory-content ordering, permission-insensitive comparison, numeric
`nextblock` precedence, and per-level first-ID/first-world deduplication.
Validation on 2026-10-05 used only the interpreter target:

```text
lake env lean -DwarningAsError=true LCC/Driver/Interp.lean
lake -KbuildDir=.lake/build-interp-ocaml build LCC.Driver.Interp
```
