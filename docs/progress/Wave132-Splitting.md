# Wave 132 — Splitting / XTL

Label: `Splitting`

Audited `LCC/Backend/Splitting.lean` and `LCC/Backend/XTL.lean` against
CompCert `backend/Splitting.ml`, `backend/XTL.ml`, and `backend/XTL.mli`.

## Closed parity gap

`Splitting.LRMap` represents OCaml's `Map.Make(P)` with a Lean `PTree`.
The two structures do not enumerate sparse positive keys in the same order:
`Map.Make(P)` uses increasing numeric `P.compare`, while raw `PTree.elements`
uses Patricia-tree structural order.  This was observable because `LRMap.lub`
calls the stateful `unify` operation.

`LRMap.elements` now sorts bindings into numeric register order.  `LRMap.beq`
uses that source order, and `LRMap.lub` reverses it because OCaml 5.4.0 evaluates
the arguments of `Map.merge`'s `concat_or_join` right-to-left.  A direct OCaml
5.4.0 probe under the reference opam `default` switch confirmed callback order
`3, 2, 1` for keys `1, 2, 3`.  The focused
Lean guard shares one left live range across two bindings and pins the resulting
representative, distinguishing the corrected descending order from the old
Patricia traversal.

The pre-existing in-flight fixes for Splitting constructor/record/PTree-map
effect order and XTL's exact OCaml polymorphic variable ordering were preserved.
The XTL ordering guard pins `xH < xI _ < xO _` for pseudo-registers.

## Path coverage

- The Splitting guard runs backward live-range analysis over a conditional
  branch, two-arm join, back edge, and return edge, and checks every post-node
  live-register set.
- The XTL guard checks predecessor counts on the same branch/join/loop shape and
  records the exact extended-basic-block transformation order and propagated
  state.
- The XTL set guard checks the source polymorphic-comparison order that controls
  allocator set iteration.

## Validation

- `lake env lean -DwarningAsError=true LCC/Backend/XTL.lean`
- `lake env lean -DwarningAsError=true LCC/Backend/Splitting.lean`
- `opam exec --switch=default -- ocaml` — OCaml 5.4.0 `Map.merge` callback
  probe returned `3, 2, 1` for keys `1, 2, 3`; its installed `stdlib/map.ml`
  retains the audited `concat_or_join (merge left) ... (merge right)` form.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Backend.XTL LCC.Backend.Splitting`
  — passed, 41 jobs.
- `git diff --check -- LCC/Backend/Splitting.lean LCC/Backend/XTL.lean`

No root build was attempted: the orchestrator's baseline root build is already
known to fail in the separately owned Elab totalization work.  Both modules are
already imported by `LCC.lean`; no integration import is needed.

## Remaining limitations

- Deliberate totalizations remain for malformed private states: unterminated
  XTL blocks return no successors, impossible union-find assertion branches
  have deterministic fallbacks, and explicit recursion fuel can return a
  partial/default result only outside well-formed compiler states.
- `XTL.TempState.twin_table` keys full `Pos` values, whereas OCaml converts keys
  through wrapping `int32`; behavior can differ only after register identifiers
  exceed the 32-bit key space.
