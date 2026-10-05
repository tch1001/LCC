# Wave 132 — Regalloc

Assigned scope: `LCC/Backend/Regalloc.lean`.

## Change

- Replaced the remaining partial mutual recursion in parallel-move scheduling
  with a total, fuel-bounded task-stack interpreter.
- Preserved the public `Parmove.move_one` and `Parmove.move_loop` signatures
  and the OCaml traversal order from `backend/Regalloc.ml`.
- Added kernel-reduced guards for integer and floating two-register cycles,
  including the class-specific scratch-register choices.
- Made the execution budget conservatively cover quadratic loop work and
  trivial identity re-entry, and included `js.length` for standalone public
  `move_loop` calls.  The kernel checks structural recursion in the budget;
  no unproved budget-nonexhaustion theorem is claimed.
- Added exact-order guards for a six-register dependency chain and for an
  identity move revisited through duplicate destinations.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Backend/Regalloc.lean`
  passed.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build
  LCC.Backend.Regalloc` passed all 49 jobs.
- A focused scan found no `partial def`, `sorry`, custom axiom, unsafe
  declaration, or banned decision-procedure bypass in the assigned module.

## Integration

- No import or integration changes are expected.
