# Wave 132 — IRC

Scope: `LCC/Backend/IRC.lean`, audited against
`/home/degen2/lcc/backend/IRC.ml` and the OCaml 5.4.0 runtime used to build
`/home/degen2/lcc/ccomp`.

## Completed

- Preserved and audited the existing dirty `Hashtbl.iter` parity work.  The
  `XTL.var` runtime encodings, `caml_hash` breadth-first traversal, 256-bucket
  initial table, resize threshold, bucket traversal, and head insertion agree
  with OCaml 5.4.0's `runtime/hash.c` and `stdlib/hashtbl.ml`.
- Replaced quadratic immutable-list tail appends during emulated hashtable
  resize with destination-bucket consing followed by one reversal.  This
  retains OCaml's stable resize order and makes each resize linear in the
  number of bindings, including collision-heavy graphs.
- Restored OCaml's short-circuit evaluation in George coalescing checks,
  weak-safe fallback checks, `addWorkList`, constrained-move detection, and
  `freezeMoves`.  The former monadic boolean expressions eagerly performed
  graph lookups and full move scans that the OCaml `||` / `&&` expressions
  skip.
- Added deterministic guards for seven OCaml 5.4.0 hash values, exact bucket
  iteration order, the 256-to-512 bucket resize boundary, end-to-end initial
  worklist/node/color order, preferred-register rotation, and successful
  coalescing.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Backend/IRC.lean`
  — passed.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Backend.IRC`
  — passed, 41 jobs.
- `git diff --check -- LCC/Backend/IRC.lean` — passed.
- No `sorry`, custom axiom, `native_decide`, `bv_decide`, `unsafe`, or new
  partial definition was added.

## Intentional Differences

- LCC has no `CPragmas.reserved_registers`; `remove_reserved` remains the
  identity.
- OCaml assertion failures are represented by total behavior: self-edge
  inputs are ignored, unexpected partition states are skipped, missing
  colors use dummy registers, and an impossible empty spill selection falls
  back to the list head.
- Linked-list snapshots, alias traversal, and `nodeOrder` retain explicit
  graph-derived fuel.  This is observationally identical on allocator-built
  acyclic state and terminates on malformed cycles.
- The source's diagnostic print when an unspillable node is selected remains
  omitted; it does not affect allocation state or order.
- Inactive debugging helpers (`name_of_*`, invariant checks, and commented
  allocation tracing) remain omitted.
- Mutable OCaml records and physical identity remain represented by array
  indices in `StateM`; this is the established runtime model, not an output
  difference.

## Integration

- No import or integration change is needed.  `Regalloc` already imports
  `LCC.Backend.IRC`.
- No broad/root build was run because the coordinated baseline has an
  unrelated pre-existing `Elab` totalization failure.
