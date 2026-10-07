# Wave 133 — IRC Reserved Registers

Scope: `LCC/Backend/IRC.lean` only.

## Completed

- Added immutable `IRC.Config` with `reserved_registers` and safe
  `IRC.defaultConfig` value `[]`; no global mutable allocator state was added.
- Ported `IRC.remove_reserved` from `backend/IRC.ml` as explicit list filtering.
  Its optional reservation argument defaults to `[]`, preserving direct-call
  behavior.
- Added `IRC.initWithConfig`, which filters all four preferred/remaining
  register pools before deriving available counts and the allocatable-register
  list. Existing `IRC.init costs` remains unchanged and delegates to the empty
  default configuration.
- Added deterministic selection guards for preferred integer (`AX`), remaining
  integer (`BX`), and preferred floating-point (`X0`) registers. Each guard
  makes the reserved register the only conflict-free candidate and checks that
  `find_reg` returns `none` instead of allocating it.

## Integration Boundary

- The pragma/parser pipeline is not wired by this change. A parent integration
  can pass its explicit reserved-register list through
  `IRC.initWithConfig { reserved_registers := registers } costs`.
- `Regalloc.find_coloring` still calls `IRC.init`, so compiler behavior remains
  unchanged until that parent-owned call site is deliberately wired.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Backend/IRC.lean`
  — passed.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Backend.IRC`
  — passed, 41 jobs.
- `git diff --check -- LCC/Backend/IRC.lean
  docs/progress/Wave133-IRCReserved.md` — passed.
- Scoped scan found no `sorry`, custom axioms, `native_decide`, `bv_decide`,
  `unsafe`, or new partial definitions.
