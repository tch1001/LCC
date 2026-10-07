# Wave 134 — Attributes

## Scope

Owned files: `LCC/Cparser/Cutil.lean`, `LCC/Cparser/Elab.lean`, and
`LCC/Cparser/Checks.lean`.  C2C registry work was coordinated directly with
the Wave 134 Pragma worker; this worker did not edit C2C.  No frontend-hook,
pipeline, root-progress, or aggregate import files were changed.

## Changes

- Added `frontend_attribute_declarations` and
  `frontend_attribute_registry`, exactly matching the six declarations made by
  upstream `Frontend.init` through `C2C.attributes`: `packed`, `noreturn`,
  `noinline`, `aligned`, `section`, and `unused` with their source classes.
- Changed the stateless `class_of_attribute` and `add_attributes_type`
  wrappers to use that frontend registry.  The larger GCC table remains
  available explicitly as `builtin_attribute_registry`.
- Added `ElabState.attributeRegistry`, defaulting to the exact frontend
  registry, and `setAttributeRegistry` for immutable per-run replacement.
  `reset` deliberately preserves it, matching the source process-wide table's
  lifetime across files without introducing global mutation.
- Threaded the state registry through all direct Elab classification and
  classification-sensitive placement sites: non-type attribute extraction,
  struct/name definition partitioning, typedef validation, declarator and
  definition attribute attachment, member access, and synthetic `noreturn`
  attachment.
- Preserved the public stateless `get_nontype_attrs` entry point and added
  `get_nontype_attrs_in` for explicit registries.
- Added `Checks.CheckConfig.attributeRegistry`; unknown-attribute traversal now
  classifies every declaration, function, field, typedef, enum, expression,
  and local with `class_of_attribute_in`.  `Elab.elab_file` passes its current
  registry into the check config, closing the post-Elab warning mismatch.
- Added focused guards for exact frontend classes, normalized names, unknown
  names, frontend-vs-GCC array placement, and a state-installed custom
  attribute controlling array placement while an unrelated spelling remains
  unknown.  The Checks guard verifies that a per-run registered name is
  accepted while an unregistered name still emits exactly one warning.
- Coordinated C2C state wiring with Pragma worker
  `01a117d2-2a90-7db0-a841-ed3845ebf30b`.  Their owned change adds
  `C2C.State.attributeRegistry`, uses it in the two classification-sensitive
  type-attachment paths and function-type projection, preserves a default
  compatibility wrapper, and adds an aligned-array override guard.

## Validation

- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build LCC.Cparser.Cutil LCC.Cparser.Elab`
  — passes (33 jobs).  Output contains only pre-existing Cutil/Checks unused-
  variable linter warnings.
- A later targeted `Checks`/`Elab` build was attempted once while shared
  foundational proof work was live.  It reached `Checks.lean` and found a
  local test-fixture record error (`decl` is inductive); the fixture was
  corrected to `.mk`.  Per parent coordination, the build was not repeated
  against the changing dependency tree.  The new Checks guard therefore
  awaits parent aggregate validation.
- The Pragma worker reports
  `lake env lean -DwarningAsError=true LCC/Cfrontend/C2C.lean` passing for the
  coordinated C2C slice under the shared build lock.
- The successful module builds execute the Cutil and Elab `#guard` checks.
- `git diff --check` passes for this worker's assigned source files.
- Assigned-file scan finds no `sorry`, custom axioms, `unsafe`, `partial`,
  `native_decide`, or `bv_decide` additions.

## Parent Integration

- Seed C2C from the returned Elab state in `FrontendHook` and equivalent
  parent-owned entry points:
  `{ flags, attributeRegistry := elabState.attributeRegistry, debugState := ... }`.
  This is the remaining handoff needed for per-run extensions and overrides;
  default entry points already agree on `frontend_attribute_registry`.
- Run the parent aggregate build after the foundational FSetAVLplus proof work
  is green.  Do not treat the earlier source-local successes as aggregate
  validation.

## Remaining Gap

The registry is threaded through Cutil defaults, Elab classification and
placement, post-Elab unknown-attribute checks, and the coordinated C2C state.
Only the parent-owned frontend handoff and aggregate validation remain.
