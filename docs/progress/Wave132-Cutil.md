# Wave 132 — Cutil

Audited `LCC/Cparser/Cutil.lean` against `/home/degen2/lcc/cparser/Cutil.ml`,
with `Env.lean`, `Machine.lean`, and the existing Cutil progress note as the
local dependency context.

## Completed

- Preserved the pre-existing `argument_conversion` correction that returns
  the original non-array/non-function type and added a typedef-preservation
  guard for it.
- Restored sorted-set behavior for `add_attributes`; merging sorted attribute
  lists now follows the ordering assumed by CompCert.
- Replaced the approximate custom-attribute classes with the exact immutable
  counterpart of CompCert's registered `GCC.attributes` table, including
  underscore-name normalization.
- Ported the source layout helpers `alignof_struct_union`, `sizeof_union`,
  `sizeof_layout_struct`, `sizeof_struct`, and `struct_layout`.
- `composite_info_def` and `offsetof` now account for packed field alignment,
  minimum struct alignment, explicit alignment precedence, bitfield storage
  units, zero-width bitfields, unions, and terminal flexible-array members.
- Added focused compile-time guards for attribute order/classification,
  adjacent and zero-width bitfields, packed structs, packed unions, flexible
  arrays, anonymous-member paths/offsets, and typedef-preserving argument
  conversion.

## Validation

- `~/.elan/bin/lake env lean LCC/Cparser/Cutil.lean` — passes; only the
  module's pre-existing unused-pattern warnings remain.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Cparser.Cutil`
  — passes (5 jobs); same pre-existing warnings.
- `git diff --check -- LCC/Cparser/Cutil.lean` — passes.
- Escape scan finds no `sorry`, custom axiom, `unsafe`, `partial`,
  `native_decide`, or `bv_decide` in the assigned module.

## Integration notes

- `LCC/Cfrontend/C2C.lean` has an existing debug guard whose inner test
  composite expects size 12. Correct CompCert bitfield packing makes that
  source composite size 8 (the two adjacent bitfields share one 4-byte
  storage unit), so the C2C owner must update that external guard when
  integrating the rebuilt Cutil artifact.
- `declare_attribute` and `declare_attributes` remain pure no-ops by the
  existing Lean design. `class_of_attribute` now covers the complete fixed
  GCC registration table, but arbitrary runtime attribute registration still
  has no stateful Lean counterpart.
- No root import, Elab, C2C, lakefile, README, or shared progress file was
  changed.
