# Wave 133 — Cutil Attributes

Audited `LCC/Cparser/Cutil.lean` against `cparser/Cutil.ml`,
`cparser/Cutil.mli`, `driver/Frontend.ml`, `cparser/GCC.ml`, and the Lean
`Elab`, `Checks`, `GCC`, and `C2C` call sites.

## Finding

- OCaml starts with an empty mutable `attr_class` hash table.
  `declare_attribute(s)` normalizes names and replaces earlier entries.
- `Frontend.init` registers `C2C.attributes`, not `GCC.attributes`.  This makes
  `aligned` a name attribute, `noreturn` and `noinline` function attributes,
  and `section` and `unused` object attributes.
- The pre-Wave-133 Lean implementation made both declaration functions no-ops
  and classified against a fixed copy of `GCC.attributes`.  Consequently the
  default Lean behavior intentionally remains useful for existing callers but
  does not reproduce the initialized CompCert frontend for the five classes
  above, and reports `noinline` as unknown.

## Completed

- Added the immutable `attribute_registry` and its empty value.
- Replaced the unused `Unit` no-ops with pure `declare_attribute` and
  `declare_attributes` updates.  Registration normalizes underscore-wrapped
  names, and later entries win as in OCaml `Hashtbl.replace`.
- Added `class_of_attribute_in` and `attr_array_applicable_in` for explicit
  registry-based classification.
- Materialized the previous fixed GCC table as
  `builtin_attribute_declarations` / `builtin_attribute_registry`.
  The existing one-argument `class_of_attribute` keeps exactly those legacy
  defaults, so current `Elab` and `Checks` callers do not change behavior.
- Added `add_attributes_type_in`; the existing `add_attributes_type` remains a
  wrapper using the legacy builtin registry.
- Added compile-time guards for empty-registry behavior, normalized lookup,
  replacement order, C2C-style `noinline`, and the observable difference in
  array attribute placement when `aligned` is overridden from type to name.

## API Changes

- `declare_attribute` now has type
  `attribute_registry → String → attribute_class → attribute_registry`.
- `declare_attributes` now has type
  `attribute_registry → List (String × attribute_class) → attribute_registry`.
- New APIs: `empty_attribute_registry`, `builtin_attribute_declarations`,
  `builtin_attribute_registry`, `class_of_attribute_in`,
  `attr_array_applicable_in`, and `add_attributes_type_in`.
- No Lean call site used the former declaration no-ops.  Existing
  `class_of_attribute` and `add_attributes_type` signatures are preserved.

## Parent Integration Requirements

Exact OCaml frontend behavior requires explicit state threading outside this
owned file:

1. Construct the frontend registry with
   `Cutil.declare_attributes Cutil.empty_attribute_registry C2C.attributes`.
   Starting from `builtin_attribute_registry` preserves the larger legacy GCC
   set and applies C2C overrides, but is not the exact OCaml initialization.
2. Add the registry to `Elab.ElabState` (or pass it explicitly) and use
   `class_of_attribute_in` in `get_nontype_attrs`, definition-attribute
   partitioning, and typedef validation.
3. Add the same registry to `Checks.CheckConfig` and use it for unknown-
   attribute diagnostics; `Elab.elab_file` must copy its registry into that
   config.
4. Replace classification-sensitive `add_attributes_type` calls with
   `add_attributes_type_in`.  In particular, `aligned` changes whether an
   attribute on an array is attached to the array or pushed to its element.
5. For complete typedef/array fidelity, add and thread registry-aware variants
   through `unroll` and the Cutil operations that call it.  The current change
   deliberately does not broaden into that foundational refactor.

Until those caller changes land, the compiler retains the Wave-132 fixed GCC
classification by design.

## Validation

- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build LCC.Cparser.Cutil`
  — passes (5 jobs); only the module's pre-existing unused-variable warnings.
- `git diff --check -- LCC/Cparser/Cutil.lean` — passes.
- Assigned-module scan finds no `sorry`, custom axiom, `unsafe`, `partial`,
  `native_decide`, or `bv_decide`.

