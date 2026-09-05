# Archi module and marker cleanup (2026-09-05)

Structural cleanup only — no semantic changes, no new axioms. Closes every
`TODO(archi)`, `TODO(maps)`, `TODO(integers)`, `TODO(coqlib)` marker.

## New module: `LCC/X86/Archi.lean` (`LCC.X86.Archi`, namespace `LCC.Archi`)

Port of `x86_64/Archi.v`. Imports only `LCC.Lib.Positive`, so it sits below
`LCC.Lib.Integers`, `LCC.Lib.Floats` and `LCC.Common.AST` without cycles.

| `Archi.v` | `LCC.Archi` | Moved from |
|---|---|---|
| `ptr64 := true` | `ptr64` | `LCC/Common/AST.lean` |
| `big_endian := false` | `big_endian` | `LCC/Common/Memdata.lean` |
| `align_int64 := 8`, `align_float64 := 8` | same | `LCC/Common/Memdata.lean` |
| `splitlong := negb ptr64`, `splitlong_ptr32` | same | `LCC/X86/Machregs.lean` |
| `default_nan_64/32`, `choose_nan_64/32` | same | `LCC/Lib/Floats.lean` |
| `choose_nan_64_idem`, `choose_nan_32_idem` | same (`rfl`) | new |
| `fma_order`, `fma_invalid_mul_is_nan`, `float_of_single_preserves_sNaN`, `float_conversion_default_nan` | same | `LCC/Lib/Floats.lean` |
| `Parameter win64` | `win64 := false` (SysV ABI; a `def`, not an axiom) | `LCC/X86/Machregs.lean` |

`LCC.Pos.iterXO` (the `iter_nat n _ xO xH` payload builder) moved from
`LCC/Lib/Floats.lean` to `LCC/X86/Archi.lean` because the default NaN
payloads need it. All old copies were deleted; every `LCC.Archi.*` and
`LCC.Pos.iterXO` name resolves as before, so no downstream file changed.

`Global Opaque` has no counterpart; proofs unfold these constants as before.

## Other moves

- `Ptrofs := BitVec 64` — `LCC/Common/AST.lean` → `LCC/Lib/Integers.lean`
  (next to `Int64`; closes `TODO(archi)` at AST.lean:43).
- `PTree.of_list`, `in_of_list`, `of_list_dom`, `of_list_unique`,
  `of_list_norepet`, `of_list_elements` (+ private `foldl_set_*` helpers) —
  `LCC/Common/AST.lean` → `LCC/Lib/Maps.lean` (end of `namespace PTree`;
  closes `TODO(maps)`). Still `LCC.PTree.*`.
- `Zdivide_dec` instance — `LCC/Common/Memory.lean` → `LCC/Lib/Coqlib.lean`
  (new "Definitions and theorems over the type `Z`" section; closes
  `TODO(coqlib)`).
- The empty `I32` gap section in `LCC/Common/Values.lean` (its contents had
  already moved to Integers.lean) was deleted (closes `TODO(integers)`).

## Imports

- `LCC/Common/AST.lean` and `LCC/Lib/Floats.lean` now `import LCC.X86.Archi`.
- `LCC.lean` was **not** edited. Add, before `import LCC.Lib.Integers`
  (line 18) — or anywhere before `import LCC.Common.AST`:

  ```lean
  import LCC.X86.Archi
  ```

  (It is already reachable transitively through `LCC.Common.AST`, so the
  build is complete without it; the line only makes the root module list
  explicit.)

## Verification

- `lake build` of the edited modules, then full `lake build`: green.
- `#print axioms LCC.Compiler.transf_c_program_correct`:
  `[propext, Classical.choice, Quot.sound]`.
