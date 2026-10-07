# Wave 134 — Pragmas

Assigned implementation scope: `LCC/Cfrontend/CPragmas.lean` and
`LCC/Cfrontend/C2C.lean`.  The prompt's original `LCC/Cparser/C2C.lean` path
was corrected to the active frontend module.

## Changes

- Added focused guards for case-insensitive valid callee-save register names,
  unknown names, recognized caller-save names, accumulation order, and reset.
- Added `C2C.PragmaMetadata` and `C2C.State.pragmaMetadata`.  The completed
  frontend state now exposes a narrow immutable per-unit handoff containing
  the exact pragma-derived register list, without mutable global state.
- Added `C2C.resetPragmaReservations` at `convertProgram` entry.  Reusing a C2C
  state for another compilation unit no longer leaks reservations from the
  previous unit, matching upstream `Frontend.parse_c_file` calling
  `CPragmas.reset ()` before each parse.
- Added a C2C guard that starts with a stale reservation, processes two valid
  pragmas in one unit, confirms source-compatible reverse accumulation, then
  translates a second empty unit and confirms empty metadata.
- Coordinated with the Wave134 Attributes worker at the shared C2C ownership
  boundary: `C2C.State.attributeRegistry` now defaults to the frontend registry,
  typedef conversion uses it, and `projFunTypeIn` exposes the registry-aware
  pure projection while preserving the legacy `projFunType` wrapper.  A guard
  confirms a caller override changes aligned-array attribute placement.

## Parent Wiring

`FrontendHook.Translation` already retains `c2cState`, so no change is needed
there to preserve the metadata.  In both `Pipeline.compile_csyntaxTrace` and
`Pipeline.compile_csyntaxProfile`, install the per-unit allocator oracle before
calling the compiler:

```lean
let allocatorConfig : IRC.Config :=
  { reserved_registers :=
      translation.c2cState.pragmaMetadata.reserved_registers }
letI : Allocation.RegallocOracle :=
  ⟨Regalloc.regalloc_with_config allocatorConfig⟩
```

The cleanest parent-owned signature change is to pass `IRC.Config` (or the full
`C2C.State`) into those two helpers from `compileCFile`, where `translation` is
already available.  This local instance must shadow the global default oracle
for both traced and profiled paths; the verified `Allocation.check_function`
boundary remains unchanged.

The metadata-to-config conversion intentionally lives at this backend-aware
call site.  Importing `Backend.IRC` into `Cfrontend.C2C` would reverse the
frontend/backend dependency and force allocator internals into every C2C user.

## Validation

- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake env lean
  -DwarningAsError=true LCC/Cfrontend/CPragmas.lean` — passed.
- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake env lean
  -DwarningAsError=true LCC/Cfrontend/C2C.lean` — passed.
- `flock /tmp/lcc-wave134-build.lock ~/.elan/bin/lake build
  LCC.Cfrontend.CPragmas LCC.Cfrontend.C2C` — passed the pragma checkpoint
  (59 jobs); existing `Cutil` linter warnings and `AisAnnot` informational
  output were replayed.  After the coordinated registry field/API change, the
  explicit warnings-as-errors C2C source check above passed again; a repeat
  broader/native build was deferred under the shared FSetAVLplus build hold.
- `git diff --check` on the two assigned modules and this receipt — passed.
- Scoped scan found no `sorry`, custom axioms, `native_decide`, `bv_decide`,
  `unsafe`, or proof escapes.

## Remaining Gap

- Parent-owned `FrontendHook` already preserves the completed `c2cState`.
- Parent-owned `FrontendHook` must seed
  `attributeRegistry := elabState.attributeRegistry` in its C2C initial state so
  custom declarations used during elaboration remain active during C2C.
- Parent-owned `Pipeline` still needs the local configured allocator oracle
  described above in both trace and profile paths.  Until that wiring lands,
  compiler execution continues to use the global empty/default register
  reservation configuration.
- The registry overlap was coordinated directly: the Attributes worker owns
  `Cutil`/`Elab`/`Checks` and confirmed it will not edit `C2C`.
