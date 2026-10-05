# Wave 132 — PrintAsm

## Scope

- Owned module: `LCC/Backend/PrintAsm.lean`.
- Source audit: `/home/degen2/lcc/backend/PrintAsm.ml`.
- Existing variable `.globl` tab and variable-section indentation fixes were
  already present and were preserved.
- Concurrent per-render target-selection edits in `PrintAsm.lean` were also
  preserved; this wave did not edit `TargetPrinter` or any debug module.

## Completed slice

CompCert's whole-program `print_program` does not invoke debug generation as a
zero-argument action.  It supplies two target-sensitive arguments:

1. the local `atom_to_s` resolver, which returns a raw `Section_user` name,
   otherwise the target-rendered first atom section, and defaults to the
   target text section; and
2. the target spelling of `Section_text`.

The Lean printer previously exposed only an already-generated `PM Unit` hook,
so those source effects were unavailable at the printer boundary.  This wave
adds `DebugGenerationHook`, `print_program_with_debug_generation`, and
`renderProgramWithDebugGeneration`.  Existing `DebugHook`,
`print_program_with_files`, `print_program_with`, and all pure render APIs keep
their signatures and delegate through the new source-shaped path.

The resolver reconstructs the first-section view from the existing split
`Config.fun_sections` and `Config.var_section` oracles.  Function text takes
precedence, variable section is next, and an atom absent from both uses
`Section_text`.  User sections return their raw names exactly as
`backend/PrintAsm.ml`; other sections use the selected target and
`option_fcommon`.

## Guards

Kernel-evaluated guards cover:

- raw user-section, rendered standard-section, missing-atom, and explicit text
  section spellings passed to the hook;
- hook execution after GNU file enumeration;
- preservation of hook label-state effects;
- final filename/file-buffer cleanup while retaining caller source contents;
- complete suppression of the hook and its effects when `option_g = false`.

## Validation

- `~/.elan/bin/lake env lean -DwarningAsError=true LCC/Backend/PrintAsm.lean`
  — passed.
- `flock /tmp/lcc-wave132-build.lock ~/.elan/bin/lake build LCC.Backend.PrintAsm`
  — passed, 54 jobs.
- `git diff --check -- LCC/Backend/PrintAsm.lean` — passed.
- Escape scan for `sorry`, custom axioms, `native_decide`, `bv_decide`,
  `unsafe`, and `partial def` in the owned module — clean.

## Integration note

The existing debug adapters continue to use the compatible pre-generated
`DebugHook`.  A later owner may opt into `DebugGenerationHook` to perform
generation at the source-shaped whole-program callback boundary; no debug
module or root import change is required for this module to build.
