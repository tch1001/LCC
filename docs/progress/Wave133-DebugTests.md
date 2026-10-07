# Wave 133 — DebugTests

Final parent integration: this characterization became a regression gate. With inlining disabled, GNU tools must find function, parameter and local-variable DIEs. The stronger test exposed a generator-ID collision; seeding from the collector and sharing assembly fresh labels fixed it. The final rebuilt executable passes.

## Scope

Added the focused end-to-end debug-information characterization in
`tests/debug-info-smoke.sh`. No production Lean source, root import, build
file, shared progress file, or existing test was changed.

## Current output

For a source containing a function, parameter, and local variable, the
pre-existing native LCC executable tested during this assignment behaves as
follows:

- `-g0 -S` emits no `.file` or `.loc` directives, and its assembled object has
  no `.debug_info` or `.debug_line` sections;
- `-g -S` emits `.file` and `.loc`, and GCC successfully assembles the result;
- GNU `as` turns those directives into parseable `.debug_info` and
  `.debug_line` sections with a decoded source line table;
- the compile unit identifies its producer as GNU AS and its language as
  assembler, and it contains no `DW_TAG_subprogram`, formal-parameter, or
  local-variable DIEs;
- GCC's `-g -O0` control object for the same source does contain C-level
  function, parameter, and local-variable DIEs.

Thus the tested executable provides assembler-generated source line DWARF,
not CompCert/GCC-level C debug-information parity. Initial source inspection
also found `Pipeline.finish_csyntax` rendering through ordinary
`PrintAsm.renderProgram`; concurrent Wave 133 production integration is
outside this assignment.

## Test behavior

The script always checks the `-g` versus `-g0` assembly directives. When GCC
is available it assembles both LCC outputs and builds a GCC control object.
When available, `readelf` checks `.debug_info`/`.debug_line` presence and
`objdump` checks that the data is decodable, names the source in the line
table, and distinguishes a compile-unit-only result from C-level function
DIEs.

Missing debug sections fail with an explicit `UNSUPPORTED BOUNDARY`
diagnostic; malformed or undecodable DWARF also fails. The known lack of
C-level DIEs is reported as an unsupported boundary while the smoke test
remains green; the script's success message explicitly declines to claim
parity. Missing optional host tools are also reported rather than silently
counted as validation.

## Validation

- `bash -n tests/debug-info-smoke.sh` — passed.
- `bash tests/debug-info-smoke.sh` — passed with GCC, `readelf`, and `objdump`;
  reported assembler-generated line information and no C-level DIE parity.
- no-index `git diff --check` whitespace checks for both new files — passed.

No Lake build applies to this shell-only test addition.

## API and remaining boundary

No API changed. Wiring `LCC.Debug.DebugToAsm` (or the equivalent explicit
collector/generator path) into the active driver is a production integration
task outside this assignment; the smoke test will report a C-level function
DIE if that integration becomes observable in the rebuilt executable.
