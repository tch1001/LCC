# Wave 133 — Debug runtime bridge

Final parent integration: Runtime is root-exported and called by Pipeline. A concrete target factory is installed. GNU decl-file references use the actual first-use printer table, not sorted collector order. Dwarfgen continues the collector ID supply, and DWARF printing consumes the assembly label supply. The strengthened GNU smoke requires function/parameter/local DIEs and passes; source-copy comments and Diab remain incomplete.

Label: `DebugBridge`

## Scope

Added only `LCC/Debug/Runtime.lean`.  Existing collector, DWARF, printer,
pipeline, and root-import modules were not edited.

## Usable interface

- `Runtime.printerConfig frontend printerAtoms base` binds `PrintAsmaux.Config`
  to the retained `C2C.State`: C2C atom metadata, sections, locations,
  relocation policy, and debug/source-printing flags.  `printerAtoms` stays
  explicit because Asm expansion can intern helper names after C2C.
- `Runtime.assemblyConfig` additionally selects the requested DWARF version.
- `Runtime.expandAndRender generation frontend printerAtoms base program`
  carries `frontend.debugState` through `Asmexpand.expand_programWithDebug`
  using `frontend.debugImplementation`, then emits assembly from the resulting
  post-expansion collector.  Expansion and generation errors remain distinct.
  It consumes the collector initialized by the frontend and never calls
  `DebugInformation.init` or otherwise resets `file_name`, `all_files`,
  declarations, cleanup effects, or C2C effects.
- `Runtime.renderExpandedProgram` is the narrower entry point when a caller
  already has an expanded `Asm.program` and its post-expansion collector.
  `option_S` / `option_dasm` remain functional: the printer emits its normal
  location directives, but this pure boundary supplies no source-file contents,
  so copied source-comment lines are absent.  Source loading remains a separate
  optional IO adapter concern and does not affect DWARF correctness.
- `Runtime.naming`, `Runtime.sectionOfAtom`, and `Runtime.textSection` derive
  the generator callbacks from the exact printer configuration used for final
  output; user section names stay raw as in `PrintAsm.ml`.
- `Runtime.gnuTarget` derives GNU source-file numbers from the collector's
  sorted `all_files`, matching the `.file` order emitted by
  `PrintAsm.print_gnu_files`.

## Hard boundaries

- `Dwarfgen.Configuration` and the architecture-dependent parts of
  `Dwarfgen.Target` remain required inputs.  They include C type spelling,
  integer/float sizes, stack-offset conversion, and target source-location
  rules; none can be inferred safely from `C2C.State`.
- GNU emission is coherent from the retained frontend state when the caller
  uses `expandAndRender`: scope/live-range/stack events come from the real
  Asm expansion, and symbol/function/printed-label addresses come from
  `DebugToAsm`'s real printer metadata pass.  No address or scope range is
  synthesized.
- Diab emission is exposed only as a pass-through to the existing adapter.
  Its section-start/end, line/debug-start, and per-section file-number tables
  require target-epilogue callbacks that are not present at this boundary.
  If an upstream target runtime has not populated those tables,
  `Dwarfgen` returns its existing precise missing-table error; this module
  does not invent labels.
- The executable pipeline must pass the same post-C2C atom table used by the
  assembly printer (currently its expander-extended table) and install matching
  `CompilerOptions` / `InternStringOracle` instances.
- `PrintAsmaux.Config.system` and other target/driver scalar fields are retained
  from the supplied base configuration.  This module does not reconstruct the
  driver's `Configuration.Config`.

## Validation

- `lake env lean -DwarningAsError=true LCC/Debug/Runtime.lean` passes.
- `flock /tmp/lcc-wave133-build.lock ~/.elan/bin/lake build
  LCC.Debug.Runtime` passes all 91 focused jobs.  Replayed `Cutil` linter
  warnings and `AisAnnot` informational output are pre-existing; the new
  module builds cleanly.
