# Pure compiler dump trace

Status: implemented as a disjoint module; not yet imported by the executable
driver because this slice was constrained not to edit `Pipeline.lean` or
`LCC.lean`.

## What is implemented

`LCC/Driver/CompilerTrace.lean` is a pure counterpart of the extraction
printer hooks in `driver/Compiler.v`. It runs the same passes, option tests,
and oracle-dependent functions once, in the same order, and records the
actual typed values passed to:

1. `print_Clight`;
2. `print_Cminor`;
3. `print_RTL 0` through `print_RTL 8`;
4. `print_LTL`;
5. `print_Mach`.

The main APIs are:

```lean
CompilerTrace.transf_c_program : Csyntax.program → CompilerTrace.Run Asm.program
CompilerTrace.Run.events       : Run A → List CompilerTrace.Event
CompilerTrace.Run.outcome      : Run A → Res A
CompilerTrace.Run.artifacts    : RenderConfig → Run A → List Artifact
CompilerTrace.renderEvents     : RenderConfig → List Event → List Artifact
CompilerTrace.Destinations.forSource : Clflags → String → Destinations
```

`Event` is heterogeneous and typed: its constructors carry a
`Clight.program`, `Cminor.program`, numbered `RTL.program`, `LTL.program`, or
`Mach.program`. The writer keeps events beside `Res`, so dumps reached before
a later pass error remain observable, as files already written by the OCaml
hooks would be.

Rendering uses the existing pure `PrintClight`, `PrintCminor`, `PrintRTL`,
`PrintLTL`, and `PrintMach` APIs. `RenderConfig` makes the atom resolver,
Clight temporary resolver, static-symbol predicate, Clight literal mode,
Clight version, and all five destination bases explicit. Disabled
destinations do not render text. RTL artifacts use the source filename rule
`<rtl-base>.<pass>`. `Destinations.forSource` is the pure equivalent of the
five `Driver.ml` `set_dest` calls and yields `.light.c`, `.cm`, `.rtl.<n>`,
`.ltl`, and `.mach` names through `Driveraux.output_filename`.

No filesystem or other `IO` operation occurs in the module.

## Verification boundary

The four projection theorems end in:

```lean
CompilerTrace.transf_c_program_outcome :
  (CompilerTrace.transf_c_program program).outcome =
    Compiler.transf_c_program program
```

The theorem is polymorphic in the same compiler options and seven backend
oracles (plus the existing printer instance on the right). Therefore the
trace path reuses `Compiler.transf_c_program_correct`; it does not duplicate
the pass-correctness or semantic-preservation proof.

Focused checks:

```text
lake env lean -DwarningAsError=true LCC/Driver/CompilerTrace.lean
lake build LCC.Driver.CompilerTrace
```

## Remaining driver wiring

The only unavoidable remaining work is effectful integration in the files
excluded from this slice:

1. `Pipeline.compile_csyntax` must call
   `CompilerTrace.transf_c_program` instead of the untraced composition and
   project `.outcome` before its existing one-time `Asmexpand.expand_program`.
2. It must construct `RenderConfig` from the unit's `Atoms.Table`, C2C
   declaration metadata, flags, and source name.
3. The `IO` layer must write `run.artifacts config` to their explicit
   filenames. That is where filesystem errors and overwrite policy belong.
4. `LCC.lean` may import the module when the public root API is updated.

Until those small wiring changes are made, the executable still follows the
limitation documented in `Pipeline.lean`; the pure trace and exact artifacts
needed to remove it are now available without changing any dirty/shared file.
