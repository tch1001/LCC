# TargetPrinter platform systems

The x86 target printer now contains the three `SYSTEM` implementations from
`x86/TargetPrinter.ml`:

- `ELF_System` remains the default Linux/BSD implementation.
- `MacOS_System` implements Darwin symbol prefixes, labels, mergeable string
  and literal sections, Mach-O section names, alignment, and declarations.
- `Cygwin_System` implements COFF section names, `L` labels, `.balign`,
  indirect `.refptr` loads/declarations, and common/local declarations.

`Platform`, `platform_of_string`, `platform_system`, and `sel_target` expose
the source-level dispatch surface.  The existing zero-argument printer API
routes through the selected system; the generated Lean configuration still
has `Configuration.system = "linux"`, so existing ELF output is unchanged.
The parsed driver configuration is not yet threaded into `PrintAsmaux.Config`.

Mach-O user sections emit the segment (`__DATA`/`__TEXT`) before the custom
section name, followed by the regular/pure-instructions attributes in the
same order as `TargetPrinter.ml`.

The OCaml Cygwin implementation stores indirect symbols in a mutable
`StringSet`.  The shared Lean `PState` has no such field, so the Cygwin
epilogue reconstructs the exact `.refptr` names from its emitted `movq` lines,
deduplicates and sorts them, then emits the same declarations.  Unsupported
OCaml `assert false` section cases are totalized as visible assembler comments
instead of introducing an axiom or partial definition.

Verification:

```text
lake env lean -DwarningAsError=true LCC/X86/TargetPrinter.lean
lake build LCC.X86.TargetPrinter
```
