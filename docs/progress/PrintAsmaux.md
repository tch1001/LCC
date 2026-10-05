# PrintAsmaux

The assembly-printer auxiliary routines are now total.  Recursive builtin
argument rendering is structurally defined, while the annotation, inline-asm,
and AisAnnot template splitters use input-derived fuel.  Their delimiter
recognition and fragment ordering remain unchanged.

Filename bookkeeping now also preserves `Fileinfo.ml`'s Diab debug path:
`last_file` is reset with the filename table, and `print_file_line_d2` registers
new files without GNU `.file`, then emits `.d2file` only when the source file
changes followed by `.d2line` for each enabled location.  Caller-supplied
source contents and immutable `Printlines` cursors reproduce source-line
copying without adding filesystem IO; missing source contents remain silent.

`PrintAsm.renderProgramWithSources` is the public pure whole-program boundary.
It accepts `List (String × String)` source contents (newest binding first),
initializes `PState.source_files`, and leaves the existing rendering APIs
unchanged.  Focused whole-program guards cover `option_S`, `option_dasm`, a
duplicate filename whose newest binding wins, and the missing-source path.
They also pin the observable `PrintAsm.ml` / `Fileinfo.ml` order: function
symbol, first-use `.file`, `.loc`, copied source comment, then
`.cfi_startproc`.  The active x86 `PrintAsm` target uses GNU locations; Diab
`.d2file` / `.d2line` behavior remains covered at the Fileinfo boundary.

Pipeline forwarding remains external: `Pipeline` does not yet pass
`option_S` / `option_dasm` or source contents into this API, so this is not
claimed as driver-wired.

Printer configuration now carries `Configuration.system`; the
`.note.GNU-stack` marker is emitted for Linux and BSD only, and is absent on
macOS, Cygwin, and unsupported systems as in `PrintAsmaux.ml`.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Backend/PrintAsmaux.lean
lake env lean -DwarningAsError=true LCC/Backend/PrintAsm.lean
lake build LCC.Backend.Fileinfo
```
