# PrintAsmaux

The assembly-printer auxiliary routines are now total.  Recursive builtin
argument rendering is structurally defined, while the annotation, inline-asm,
and AisAnnot template splitters use input-derived fuel.  Their delimiter
recognition and fragment ordering remain unchanged.

Filename bookkeeping now also preserves `Fileinfo.ml`'s Diab debug path:
`last_file` is reset with the filename table, and `print_file_line_d2` registers
new files without GNU `.file`, then emits `.d2file` only when the source file
changes followed by `.d2line` for each enabled location.  Source-line copying
remains outside this IO-free port.

Printer configuration now carries `Configuration.system`; the
`.note.GNU-stack` marker is emitted for Linux and BSD only, and is absent on
macOS, Cygwin, and unsupported systems as in `PrintAsmaux.ml`.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Backend/PrintAsmaux.lean
```
