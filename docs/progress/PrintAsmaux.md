# PrintAsmaux

The assembly-printer auxiliary routines are now total.  Recursive builtin
argument rendering is structurally defined, while the annotation, inline-asm,
and AisAnnot template splitters use input-derived fuel.  Their delimiter
recognition and fragment ordering remain unchanged.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Backend/PrintAsmaux.lean
```
