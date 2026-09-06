# CBuiltins

Ported `/home/degen2/lcc/x86/CBuiltins.ml` to `LCC/X86/CBuiltins.lean`.

The module is standalone under `LCC.CBuiltins` and uses the existing
`LCC.C.typ` and `LCC.C.builtins` structures. It preserves the x86
`__builtin_va_list` typedef, all ten processor-dependent builtin function
declarations, the target-dependent `va_list` metadata, and
`asm_mem_argument`.

`Archi.ptr64` and `Archi.win64` are used explicitly. The current target is
x86-64 System V (`ptr64 = true`, `win64 = false`), so the selected `va_list`
representation is an array of three unsigned-long words and is not scalar.
The 32-bit and Win64 branches remain represented in the definition to mirror
the OCaml source.

The existing equivalent declarations embedded in `LCC/Cfrontend/C2C.lean`
were not edited. This module is imported by `LCC.lean` but is not wired into
the active C2C implementation, preserving that agent's ownership boundary.

Validation: run

```text
lake env lean -DwarningAsError=true LCC/X86/CBuiltins.lean
```
