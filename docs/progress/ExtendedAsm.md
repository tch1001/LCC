# Cparser.ExtendedAsm

`LCC.Cparser.ExtendedAsm` ports `cparser/ExtendedAsm.ml` as a standalone
module.  It lowers GCC extended asm to the CompCert-supported shape:

- at most one `r` output;
- `r` register inputs;
- `m` operands represented by their addresses and x86 memory syntax;
- constant `i`/`n` operands evaluated by `Cparser.Ceval` and substituted into
  the template;
- diagnostics for unsupported constraints, invalid constants, bad clobbers,
  excess outputs, and unknown placeholders.

Constraint recognition preserves OCaml `Str` end-of-line behavior: the final
`$` accepts either string end or the position before `\n`, including the
source regex's otherwise surprising acceptance of trailing text after that
newline.

The public helpers retain the CompCert names `name_of_label`,
`set_label_reg`, `set_label_regpair`, `set_label_mem`, `set_label_const`,
`transf_inputs`, `transf_outputs`, `check_clobbers`,
`rename_placeholders`, and `transf_asm`.  They use the existing pure C AST,
environment, machine, constant-evaluation, and diagnostics representations.

Lean-specific boundary

The OCaml source obtains register and memory services from target modules.  A
`target_hooks` record makes those dependencies explicit.  `x86_hooks` uses
the existing `LCC.Machregsaux` register/scratch services and the x86 formatter
`0(%reg)` corresponding to `CBuiltins.asm_mem_argument`.  The `_with_hooks`
variants allow another target or an independently supplied clobber/memory
service without modifying active modules.

Diagnostics are accumulated by `Diagnostics.Diag`; non-fatal source errors
still produce the OCaml-compatible fallback operands and substitution text,
while configured fatal-error behavior remains controlled by `DiagState`.
Placeholder scanning is implemented with explicit fuel derived from the
template length, so malformed input remains total and no `partial`, `sorry`,
axiom, native decision procedure, or unsafe code is used.

Verification

Focused compilation:

```text
lake env lean -DwarningAsError=true LCC/Cparser/ExtendedAsm.lean
```

The module is imported by `LCC.lean`; its target hooks remain explicit so it
does not depend on the active C2C implementation.
