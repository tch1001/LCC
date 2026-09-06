# X86 Asmgen proofs

The integer-division instruction proofs now consume the public verified
`I32.divmodu2`, `I32.divmods2`, `I64.divmodu2`, and `I64.divmods2` definitions
and their corresponding CompCert lemmas from `LCC.Lib.Integers`. The private
duplicate two-word division models and their local reconstruction proofs were
removed from `Asmgenproof1.lean`; `exec_pdivl`, `exec_pidivl`, `exec_pdivq`,
and `exec_pidivq` retain the same theorem statements and behavior.

Verified with:

```text
lake env lean -DwarningAsError=true LCC/X86/Asmgenproof1.lean
lake build LCC.X86.Asmgenproof1
```
