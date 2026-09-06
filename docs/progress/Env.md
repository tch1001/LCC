# `LCC.Cparser.Env`

The environment's anonymous-member lookup is now total and warning-as-error
clean.  `find_member` keeps its OCaml-compatible public signature and access
path order, while its two mutually recursive workers consume explicit fuel.
The fuel is derived from the input member list and every composite member list
stored in the finite `env_tag` tree, so well-formed environments have enough
fuel for the complete search and malformed cyclic environments terminate.

The remainder of this module is the existing executable environment port:
identifier/tag/typedef/enum lookup and insertion, scope handling, and the
`Except`-based error boundary.  It is still an executable OCaml-glue port, not
a new semantic proof of C typing or environment well-formedness.

Checked with:

```text
lake env lean -DwarningAsError=true LCC/Cparser/Env.lean
```
