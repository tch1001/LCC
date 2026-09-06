# C control-flow analysis port

`LCC.Cparser.Cflow` ports `cparser/Cflow.ml` and its public
`function_returns` interface.

Completed:

- the inflow/outflow domain and all primitive flow transformers;
- sequential composition, nondeterministic branches, loop/break/continue
  handling, switch/case/default reachability, labels, gotos, and bounded
  goto fixpoint iteration;
- conservative detection of standard/custom `noreturn` calls;
- explicit `Config` hooks for constant-expression evaluation and named-type
  unrolling, so the module can be connected to `Ceval`/`Env` when those
  parallel foundation files are integrated;
- default and configurable `function_returns` APIs, with smoke tests for
  fall-through, return, constant loops, and goto labels.

The implementation is unverified OCaml-style diagnostic glue, as in CompCert.
Its recursive analyses are total and use structural fuel; no `partial`,
`unsafe`, axioms, or evaluator escapes are used.
