# Elaboration proof lane

## 2026-12-14 • Shared typed C observation

`LCC.Cparser.CSemantics.evalProgram : C.program → Option Int32` observes
the unique default-storage `int main(void)` returning an integer. This
standalone module provides the C-tree interface for Elab, C-to-C and C2C
proofs. It does not alter the production frontend.

* Variables are stamped. Reading an uninitialized local or assigning to an
  undeclared stamp fails. Automatic int declarations may have pure initializers.
  Hoisted locals must be uninitialized. Binding scopes rely on globally fresh
  stamps and well-scoped references, as in Elab. The evaluator retains
  inaccessible stamps on block exit.
* Pure int expressions use CompCert's signed 32-bit operations. Division by zero,
  signed division overflow and out-of-range shift counts produce no result.
  Unchosen operands of short-circuit operators and conditionals are not evaluated.
* Skip, sequencing, blocks, declarations, bare assignments, expression statements,
  conditionals and returns are supported. A return skips the rest of a sequence.
  Other function definitions and non-main extern declarations can be present.
  There are no calls, global accesses, observable events, volatile accesses,
  loops or pointers on a supported execution path. Unsupported operations on
  the path produce no result. This observation alone is neither a type checker
  nor a proof about CompCert Csem.
* The tests at `tests/CSemantics.lean` parse real C, invoke `Elab.elab_file`
  with the driver's builtin environment and run `FrontendHook.transformWithDebug`.
  All 13 checks passed for both endpoints, including shadowing, implicit main
  return, short-circuiting, undefined operations and unsupported paths.

Build using `lake build LCC.Cparser.CSemantics` and run
`lake env lean tests/CSemantics.lean`. The next step is a declarative
Cabs-to-C typing and binding relation, a checked executable translation
validator, and proofs relating their observations for the supported fragment.
