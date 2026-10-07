# Wave 134 proof-boundary audit

Date: 2026-10-08 (Asia/Singapore)

Audited repository: `/home/degen2/lcc/lean-c-compiler`

Upstream reference: `/home/degen2/lcc`, principally `driver/Compiler.v`,
`common/AST.v`, `backend/Allocproof.v`, `backend/Regalloc.ml`, and
`lib/Iteration.v`.

## Repeatable gate

`tools/check-proof-boundary.sh` now performs three checks from live sources:

1. It computes the local transitive import closure rooted at
   `LCC.Driver.Complements` and `LCC.Driver.CompilerTrace`, strips nested Lean
   comments and strings, and rejects `sorry`, `admit`, `sorryAx`, custom
   `axiom`, `opaque`, `unsafe`, `partial def`, `native_decide`, `bv_decide`,
   `Lean.ofReduceBool`, `implemented_by`, and `@[extern]` occurrences.
2. It fails if the theorem/trace closure starts importing the executable
   driver/profile modules, the concrete register-allocation, linearization,
   inlining, selection, and branch-prediction oracle implementations, or
   `Asmexpand`.
3. Under `/tmp/lcc-wave134-build.lock`, it explicitly builds `Compiler`,
   `Complements`, and `CompilerTrace`, then elaborates
   `tests/ProofBoundary.lean`. The test prints the actual axiom dependencies of
   five public boundary theorems, and the shell gate compares the complete
   output with the accepted kernel footprint.

The default is deliberately the authoritative mode. `--scan-only` is
available for lexical/import-boundary development during a concurrently
broken tree; it exits before any build or axiom query and makes that omission
explicit. It never treats stale oleans as a substitute receipt.
The exclusion assertions define the checked theorem boundary; they do not
require CompCert-style extracted heuristics or other unverified glue to acquire
proofs merely to remain executable.

The accepted output is exactly `[propext, Classical.choice, Quot.sound]` for:

- `LCC.Compiler.transf_c_program_correct`;
- `LCC.Compiler.separate_transf_c_program_correct`;
- `LCC.Complements.transf_c_program_preservation`;
- `LCC.Complements.transf_c_program_is_refinement`;
- `LCC.CompilerTrace.transf_c_program_outcome`.

This checks constants used by the proofs. It does not hide the explicit
parameters in the theorem types.

## Verified theorem boundary

The Lean `Compiler.transf_c_program` pass order matches CompCert 3.17
`driver/Compiler.v`: SimplExpr, SimplLocals, Cshmgen, Cminorgen, Selection,
RTLgen, optional Tailcall, Inlining, Renumber, optional Constprop, the second
optional Renumber, optional CSE, optional Deadcode, Unusedglob, Allocation,
Tunneling, Linearize, CleanupLabels, optional Debugvar, Stacking, and Asmgen.
The successful-compilation theorem ends at the pre-expansion `Asm.program` and
states a backward simulation from `Csem.semantics` to `Asm.semantics`, as does
the upstream theorem.

The theorem is explicitly parameterized by `ExternalCalls`,
`Cstrategy.StrategyDecisions`, compiler options/printers, and seven executable
oracle or heuristic interfaces. `ExternalCalls` is proof-bearing: an instance
must supply external-function and inline-assembly relations together with
their `ExtcallProperties`. `StrategyDecisions` supplies decision procedures,
not proofs that either proposition family holds. The remaining oracle classes
carry executable data or functions, not propositions.

The two substantial untrusted backend choices are checked before a successful
result enters the proof chain. `Allocation.transf_function` runs
`Allocation.check_function` on the register allocator's candidate, and
`Allocproof.transf_function_inv` extracts the checker facts used by semantic
preservation. `Linearize.enumerate` rejects duplicates or omitted reachable
nodes; `Linearizeproof.enumerate_complete` and `enumerate_norepet` consume
those checks. Bad or nonterminating heuristics can prevent compilation or harm
performance, but successful unchecked output is not an assumption of the top
theorem.

## Totalization findings

CompCert's `PrimIter` is already a bounded iterator in Coq, with a `10^12`
limit and an `Option` failure result. The Lean `Nat` implementation changes
the recursion representation, not the specification; the associated proofs
cover fuel exhaustion just as upstream does.

The executable OCaml register allocator has a genuinely different
totalization point. `backend/Regalloc.ml` implements `make_parmove` with
ordinary recursive OCaml calls. Lean's `Regalloc.Parmove.run` uses the explicit
bound `2 * (n + 1) * (n + 3) + 1` and returns the current partial state if the
bound reaches zero. There is no theorem that this bound cannot expire.
Additionally, unequal source/destination list lengths are truncated with
`min`, whereas upstream asserts equal lengths. These are executable-oracle
fidelity gaps, not logical axioms: the resulting LTL candidate still has to
pass the verified allocation checker before `Compiler.transf_c_program` can
return it successfully. They can nevertheless cause rejection or divergent
compiler behavior and should not be described as proved source equivalence.

## Timed pipeline review

The ordinary executable path uses the pure `CompilerTrace` pipeline, whose
`transf_c_program_outcome` theorem identifies its result with the verified
`Compiler.transf_c_program`. With `-timings`, `-dalloctrace`, or
`LCC_PROFILE_PASSES=1`, `Pipeline.compileCFile` instead calls
`CompilerProfile.transf_c_program`. That module independently re-spells all
21 pass invocations in the correct CompCert order and reimplements
`transform_partial_program`'s source-order allocation traversal and
`In function <id>:` error wrapping.

The timed path is not presently connected to the pure compiler by a theorem.
There is no analogue of `CompilerTrace.transf_c_program_outcome` for
`CompilerProfile`, and the live Wave 134 path additionally installs the
effectful `RegallocProfile.run` callback in `Config.allocationOracle`.
`CompilerProfile` still runs `Allocation.check_function` on that callback's
candidate, but the whole effectful pass composition and its final `Run.outcome`
are justified only by code review and executable comparisons. The existing
`tests/timings-smoke.sh` compares one generated assembly sample after deleting
the command-line banner; that is useful regression coverage, not a proof of
pipeline equivalence.

The live Pipeline now derives `IRC.Config` from the retained C2C pragma state
and installs the same configured allocation oracle in both pure and profiled
compiler paths. The `-dalloctrace` branch substitutes the single-run
`regalloc_with_trace` callback but still passes its candidate through
`Allocation.check_function`. This is faithful pass/oracle composition and
preserves the checker boundary; the callback and its IO/dump behavior remain
outside the top theorem.

The live attribution fix now has `RegallocProfile.coloring` materialize
`spill_cost_table function` in the `costs` phase, derive
`SpillCosts.get_stats` from that table, and reuse it for graph initialization.
The ordinary allocator was factored through the same table and
`find_coloring_with_costs`. This removes the earlier function-valued
`spill_costs` boundary that could push the table construction into later work;
the source composition and data reuse are now faithful at that boundary.

A broader executable equivalence regression is still warranted without being
mistaken for an IO theorem. It should compare pure `CompilerTrace` and timed
`CompilerProfile` runs over the full C corpus, multiple optimization/debug
flag combinations, pragma-derived reserved-register configurations, and
deliberate pass-failure fixtures. For every case it should compare the exact
`Res` outcome (including `Errmsg`), typed trace-event sequence, and successful
pre-expansion `Asm.program`; assembly-text comparison can remain a secondary
post-boundary check. Allocation-specific cases should compare the ordinary
configured allocator and `RegallocProfile.run` on several RTL functions,
including spill rounds and failures. Such tests increase confidence in the
duplicated effectful composition while leaving the kernel claim exactly at the
pure compiler theorem.

## Outside the guarantee

The following remain unverified executable glue or environmental trust:

- preprocessing, parsing, elaboration, C-to-Csyntax conversion, diagnostics,
  command planning, configuration, response files, and filesystem/process IO;
- the effectful timed/profiled duplicate pipeline described above;
- `Asmexpand.expand_program`, debug expansion, assembly rendering, atom-name
  plumbing, the host assembler and linker, runtime libraries, OS, and CPU;
- correctness of any chosen `ExternalCalls` instance with respect to a real
  external environment;
- compiler success, termination, performance, and host resource limits.

The core theorem therefore supports a precise claim about successful
Csyntax-to-pre-expansion-Asm compilation under its explicit semantic
interfaces. It does not establish end-to-end correctness of the `lcc`
executable or of the timed execution path.

## Validation

The owned source slice passes its non-building checks:

```text
git diff --check -- tools/check-proof-boundary.sh tests/ProofBoundary.lean \
  docs/progress/Wave134-ProofAudit.md
bash -n tools/check-proof-boundary.sh
tools/check-proof-boundary.sh --scan-only
proof source boundary: 157 local modules; runtime glue excluded
proof boundary source scan passed (build and axiom query not run)
```

The authoritative default command was attempted under
`/tmp/lcc-wave134-build.lock` while the shared foundational work was active.
Early attempts stopped in concurrently edited `LCC.Lib.FSetAVLplus`; after its
next revision built, the closure advanced to `LCC.Backend.Allocproof` and
failed at lines 1002 and 1134 where its proofs had not yet been adapted to the
new interval API. The final build was stopped on parent instruction, and no
shared `.lake` artifact was restored from HEAD or a baseline source. This audit
did not edit either shared module. The parent aggregate must rerun
`tools/check-proof-boundary.sh` after the foundational group is green; no
cached/snapshot axiom output is substituted for that final rebuild.

No compiler source was edited by this audit.
