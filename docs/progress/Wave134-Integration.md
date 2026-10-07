# Wave 134 — Integration and release-readiness receipt

Date: 2026-10-08 (Asia/Singapore).

Status: in progress; production readiness is not established.

## Integrated candidate 2

The source-aligned full build passes **2,135 jobs**. The five principal
theorem queries in `tests/ProofBoundary.lean` report exactly
`[propext, Classical.choice, Quot.sound]`. No proof escapes were introduced.
The new profiler is root-imported; changed modules are built explicitly.

Immutable tested binaries are preserved in `/tmp/lcc-wave134/candidate2/`:

```text
lcc        d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8
clightgen  3b4f219afd0c0684f1e4a5a8db8c7b7d3f164c11b70a0f73fe7fae2653a3205d
```

The complete **84-case** corpus now matches upstream stdout and exit status,
including `48_vm`. There are 46 byte-identical assemblies, 34 further
whitespace/register/order classifications, and four residual string-label
differences. The ordinary harness still exits nonzero until those four
classifications are integrated. Independent constrained string-block review
passes for all four, preserving instruction order and checking object text;
it does not treat arbitrary instruction reordering as equivalence.

All **12 additional pinned upstream regressions/benchmarks** pass against
both CompCert and their checked-in expected stdout. The upstream test revision
is `3cee71da48df9585167d151076371ef3835bb82c`, cloned under
`/tmp/lcc-wave134/upstream-small-tests/` because the outer checkout's `test`
submodule is uninitialized. The first attempt without `UPSTREAM_TEST_DIR`
failed closed; the subsequent complete run used that explicit path.

Twelve of thirteen focused candidate suites pass: allocator tracing and
reservations, timings, interpreter, driver, pipeline, debug, export, lexer,
parser errors, diagnostics, negative C, and installation. Printer-smoke
currently exits nonzero and is being investigated; it is not waived.
The expanded GNU debug check actually stops GDB at a source line and reads
the expected named parameter and optimized nested locals. Four export modes
pass real Coq typechecking. Installation tests exercise relocation,
reproducible archives, conflicts and safe uninstall.

### Allocator root cause and measured fix

Generated native C exposed repeated computation hidden by a function-valued
return: `find_coloring*` was uncurried through the final variable argument.
The allocation rounds captured a partial application, so every location
lookup reconstructed and recolored the interference graph. Spill-cost
materialization and explicit `coloring_graph_with_costs`/`coloring_graph`
data results now force that work once per round. Lookup closures capture
the completed graph. The same change applies to configured and traced paths.
The verified allocation checker remains mandatory and unchanged.

The pre-wave VM compiler exceeded 180 seconds. Candidate 1, with the first
integration and spill-cost table changes, took 9.33 seconds normally and
3.4 seconds inside the subdivided profiled allocator. Candidate 2 takes
**0.58 seconds normally, 0.59 seconds profiled, and 0.61 seconds traced**;
all three assemblies agree after removing only the command-line banner.
The profile attributes main's costs/interference/coloring/LTL phases to
1/2/2/1 milliseconds, with spill detection below one millisecond.
Heap splay insertion/deletion and interval pruning have separate proofs and
tests; these static improvements are not misrepresented as the measured
function-valued allocation root cause.

Other integrated handoffs include per-unit pragma reservations in both
compiler paths, single-run `.alloctrace` output, explicit custom-attribute
registries through elaboration/checking/C2C, full interpreter trace level 2,
distinct bounded-format-read exhaustion, debug source-copy inputs, CLI error
parity, and frontend/assembly/whole-plan CPU timers. Enabled allocation trace
and the IO timed pipeline do not have universal pure-pipeline equivalence
theorems; their returned candidates still pass the verified checker.

Logs: `full-build2.log`, `proof-boundary-candidate2.log`,
`corpus-candidate2.log`, `upstream-candidate2-validated.log`,
`*-candidate2.log`, `vm-*-candidate2.err`, and
`assembly-review-candidate2/` under `/tmp/lcc-wave134/`.

The user requested nineteen additional GPT-5.6 agents and continuation until
a production-ready CompCert replacement exists. Nineteen managed workers were
launched explicitly as GPT-5.6 Sol, with high reasoning. No Astra worker was
launched. Starting checkpoint: `1be3c00be5ede79afb86b04bc338f11b2e6db475`;
the nested Lean repository was clean.

## Worker receipt

| Assignment | Agent ID | Model |
|---|---|---|
| Heap | `01a117d2-2972-7d50-a87c-9203d4ac7787` | `gpt-5.6-sol` |
| IntervalSets | `01a117d2-2a05-70d3-9cdc-6c4a3b8990d4` | `gpt-5.6-sol` |
| Pragmas | `01a117d2-2a90-7db0-a841-ed3845ebf30b` | `gpt-5.6-sol` |
| Attributes | `01a117d2-2af7-7de1-ac63-52712b3ab6ef` | `gpt-5.6-sol` |
| DriverOptions | `01a117d2-2b61-7db0-a0a2-502650db5bb0` | `gpt-5.6-sol` |
| InterpreterTrace | `01a117d2-2bd1-7501-931f-c6e4254e8639` | `gpt-5.6-sol` |
| InterpreterRuntime | `01a117d2-2c55-78c0-ab98-1547ec89c9e1` | `gpt-5.6-sol` |
| Debug | `01a117d2-2cef-74b1-85a0-582045bbcedf` | `gpt-5.6-sol` |
| Export | `01a117d2-2df0-7131-bbfa-1ee640341408` | `gpt-5.6-sol` |
| Harness | `01a117d2-2eea-7190-bdc9-14751ae1fc37` | `gpt-5.6-sol` |
| Corpus | `01a117d2-3043-7402-b5fb-c8ad3631e3fc` | `gpt-5.6-sol` |
| Packaging | `01a117d2-3100-7a43-b42f-470057236d8b` | `gpt-5.6-sol` |
| ReleaseGates | `01a117d2-3145-7f90-80c9-350a91e15500` | `gpt-5.6-sol` |
| AllocationTrace | `01a117d2-318b-75d2-ae81-cda94a9b9607` | `gpt-5.6-sol` |
| Diagnostics | `01a117d2-31cc-72b1-81cc-4545b681b88b` | `gpt-5.6-sol` |
| Printers | `01a117d2-3210-76a2-83ca-7fe0521992d5` | `gpt-5.6-sol` |
| Lexer | `01a117d2-325a-71f1-8358-0f31396d9abb` | `gpt-5.6-sol` |
| ParserErrors | `01a117d2-3340-7bf3-bd38-2fedbdcd9247` | `gpt-5.6-sol` |
| ProofAudit | `01a117d2-33de-7e13-996f-51b83c1789c5` | `gpt-5.6-sol` |

## Scope and acceptance

The immediate release target is little-endian x86-64 Linux, standard ABI.
Other CompCert architectures are not implemented by this fixed-target build.
The production acceptance matrix and fail-closed release script are being
developed separately; neither a successful build nor a small passing corpus
alone is sufficient evidence of production readiness.

The verified core ends at pre-expansion Asm. Preprocessing, elaboration,
executable glue, assembly expansion/text emission and host assembler/linker
remain explicit trust boundaries, as described in prior receipts.

## Critical path

The Wave133 VM timeout was localized to the allocation oracle for inlined
`main`, before its validator. Parent adds explicit IO profiling around
splitting, typing, XTL conversion, liveness, dead-code removal, interference
construction, coloring and spill rounds. The returned allocation still
passes the existing verified `Allocation.check_function`; there is no
checker bypass or increased acceptance timeout.

Builds are serialized using `/tmp/lcc-wave134-build.lock`. Logs and probes
are under `/tmp/lcc-wave134/`. Initial aggregate profiling build encountered
the heap worker's in-progress proof failures; this is not a green checkpoint.
