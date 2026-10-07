# Wave 134 — Integration and release-readiness receipt

Date: 2026-10-08 (Asia/Singapore).

Status: in progress; production readiness is not established.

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
