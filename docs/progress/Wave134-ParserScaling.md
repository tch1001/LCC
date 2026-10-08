# Wave 134 — parser scaling regression

## Parent positive validation

The source-aligned cursor candidate now passes all six stages. Immutable LCC
SHA-256: `7c3a1d70aa460976380d917439884a12cd17f1e566c3b2b4507213cb8f182632`.
The fixture has 100,132 tokens, 1,000 functions, and 382,868 source bytes.
LCC compile/link takes 4.571 seconds, runtime matches the independently
calculated stdout and exit status 88, and the near-EOF malformed variant
returns the required located diagnostic with status 2 in 0.757 seconds.
Reference compile/link takes 0.732 seconds and its runtime agrees too.

The retained receipt is `/tmp/lcc-parser-scaling.5yKgvp`; the parent console log
is `/tmp/lcc-wave134/parser-scaling-cursor-candidate.log`. Compiler hashes,
identities, and source bytes remain stable. This closes this regression's
positive-validation gap, not the final production acceptance gate. The
negative-control history below is preserved as a separate earlier result.

## Scope and design

Owns only `tests/parser-scaling.sh` and this progress note. No Lean source or
build artifact is changed. The top-level shell script is automatically included
by `tools/validate-release.sh` regression discovery.

The deterministic preprocessed fixture uses seed `0x1345ca1e` and 1,000 small
functions with individual constant globals, two-element local arrays, bounded
indices, unsigned arithmetic, shifts, divisors, ternaries, and compound
assignments. A function-pointer table and a compact loop in `main` execute every
function in order. Both the final value and the accumulated checksum are printed
and checked against a Python unsigned-32-bit reference model; the exit status
is also checked. Each generated function plus its salt declaration has fewer
than 150 tokens. This avoids a single large backend function while exercising
one substantial translation unit.

The generator counts its emitted tokens and independently checks that count
with a recognizer for the fixture's restricted token vocabulary. It rejects
fixtures outside 100,000–150,000 tokens or at/above 1 MiB. This token count
excludes line directives and the terminal EOF; it is not a substitute for the
actual compilation-and-execution checks.

The malformed variant preserves the entire valid prefix and appends a line
marker and an invalid initializer. Both compilers must exit exactly 2 and report
the exact remapped filename, line, byte column, previous token, and rejected
semicolon. No assembly artifact or crash diagnostic is accepted.

## Interface and evidence

- `LCC`: compiler under test; default `.lake/build/bin/lcc` relative to the repo.
- `CCOMP`: reference compiler; default `../ccomp` relative to the repo.
- `RUNTIME`: runtime directory; default `../runtime` relative to the repo.
- `COMPCERT_CONFIG`: configuration; default `../compcert.ini` relative to the repo.
- `ARTIFACT_ROOT`, then `TMPDIR`, then `/tmp`: parent of a unique retained
  `lcc-parser-scaling.*` directory. Artifacts inside the repo are rejected.
- Valid compile/link and runtime each have a hard 30-second deadline;
  malformed compilation has a hard 15-second deadline. GNU `timeout` sends
  `SIGKILL` to its process group at the deadline.

Every stage retains command arguments, elapsed time, stdout, stderr, exit code,
and timeout classification. Failed compilation still permits the malformed
test to run and produces an explicit skipped-runtime row. Compiler content
hashes, dereferenced stat identities, and resolved paths are compared before
and after, including failing runs. Source, harness, configuration, runtime,
expected output, fixture size/count metadata, and a complete artifact hash
inventory are preserved outside the repository.

## Validation status

### Fixture and harness checks

- `bash -n tests/parser-scaling.sh` and `git diff --no-index --check` against
  both new files pass. Release discovery includes `tests/parser-scaling.sh`.
- Actual valid fixture: 100,132 tokens, 382,868 bytes; malformed fixture:
  100,136 tokens, 382,935 bytes. Each function plus salt has 98 tokens.
- Expected stdout is
  `parser-scaling count=1000 value=2646edf1 checksum=a5a32f92` plus a newline;
  expected runtime exit status is 88.
- Expected malformed diagnostic is
  `parser-scaling-near-eof.c:900001:29: syntax error after '=' and before ';'.`
- Valid source SHA-256:
  `65b1aa9d558ed9172658a0f66f38ebb67a12c4376deb4c498ec1931284645591`.
- Malformed source SHA-256:
  `a641c5802456c83758a6fee313aa7492200ff6bb4c0bb62dbeae51751559267c`.
- Harness SHA-256 used for the retained negative control:
  `4f311e9bb2ffd708475c54f57d04e0e68305e8088bc6646e2d1cf0d4dc6d0e72`.

### Retained immutable negative control

An exploratory default-binary run at `/tmp/lcc-parser-scaling.TVTi8W` first
exposed the 30-second valid-compilation timeout. Its before/after compiler
snapshots matched, but the authoritative negative control instead uses a
retained, non-writable compiler copy so concurrent parent rebuilds cannot change
the executable being tested:

```sh
LCC=/tmp/lcc-parser-scaling-negative.KHXRYy/lcc \
TMPDIR=/tmp/lcc-parser-scaling-negative-tmp.gYGtW0 tests/parser-scaling.sh
```

Artifact directory:
`/tmp/lcc-parser-scaling-negative-tmp.gYGtW0/lcc-parser-scaling.v47JmK`.
The copy's SHA-256 is
`dc2ed5ac285d49fe276b165352028ccb00fc916bb0d1dd51ef657abce75836a2`;
ccomp's is
`b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382`.

| Compiler | Stage | Result | Elapsed seconds |
| --- | --- | --- | --- |
| ccomp | valid compile/link | exit 0, pass | 0.725 |
| ccomp | valid execution | matching stdout, exit 88, pass | 0.003 |
| ccomp | malformed | exact located diagnostic, exit 2, pass | 0.062 |
| retained lcc | valid compile/link | SIGKILL at deadline, fail | 30.002 |
| retained lcc | valid execution | explicitly skipped after compile failure | — |
| retained lcc | malformed | exact located diagnostic, exit 2, pass | 0.706 |

The harness correctly exits 1; its JSON records SIGKILL as return code -9 and
kind `timeout`. Compiler hashes, stat identities, and resolved paths match
before/after. Every artifact hash verifies. Valid and malformed source bytes
match the exploratory run exactly. The custom `TMPDIR` is honored.

A harness-only self-control with `LCC=/home/degen2/lcc/ccomp` and
`ARTIFACT_ROOT=/tmp/lcc-parser-scaling-self-control` passes all six stages at
`/tmp/lcc-parser-scaling-self-control/lcc-parser-scaling.jNyMng` (harness exit 0).
This tests success-path wiring and the compiler override, **not** lcc correctness
or scaling; both compiler labels in that receipt refer to ccomp.

### Remaining gap

No refreshed-lcc positive result is claimed. Parent checkpoint `814dbbd` and
the subsequent located-error replay fix are insufficient to pass ordinary
valid parsing at this size; ProofAudit and parent own the verified-stream
performance fix. Next step: snapshot the parent's refreshed compiler, rerun
this exact harness, and append its separate compile/run/diagnostic receipt.
No Lean edit, Lake build, dependency artifact replacement, or commit was made
for this task.

Runtime regressions supplement the proofs and do not establish production
readiness by themselves.
