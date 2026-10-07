# Wave 134 — generated defined-behavior C smoke test

## Scope

Added `tests/generated-c-smoke.sh` only. No compiler module, root import,
dependency, generated parser, or shared Lake artifact was changed.

## Coverage

The harness uses a seed-recorded 64-bit LCG to generate two C translation
units containing 48 independent functions. Six rotating templates cover:

- wrapping `unsigned int` and `unsigned long long` arithmetic;
- nonzero bounded divisors and shifts strictly below 32 or 64 bits;
- explicit C precedence cases;
- ternaries and short-circuit guards around potentially zero divisors;
- fixed-size arrays, modulo-bounded indices, and structure fields;
- bounded loops and compound arithmetic, shift, and bitwise assignments.

All generated operations have defined C behavior on the x86-64 target:
arithmetic is unsigned, shift counts are bounded, divisions are guarded or use
positive constants, array indices remain in range, and side effects are in
separate full expressions. A separate Python integer model emits the expected
stdout and exit status. This runtime differential test supplements the Lean
proofs; it is not itself a proof of compiler correctness or broad production
readiness.

## Execution and receipts

The script generates the corpus twice and byte-compares every generated input
to check determinism. It separately compiles both translation units and links
them with GCC, upstream `ccomp`, and `${LCC}` (default:
`.lake/build/bin/lcc`). Every compile, link, and execution is under GNU
`timeout` with a hard kill deadline. Runtime stdout and exit status must match
both the Python model and all three compilers.

Release runs can pin the requested compiler with `EXPECTED_LCC_SHA256`, or set
`LCC_HASH_MANIFEST` to a standard `sha256sum` manifest containing either the
requested or resolved LCC path. A single-entry manifest is accepted regardless
of its recorded filename; multi-entry manifests require a path match. If both
pinning forms are supplied they must agree. Hash,
dereferenced stat identity, and resolved path snapshots are always taken before
and after the run, even when no expected hash is supplied.

Each run preserves a unique `${ARTIFACT_ROOT:-${TMPDIR:-/tmp}}/generated-c-smoke.*`
directory containing the seed and configuration manifest, generator, both generated
source copies, expected output/status, a copy and hash of the harness itself,
the optional expected-compiler hash check, exact shell-escaped command log,
compiler hashes and stat identities before/after, per-step stdout/stderr/status,
a tabular receipt, and a final SHA-256 inventory.

## Validation

### Historical Wave134 snapshot receipt

The parent-accepted candidate2 run predates the release-path generalization;
its facts remain preserved here:

PASS: `LCC=/tmp/lcc-wave134/candidate2/lcc tests/generated-c-smoke.sh`

- Artifact directory: `/tmp/lcc-wave134/generated-c-smoke.3yCVf8`
- Seed: `0x134056c0decafe`
- Generated source: two translation units, 48 independent functions
- GCC SHA-256: `821af3c74506283c179ca413bb33e6b528805a4dd8a5c09df125e5ad560a9e89`
- ccomp SHA-256: `b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382`
- candidate2 SHA-256: `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8`
- Harness SHA-256: `828f6bfe40e62ed5adf6e66e3ba6921394607c409327a4a849e5bf769b9ea092`
- `ops.c` SHA-256: `9362d4f47ff9ae5eff33366433135570cefe1f16cd52f24eef59e2001cfb0451`
- `main.c` SHA-256: `49a1b57e9cb310d2354c7dd55e7e40d6090add7eea3a1d5c7ec119b05437b76f`
- Expected/actual stdout SHA-256:
  `bbb5323637a9e81652b023215785f1dbddcf9b1ab245157fc1242fce6f4fa445`
- All six compile steps and all three links returned status 0; all three
  executables returned status 9 with identical stdout and empty stderr.
- The final inventory contains 78 artifact hashes. Compiler content hashes and
  stat identities matched before and after the run.

### Release-path validation

PASS: `tests/generated-c-smoke.sh` with no LCC override. This selected the
current workspace compiler at `.lake/build/bin/lcc`, not candidate2, and
preserved `/tmp/generated-c-smoke.HEs4N1`.

PASS: the final script with both `EXPECTED_LCC_SHA256` and a single-entry
`LCC_HASH_MANIFEST`, preserved at `/tmp/generated-c-smoke.fqfwbD`.

- Requested/resolved LCC: `/home/degen2/lcc/lean-c-compiler/.lake/build/bin/lcc`
- LCC SHA-256: `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8`
- Current harness SHA-256: `467ad0d69fe42b0b1a77961b31dd0939a0867d4a8886df9be3df8bcfd8fb7ec3`
- All compiler outputs and exit statuses matched the historical receipt.
- The release-path inventory contains 80 artifact hashes, including resolved
  compiler paths before and after execution.
- Compiler hashes, dereferenced stat identities, and resolved paths were stable.
- An intentionally incorrect `EXPECTED_LCC_SHA256` was rejected with status 1
  before source generation or compilation.

Also passed `bash -n tests/generated-c-smoke.sh` and focused whitespace checks.
No Lake build was run for this test-only change.
