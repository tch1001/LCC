# Wave 134 — Bounded input-robustness audit

## Parent resolution receipt

The audit below records candidate2, not the later fixes. Invalid-symbol
diagnostics now escape NUL/control bytes and match upstream `%C` rendering.
The strict non-UTF-8 file rejection remains an explicit compatibility boundary.

Two independent quadratic paths were fixed, without enlarging input limits:

- `PrintCsyntax.stringOfInit` prepended each escaped byte to an ever-growing
  suffix. A tail-recursive string accumulator preserves all bytes, including
  the final NUL required by `.ascii`, without repeated suffix copying.
- `Elab.init_char_array_string` and `init_int_array_wstring` indexed a linked
  list once per output element. GDB confirmed the narrow-string probe spending
  time in `List.get!`. One materialized array now gives constant-time indexing;
  truncation, zero padding, negative sizes, and wide values have executable guards.

`lake build LCC.Cparser.Elab LCC.Cfrontend.PrintCsyntax lcc clightgen` passes
585 jobs. The preserved focused compiler is
`/tmp/lcc-wave134/largearray-candidate/lcc`, SHA-256
`2324d5a8b3d9a9874a68c2424883af3259c5bfd6159f719d05bc45aa23ccec87`.
`tests/input-robustness.sh` now exercises both 256 KiB array and pointer-literal
inputs, executes each result to check every byte and special escapes, and
checks controlled strict UTF-8 rejection. The array improved from exceeding
30 seconds to 2.45 seconds (upstream 1.86); the pointer literal improved from
exceeding 10 seconds to 2.35 seconds (upstream 1.50). Compiler hashes remain
unchanged throughout the run.

Artifacts: `/tmp/lcc-input-robustness.gCHr3A`; parent log:
`/tmp/lcc-wave134/input-robustness-both-fixed.log`. The original linked-list
stack sample is `/tmp/lcc-wave134/longarray-gdb-all.log`. These bounded probes
are not a general resource-safety guarantee; the final integrated gates must
rerun them against the clean candidate.

## Scope and bounds

This was a read-only implementation audit of supported input handling in:

- `LCC/Cparser/Lexer.lean`
- `LCC/Cparser/Parse.lean`
- `LCC/Lib/Responsefile.lean`
- driver file I/O in `LCCMain.lean` and `LCC/Driver/Pipeline.lean`

No implementation files were changed and no build was run.  Every compiler
process used `timeout --kill-after=2s 10s`; every source or response file was
smaller than 1 MiB.  The largest source was 262,196 bytes.  Candidate2 was
`.lake/build/bin/lcc` (timestamp `2026-10-08 03:44:48 +0800`); the upstream
control was `/home/degen2/lcc/ccomp`.  Both report CompCert version 3.17.

Probe directory: `/tmp/lcc-wave134-input.e6NJ8o`.

## Results summary

| Case | Candidate2 | Upstream `ccomp` | Assessment |
|---|---:|---:|---|
| 256 KiB identifier | exit 0 | exit 0 | controlled; no crash |
| 256 KiB valid string literal | timeout 124 at 10s | exit 0 in 1.45s | candidate resource/performance hazard |
| 256 KiB unterminated literal | exit 2 in 0.23s | exit 2 in 0.03s | controlled lexer error |
| embedded NUL between declarations | exit 2 | exit 2 | controlled, but candidate emits raw NUL in stderr |
| malformed UTF-8 in a string | exit 2 | exit 0 with two warnings | controlled candidate rejection; compatibility difference |
| direct/mutual response cycle | exit 2 | exit 2 | controlled cycle error |
| 4,096-leaf response DAG | exit 0 in 0.24s | exit 0 in 0.05s | bounded probe succeeds; no global expansion budget |
| valid `.i` with `-o` equal to input | exit 0; input overwritten | exit 0; input overwritten | data-loss hazard, upstream parity |
| malformed `.i` with `-o` equal to input | exit 2; input preserved | exit 2; input preserved | controlled failure |

No probe produced a candidate2 segmentation fault, abort, uncaught backtrace,
or signal termination.  Timeout 124 occurred only for the valid 256 KiB
literal case.

## Findings

### 1. Output equal to input silently clobbers valid input

Severity: **high for data integrity**.  Candidate2 accepts a named assembly
output equal to its preprocessed input path.  It reads and compiles the source,
then overwrites that path with assembly and exits 0.  Upstream `ccomp` behaves
the same way, so this is upstream parity rather than a candidate-only bug.

Source evidence:

- `LCC/Driver/Driver.lean` plans `.compileC source (.named source)
  (.named output)` without an alias check.
- `LCC/Driver/Pipeline.lean:548-594` reads the complete input and eventually
  calls `emitAssembly output assembly`.
- `LCC/Driver/Pipeline.lean:505-506` writes a named output directly with
  `IO.FS.writeFile`; no textual, canonical-path, symlink, or file-identity
  comparison is performed.

Exact bounded repro:

```sh
printf '%s\n' 'int source_value = 7;' > same.i
sha256sum same.i
timeout --kill-after=2s 10s .lake/build/bin/lcc -S same.i -o same.i
sha256sum same.i
head -c 48 same.i
```

Candidate2 changed SHA-256 from
`20485d22a1bde189df1b7226e5987eec8ab195e472541bd6f7c1f6ffe7de97a1`
to
`597a8690ef2eee9c5009ef2693244ea13b8f4e5acfb5aa4cab726b739e45c4bf`
and the file began `# File generated by CompCert 3.17`.  Upstream also exited
0 and overwrote its input.  Repeating with `int broken = "unterminated`
returned exit 2 and preserved the original bytes in both compilers because
neither reached output emission.

Recommended follow-up: reject input/output aliases before running any phase.
A robust check should cover textual equality, normalized existing paths,
symlink aliases, and hard-link/file-identity aliases without creating or
truncating the output first.

### 2. Valid very long literals scale poorly after the frontend

Severity: **medium resource-availability risk** at the tested size.  A valid
262,196-byte source containing a 256 KiB string literal did not finish in 10
seconds under candidate2 (timeout exit 124, no output or diagnostic).  Upstream
completed in 1.45s with maximum RSS 150,420 KiB.

The same candidate2 shape completed at smaller bounded sizes:

| Literal payload | Wall time | Maximum RSS |
|---:|---:|---:|
| 65,536 bytes | 1.12s | 62,980 KiB |
| 131,072 bytes | 3.45s | 91,468 KiB |
| 262,144 bytes | >10s | not collected before timeout |

This is not primarily a malformed-literal lexer failure.  An unterminated
256 KiB literal returned the expected controlled lexer error in 0.23s.  A
successful 128 KiB `-timings` run reported 0.27s in `C frontend` and 2.07s in
`Assembly emission` out of 3.07s total.  The evidence therefore localizes the
dominant growth after Lexer/Parse, in assembly rendering, while still making
it an end-to-end supported-input robustness concern.

Fixture construction and repro:

```sh
{
  printf '%s' 'char *s = "'
  head -c 262144 /dev/zero | tr '\0' a
  printf '%s\n' '"; int main(void) { return s[0] != 97; }'
} > long-literal.i
wc -c long-literal.i
timeout --kill-after=2s 10s .lake/build/bin/lcc -S long-literal.i -o lcc.s
timeout --kill-after=2s 10s /home/degen2/lcc/ccomp -S long-literal.i -o ccomp.s
```

Recommended follow-up: profile and remove superlinear assembly-string
construction.  An arbitrary low source limit would reject valid C and is not
recommended as the primary fix; deployment-level CPU/memory limits remain a
useful defense in depth.

### 3. Embedded NUL is controlled but injected raw into diagnostics

Severity: **medium for diagnostic/log integrity**, low for compiler process
integrity in this probe.  Both compilers reject a NUL between declarations
with exit 2.  Candidate2's `invalid symbol` interpolation writes byte `0x00`
between quotes on stderr; upstream renders the four ASCII bytes `\000`.
Consumers using NUL-terminated strings can truncate or mis-handle the
candidate diagnostic.

Source evidence: `LCC/Cparser/Lexer.lean:917` interpolates the invalid `Char`
directly with `s!"invalid symbol '{c}'"` instead of using a diagnostic escape.

Exact repro and byte check:

```sh
printf 'int x;\000int y;\n' > nul.i
timeout --kill-after=2s 10s .lake/build/bin/lcc -S nul.i -o nul.s 2>lcc.err
timeout --kill-after=2s 10s /home/degen2/lcc/ccomp -S nul.i -o nul.s 2>ccomp.err
xxd -g 1 lcc.err
xxd -g 1 ccomp.err
```

Candidate bytes around the symbol were `27 00 27`; upstream bytes were
`27 5c 30 30 30 27` (`'\000'`).

Recommended follow-up: centralize OCaml-compatible escaping for invalid
symbols and other source-derived diagnostic fragments, including NUL,
controls, quotes, backslashes, and non-printable bytes.

### 4. Response cycles are controlled, but expansion has no global budget

Severity: **medium theoretical resource risk**.  Direct and two-file mutual
cycles return controlled exit-2 errors in both compilers.  Candidate2 uses an
iterative worklist, so ordinary nesting does not consume the native call
stack.  However, cycle tracking is per branch and there is no maximum nesting,
expanded-argument count, expanded-byte count, or pending-work budget.

Source evidence: `LCC/Lib/Responsefile.lean:99-128` stores a `seen` list on
each pending argument, checks only `seen.contains filename`, reads the whole
file with `IO.FS.readFile`, and prepends every nested expansion using
`nested ++ pending` without a global limit.

Cycle repro:

```sh
printf '@%s\n' "$PWD/self.rsp" > self.rsp
timeout --kill-after=2s 10s .lake/build/bin/lcc "@$PWD/self.rsp"
timeout --kill-after=2s 10s /home/degen2/lcc/ccomp "@$PWD/self.rsp"
```

Both identify `self.rsp` as a cycle.  A bounded depth-12 DAG in which each
response file includes the previous file twice expands to 4,096 `-version`
leaves.  Candidate2 completed in 0.24s at 38,720 KiB RSS; upstream completed
in 0.05s at 13,312 KiB RSS.  This confirms repeated sibling expansion is
accepted but deliberately does not attempt a large expansion bomb.

```sh
printf '%s\n' '-version' > fan0.rsp
for depth in $(seq 1 12); do
  previous=$((depth - 1))
  printf '@%s/fan%s.rsp @%s/fan%s.rsp\n' \
    "$PWD" "$previous" "$PWD" "$previous" > "fan$depth.rsp"
done
timeout --kill-after=2s 10s .lake/build/bin/lcc "@$PWD/fan12.rsp"
timeout --kill-after=2s 10s /home/degen2/lcc/ccomp "@$PWD/fan12.rsp"
```

Recommended follow-up: add configurable or documented hard budgets for total
files opened, nesting depth, expanded argument count, and expanded bytes.
Canonicalized cycle keys would improve diagnostics and alias handling, but a
budget is still required because acyclic DAG expansion can grow exponentially.

### 5. Invalid UTF-8 is a controlled strict rejection before the lexer

Severity: **low process risk; compatibility decision required**.  Candidate2
returns exit 2 with:

```text
lcc: error: Tried to read file '.../invalid-utf8.i' containing non UTF-8 data.
```

There is no crash or backtrace.  Upstream accepts the same bytes inside a
string, emits warnings for bytes `0xe2` and `0xa1`, and exits 0.

Source evidence:

- `LCC/Cparser/Parse.lean:498-499` and
  `LCC/Driver/Pipeline.lean:548-551` use `IO.FS.readFile`, whose UTF-8 failure
  is caught by `LCCMain.lean:107-139`.
- The strict byte APIs at `LCC/Cparser/Lexer.lean:1179-1200` are therefore not
  the standalone driver's file-input boundary.

Exact fixture:

```sh
printf 'char *s = "\342(\241";\n' > invalid-utf8.i
```

Recommended follow-up: explicitly document whether standalone LCC intends
strict UTF-8 rejection or CompCert's byte-preserving warning behavior.  If the
strict policy is intended, route through one named byte-validation boundary so
the file API and `Lexer.runBytes` cannot drift semantically.

### 6. Very long identifiers are handled in the tested bound

A 262,179-byte source containing a 256 KiB local identifier compiled under 10
seconds with exit 0 in both compilers.  Candidate assembly was 417 bytes and
upstream assembly was 419 bytes.  This probe found no crash, timeout, or giant
diagnostic amplification for a valid long identifier.

```sh
{
  printf '%s' 'int main(void) { int '
  head -c 262144 /dev/zero | tr '\0' a
  printf '%s\n' '; return 0; }'
} > long-ident.i
timeout --kill-after=2s 10s .lake/build/bin/lcc -S long-ident.i -o lcc-ident.s
timeout --kill-after=2s 10s /home/degen2/lcc/ccomp -S long-ident.i -o ccomp-ident.s
```

## Unchecked boundaries

- No file exceeded 1 MiB and no process was allowed more than 10 seconds.
- No symlink/hard-link output alias, filesystem race, permission race, device
  file, pipe, or sparse-file case was exercised.
- No large response-file bomb, deep acyclic chain, or host resource-setting
  change was attempted.
- The 256 KiB literal timeout was localized with stage timings but not profiled
  or fixed; no production-readiness conclusion follows from this audit.
