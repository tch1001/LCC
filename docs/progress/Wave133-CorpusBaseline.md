Integration note: this is an independent Wave132-binary baseline, not the final Wave133 corpus receipt.

# Wave 133 — CorpusBaseline independent cached-binary validation

Date: 2026-10-07 (Asia/Singapore)

## Scope and method

This was a read-only validation of the cached native compiler at
`/home/degen2/lcc/lean-c-compiler/.lake/build/bin/lcc` against
`/home/degen2/lcc/ccomp`. No build was run and no repository file was edited.

The requested corpus was selected with the substring filters documented by
`tests/run.sh`, using exact two-digit prefixes:

```bash
filters=()
for n in $(seq -w 1 47) $(seq -w 49 66); do
  filters+=("${n}_")
done
TIMEOUT=180 bash tests/run.sh "${filters[@]}"
```

The recorded selection maps each of the 65 filters to exactly one source.
`48_vm` was intentionally omitted because it is the known timeout case. It is
absent from the harness output. The compile timeout was 180 seconds; the
harness default 120-second runtime timeout and per-source `// FLAGS:` handling
were retained.

Start: `2026-10-07T18:24:11+08:00`

Finish: `2026-10-07T18:29:15+08:00`

## Result

All 65 selected programs match CompCert in exit status and stdout. No compile
timeout, runtime timeout, wrong exit status, stdout difference, or signal was
observed.

| Check | Result |
|---|---:|
| Tests selected | 65 |
| Runtime status + stdout matches | 65 |
| Runtime differences | 0 |
| Byte-identical assembly | 36 |
| Assembly byte differences | 29 |
| Assembly explained by tabs/registers/ordering classifier | 61 total |
| Unexplained textual assembly differences | 4 |

The four unexplained textual assembly differences are the existing cases
`49_hashtable` (`DIFF(50)`), `52_strlib` (`DIFF(184)`), `59_statemachine`
(`DIFF(120)`), and `64_knr` (`DIFF(58)`). Each still matches `ccomp` at runtime.
The other 25 non-byte-identical assemblies are classified as `ordering` by the
harness.

The harness exited 1 because it requires both zero unexplained assembly
differences and zero runtime differences. Thus this exit is expected from the
four known textual assembly differences; it is not a runtime-behavior failure.

After stripping trailing whitespace, all 65 per-case result lines are exactly
identical to the corresponding non-48 lines in
`docs/progress/Wave132-Corpus.md`.

## Binary stability

Hashes and file metadata (size, modification time, and inode) were captured
immediately before and after the corpus run. They were unchanged.

```text
81a81df255ee7ee804c30127fae4094d295ccf542352e8f69b5061aa167fb889  .lake/build/bin/lcc
b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382  /home/degen2/lcc/ccomp
```

Binary-stability gate: **PASS**. No concurrent rebuild invalidated this receipt.

The repository working tree did receive concurrent Wave 133 edits from other
workers during this run, but the tested cached executable did not change. This
worker made no repository changes.

## Artifacts

- `corpus-baseline.log` — complete combined harness output
- `filters.txt` — all 65 filters passed to the harness
- `selection.txt` — filter-to-source mapping proving the selection
- `timing.txt` — start, finish, and harness exit status
- `hashes-before.txt`, `hashes-after.txt` — compiler hashes
- `stat-before.txt`, `stat-after.txt` — compiler file metadata
- `binary-stability.txt` — stability gate result
- `wave132-selected.txt`, `wave133-selected.txt` — compared per-case lines
- `wave132-comparison.diff`, `wave132-comparison.txt` — exact-baseline comparison
- `skip-48.txt` — explicit check that case 48 was absent
- `artifact-sha256.txt` — checksums of the principal raw artifacts

All artifacts are in `/tmp/lcc-wave133`.

