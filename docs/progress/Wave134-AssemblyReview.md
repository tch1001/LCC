# Wave 134 — residual assembly review

Date: 2026-10-08 (Asia/Singapore)

## Conclusion

The four preexisting residuals are string-literal identity/layout variance,
not instruction-selection, scheduling, register-allocation, or control-flow
variance.  For every case, the current LCC and `ccomp` assemblies become
byte-for-byte identical after exactly two constrained transformations:

1. rename each `__stringlit_N` symbol by its exact `.ascii` payload; and
2. compare complete `.rodata.str1.1` literal blocks as a permutation.

No instruction, function, basic block, or ordinary assembly line is sorted or
reordered.  The separately assembled raw `.text` sections are byte-identical
for each pair.  The literal payload multisets and literal counts are also
identical.  Thus these four results provide no wrong-code evidence.  They do
show real binary-layout variance: literal addresses and symbol numbers differ.
None of the four programs compares or exposes those literal addresses.

This is focused release evidence, not a general equivalence theorem or a
whole-compiler production-readiness claim.

## Scope and provenance

Changed paths owned by this worker:

- `tests/run.sh`
- `tests/harness-selftest.sh`
- `tests/assembly-normalize.py`
- `tests/assembly-review.sh`
- `docs/progress/Wave134-AssemblyReview.md`

No Lean source, corpus source, timeout, shared `.lake` dependency artifact, or
compiler binary was changed.  No Lake/native build and no new full corpus run
was started.  The broad sorted-line `ordering` acceptance was removed from the
harness and replaced by the constrained `string-labels` classifier.

The final candidate2 artifacts are under:

- `/tmp/lcc-wave134-candidate2-assembly.Fxff5X` — four reviewed residuals;
- `/tmp/lcc-wave134-candidate2-string-labels.aKxg0v` — all 34 cases formerly
  accepted by broad `ordering` in the parent candidate2 receipt.

The final captured compilers were stable before and after the focused run:

| Compiler | SHA-256 |
|---|---|
| immutable candidate2 LCC | `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8` |
| upstream `ccomp` | `b90d29c708ef3479570abb51acbde4b63d8cd3c8fa9c2330c1a71cce72f51382` |

The shared cached LCC changed during the earlier investigation, but never
during a captured run.  An earlier stable snapshot with LCC hash
`c3e7a0d6b80ba954ba6ef0180fdfdfc2dfeaa7b672c99f6e4e69fbe70433e7f9`
produced the same raw assembly, canonical, and `.text` hashes shown below.
The release-facing receipt is for the immutable candidate2 `d937...` binary.

The Wave133 baseline used LCC hash
`81a81df255ee7ee804c30127fae4094d295ccf542352e8f69b5061aa167fb889`
and reported raw difference counts 50, 184, 120, and 58.  No retained
historical assembly files or baseline LCC binary were found, so historical
raw assembly hashes cannot be reconstructed.  The current run reproduces all
four historical counts exactly; that is count continuity, not a byte-level
claim about the unavailable historical outputs.

The reviewed corpus sources were clean and had these hashes:

| Case | Source SHA-256 |
|---|---|
| `49_hashtable` | `bf711fe40c93009bec4439b9b6b7d4d49480e3ea95b0a64defc36e513ba69295` |
| `52_strlib` | `1c667d24fbb2902e68ddde94dd6b683d8f5693e7c5d4f9d8780aca566e41311d` |
| `59_statemachine` | `06a7ea130b79d07e1a6ac9fc721a0293f8971c9dc559ba5274b45a81e5beb6dc` |
| `64_knr` | `aedff8972382d4bcc7f57b6a8cec5a81c5c5519a0246c217d0532f0fe9291bca` |

## Method

`tests/assembly-review.sh` copies each source to identically named `u.c`
files in separate `ref` and `lcc` directories and invokes only `ccomp -S` and
`lcc -S`, each under the existing timeout policy.  It preserves compiler,
source, raw assembly, canonical assembly, object, `.text`, log, and unified
diff artifacts plus a complete SHA-256 manifest.

The shared `tests/assembly-normalize.py` canonicalizer recognizes only the
exact six-line CompCert
string-literal block shape: section directive, alignment, label, `.ascii`,
`.type`, and `.size`.  It fails on an unparsed string-literal section,
unresolved literal reference, duplicate payload, differing payload multiset,
or any remaining assembly difference.  Canonical names come from the exact
sorted payload set, not a broad register/whitespace normalizer.  All other
lines retain their original order and spelling.  The script then assembles
both raw files and requires exact equality of their extracted `.text` bytes.

`tests/run.sh` invokes that same helper after exact, whitespace-only, and
register-name checks.  Success is reported as `string-labels`.  The previous
whole-file line sort was deleted, so arbitrary instruction reordering can no
longer become an explained assembly result.  Both shell callers use
`python3 -B`; validation confirms the helper creates no repository
`__pycache__` or bytecode artifact.

## Results

| Case | Historical/current raw lines | Literals | Changed label bindings | Canonical exact | `.text` exact |
|---|---:|---:|---:|---:|---:|
| `49_hashtable` | 50 / 50 | 7 | 2 | yes | yes |
| `52_strlib` | 184 / 184 | 26 | 6 | yes | yes |
| `59_statemachine` | 120 / 120 | 18 | 4 | yes | yes |
| `64_knr` | 58 / 58 | 10 | 2 | yes | yes |

Raw and constrained hashes:

| Case | `ccomp` assembly SHA-256 | LCC assembly SHA-256 | Canonical SHA-256 | `.text` SHA-256 |
|---|---|---|---|---|
| `49_hashtable` | `dc16c0d408737c387724294118c7dcf67bca4cbfa58ec27d4aa7064c6f879dc0` | `3aa7a2cbd0d9356568b4daeda0fd9fc899f6b5fb6a50dc2c70fa36e2d157a39b` | `a71a96d652a9ff70ed7860ac3c0d55e82f9903cf5176cc155ba6133790702f8e` | `2c58fdda887b2b3b3d0e8c7d63aecec4a0d0be50f0ca2d17eb69c2f2216c7ca1` |
| `52_strlib` | `31885319d65e3659aaa4c040dbc6a23282ef877a68129906adb70ca8f67b12e6` | `d99634e0b49537feb275d63f660d1ce9b13734363691188df9835059c024918e` | `4e725e6f66ec9308b1143b3ab9e4172639b03f1c03bbacb14ec8a97976d4e39a` | `b0653fdb07a77ac8c04fd091b642afc9537796f8daf084d6a4a35fcbaba5da45` |
| `59_statemachine` | `4bb69a835af7b10a7ccd899f5a0abbaa59cd81ddeca2dd57c513d26f3eb74a48` | `f8140ef1ab42ce57154e107162599334f6fab4e63c94cc17b43ab26b94024164` | `687a6f9d208eac8fc26eff0ea243eb7284c3e5fcfa2eec7ac20edda1ee25bd3b` | `c659ac8ed824ed1f346eac8edd2c279f8de1db00683719c62b09cbfefc5a0653` |
| `64_knr` | `95713d81b1d85eb0901461565e50a4f68f801c57b9bccbae0ac948bbc64c74c2` | `85ca8ca6536526112c52d813af2746b77d508eea32e873f3c593cc8e2282f10f` | `029799b07b21b28fbf09027258f573db89c629e524a16066480e6ef0542cd3f6` | `30c21a192f57c09442b266fde4a70463caf6de86f01c8fec47485545768b1db7` |

## Harness promotion

The parent candidate2 full-corpus receipt recorded 46 exact assemblies, 34
cases accepted by the old broad `ordering` rule, four residuals, and 84/84
matching runtime status/stdout.  Focused candidate2 validation after this
change established:

- all four former residuals are now `string-labels`, with their existing raw
  counts 50, 184, 120, and 58 and matching runtime behavior;
- all 34 former `ordering` cases independently pass the constrained helper on
  freshly generated paired `-S` outputs;
- `14_strings_write` passes through the integrated harness as
  `DIFF(12) string-labels ok exit=0`;
- the candidate2 hash remained unchanged before and after every run.

Therefore all 38 non-byte-identical candidate2 assembly pairs have constrained
`string-labels` evidence.  Combined with the parent's already-recorded 46
exact pairs, this supplies assembly classification coverage for all 84 cases
without repeating the parent's full runtime corpus run.

The fake compiler suite adds three classifier cases.  Whole literal-block
permutation plus payload-based label renaming is positive.  A changed `.ascii`
payload is negative.  Reordered text instructions are also negative—even
though the deleted whole-file sort would have accepted their line multiset.

## Per-case source

The differing label bindings are exact swaps; every other label retains the
same payload.  References in executable code change only to follow the
payload's new label.

- `49_hashtable`, source line 151: `__stringlit_5` and `_6` swap the `"kaa"`
  argument and `"hash of ..."` format string.
- `52_strlib`, source lines 153–161: `_16`/`_17` swap `"hellX"` and the
  `ncpy` format; `_18`/`_20` swap `"(null)"` and the `chr` format; and
  `_21`/`_23` swap `"found"` and the `strstr` format.
- `59_statemachine`, source lines 130–139: `_12`/`_13` swap the two token
  print formats, and `_15`/`_16` swap the RLE input and print format.
- `64_knr`, source line 83: `_3`/`_4` swap `"abcdef"` and the `pick` format.

Two documented C2C representation choices explain the complete residual:

- `LCC/Cfrontend/C2C.lean` documents that OCaml evaluates function arguments
  right-to-left while the Lean port evaluates subexpressions left-to-right,
  affecting only fresh `__stringlit_N` numbering (lines 44–46).  Literal names
  are allocated sequentially in `gensym_string_literal` (lines 948–992).
- `globals_for_strings` prepends globals using OCaml `Hashtbl.fold` versus Lean
  `Std.HashMap.fold`; both orders are explicitly unspecified/different
  implementation orders (lines 1054–1064, corresponding to upstream
  `cfrontend/C2C.ml` lines 698–707).  This accounts for block-order changes
  even where label-to-payload bindings agree.

The relevant logic is present in repository `HEAD` and the live source; live
concurrent C2C edits were outside these hunks.  Because the parent has not yet
frozen an aggregate binary, this review does not claim that the cached binary
was built from every current live source edit.

## Validation and artifacts

- `bash -n tests/run.sh tests/harness-selftest.sh tests/assembly-review.sh` —
  passed.
- `bash tests/harness-selftest.sh` — passed, including positive renamed
  literals and negative changed-content/instruction-order cases.
- `LCC=/tmp/lcc-wave134/candidate2/lcc tests/assembly-review.sh
  /tmp/lcc-wave134-candidate2-assembly.Fxff5X` — passed all four raw
  generation, canonical exactness, `.text` equality, and compiler-hash checks.
- `LCC=/tmp/lcc-wave134/candidate2/lcc tests/run.sh 49_hashtable 52_strlib
  59_statemachine 64_knr` — four `string-labels`, four runtime matches, zero
  unexplained assembly differences.
- Candidate2 assembly-only replay of all 34 former `ordering` cases — all 34
  returned `string-labels`; receipt at
  `/tmp/lcc-wave134-candidate2-string-labels.aKxg0v/receipt.tsv`.
- Integrated `14_strings_write` candidate2 smoke — `DIFF(12) string-labels`,
  runtime `ok exit=0`.
- Four-case `receipt.tsv` SHA-256:
  `84057f06d592592f1f1570ca91ca0598be948545e54ea9ed0592d5421c7c2e19`.
- 34-case classifier `receipt.tsv` SHA-256:
  `67cf3d9283b9cc22c7b321409b450182cf7f0e08ca459af56fd25bce02c029e8`.
- 34-case `artifact-sha256.txt` SHA-256:
  `cc63624f44b1ea8248075b1f3deb9e67e09169628d6c38bd30bc8ba93d0aa54a`.
- Candidate2 SHA-256 before and after every validation:
  `d937ff743248aaf696f78be726a0fed74ee5838b55c84415f04181a77020f7a8`.
- Owned-path whitespace checks passed; repository status was identical before
  and after final tests, with no `tests/__pycache__` or `.pyc` artifact.

The parent full-corpus candidate2 result remains the release-level runtime
receipt; this focused evidence upgrades its 38 assembly differences without
rerunning that corpus.  A future generic classifier must remain at least this
constrained; sorting instruction lines or broadly normalizing reorderings
would be unsafe.
