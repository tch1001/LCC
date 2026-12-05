# Wave 2026-12-05 — string-literal numbering fidelity

Owned paths: `LCC/Cfrontend/C2C.lean`, `LCC/Lib/OCamlHashtbl.lean`,
`tests/assembly-review.sh`, and this note. Shared branch: `wave-2026-12-05`.
No changes to the orchestrator's status documents or other owners' files.

## Source audit and first checkpoint

Read `docs/STATE.md`, `AGENTS.md`, the final in-flight section of
`PROGRESS.md`, and `Frontend-e2e.md` §5(c). The untracked November draft of
`OCamlHashtbl.lean` was not buildable: its byte-string fixture used unsupported
`\u{...}` syntax, two ordinary comments were declaration doc comments before
`#guard`, and a newline before `.replace` parsed as a function application.
These syntax errors and a deprecated `String.mk` call are fixed. The actual
hash/table algorithm matches the inspected source for the supported key types.

`opam var prefix --switch=default` returned `/home/degen2/.opam/default`;
`/home/degen2/.opam/default/bin/ocamlc -version` returned `5.4.0`.
Source audit used that prefix's `lib/ocaml/hashtbl.ml` and
`.opam-switch/sources/ocaml-compiler.5.4.0/runtime/{hash.c,ints.c}`, together
with `/home/degen2/lcc/cfrontend/C2C.ml` and `cparser/C.mli`:

- Narrow keys are OCaml byte strings. The Lean elaborator stores each byte
  as one character, so hashing must use those values, not the Lean string's
  UTF-8 encoding (e.g. byte 255 is one byte).
- Wide keys are `(int64 list * ikind)`, with boxed `int64` custom hashes
  `hi xor lo`, list/tuple headers, and the immediate constructor index for
  `ikind` (`IInt = 4`, `IUShort = 7`, all twelve mapped explicitly).
- Both tables are `Hashtbl.create 47`: minimum 16, rounded to a power of two,
  hence 64 buckets; nonrandomized seed zero; `hash = hash_param 10 100`.
  OCaml's hash traversal is breadth first, mixing headers without consuming
  the meaningful-value budget. Only ten meaningful values are examined.
- Add prepends; growth occurs strictly above twice the bucket count, and
  rehashing preserves chain order. Fold visits ascending buckets and then
  each chain head first. `globals_for_strings` prepends the results of the
  wide fold, then the narrow fold. Clear retains the bucket capacity.

The draft's hash and table fixtures were independently rechecked with
`/home/degen2/.opam/default/bin/ocaml /tmp/lcc-string-ocaml-reference.ml`:
`OCaml 5.4 hash and table fixtures: PASS`. That script checks all the fixed
hash constants in the Lean file, complete fold orders for 10/128/129/200/300
`kN` keys, duplicate add/replace/remove behavior, and clear/reset capacities.
The corresponding Lean `#guard`s all pass too. This is tested unverified
glue, not a new semantic theorem or a runtime-wide model of all OCaml values.
Randomized hash tables and physically impossible maximum-size arrays are
outside this emulation's scope.

C2C now reconstructs the OCaml tables at global emission, sorting the existing
lookup-cache bindings by their generated `__stringlit_N` suffix before adding
them. This is the literal creation order even if source names occupy some
suffixes or canonical export replaces numeric atom IDs. It preserves the
public cache interface used by `LCC/Export/Runtime.lean`; no out-of-ownership
change is needed there. C2C retains the resulting bucket capacities in its
state across conversions. Ordinary lookup and duplicate coalescing still use
the existing maps.

Commands/results so far:

- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.OCamlHashtbl` initially
  failed on the draft's string escape; the subsequent focused build exposed
  the remaining draft syntax errors. All are resolved.
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.OCamlHashtbl LCC.Cfrontend.C2C lcc clightgen`
  passes, 685 jobs (`/tmp/lcc-string-build.log`). Both changed modules were
  built explicitly; no parser validator rebuild or Mathlib expansion occurred.
- `bash tests/run.sh > /tmp/lcc-string-corpus-hash-only.log 2>&1` finished at
  71 identical assemblies, 12 string-label differences, and one harness
  failure: `60_recursion LCC-HARNESS-FAIL ... could not obtain lcc assembly
  status (wrapper exit 1)`. The harness did not preserve the underlying cause;
  concurrent binary replacement is possible but unproven. Immediate retry
  `bash tests/run.sh -v 60_recursion` passed: identical assembly, exit 13.

First checkpoint: `451dcb6` (`Reproduce OCaml hash-table order for string literal globals`).

## Literal discovery order and strict regression gate

The 12 residual cases after the hash-only change were `15_printf`,
`49_hashtable`, `50_qsort_callback`, `51_miniprintf`, `52_strlib`,
`57_floatconv`, `59_statemachine`, `62_initializers`, `64_knr`, `65_macros`,
`83_preprocessor_rescan`, and `84_preprocessor_conditionals`. C2C still
translated some arguments and branches left to right, assigning different
names before the now-correct table fold.

Compared each affected case with `cfrontend/C2C.ml`. The translation now
visits call arguments tail first, call arguments before the function,
ordinary binary/comma/logical operands right first, conditional/selection
branches right first, `if`'s else branch before its then branch, and `for`'s
body/step/init after its separately bound test. Labels and union initializer
field names are interned after their converted contents. Explicit upstream
`let` sequencing stays intact: assignment operands, statement sequences,
and the `let ... and ...` bindings in array indexing. An OCaml 5.4 probe
confirmed `let ... and ...` visits left then right, while application
arguments are visited right to left. These are translation-state effects;
the resulting Csyntax operand/statement ordering has not changed.

`tests/assembly-review.sh` now requires raw assembly byte equality for all
84 corpus cases (honoring `// FLAGS:`), plus eleven generated probes:

- 10/128/129/256/257/300 narrow keys, plus duplicates;
- 10/129/257 wide keys with a shared nine-character prefix (identical
  truncated hashes), empty and large-valued wide characters, and duplicates;
- byte lengths modulo four, empty strings, embedded NULs, high bytes,
  mixed narrow/wide keys, and user globals occupying literal names;
- call/branch/loop/operator/selection discovery order.

The original four canonical-form checks and object `.text` comparisons are
retained. No comparison in `tests/run.sh` or `assembly-normalize.py` changed.
The new raw equality requirement is stricter than the old permutation gate.

Verification after discovery-order changes:

- `flock /tmp/lcc-wave134-build.lock lake build LCC.Cfrontend.C2C lcc clightgen`
  passed, 685 jobs (`/tmp/lcc-string-order-build.log`). A missing `do` in the
  first edit of the expression-list branch was fixed before this passing run.
- `bash tests/run.sh > /tmp/lcc-string-corpus-final.log 2>&1`: **84/84 exact
  assemblies, 84/84 run matches, zero string-label or unexplained differences**.
- `bash tests/assembly-review.sh > /tmp/lcc-string-assembly-review.log 2>&1`:
  **95/95 raw assembly matches**, all `.text` comparisons pass. Receipts,
  original sources, assembly, diffs, and compiler/artifact hashes are under
  `/tmp/lcc-assembly-review.MZ4AlF`.
- `TEST_DIR=/tmp/lcc-assembly-review.MZ4AlF/generated bash tests/run.sh`:
  **11/11 exact assemblies and 11/11 run matches**
  (`/tmp/lcc-string-probe-runs.log`).
- `bash tests/input-robustness.sh`: passes both 256 KiB array and pointer
  literal runtime byte checks and strict invalid-UTF-8 rejection. Reference /
  candidate seconds: 2.18 / 2.82 (array), 1.77 / 2.69 (literal). Artifacts:
  `/tmp/lcc-input-robustness.veyLe1`.
- `bash tests/export-smoke.sh`: passes, including canonical string-cache
  replay regressions and twelve Coq typechecks
  (`/tmp/lcc-string-export-smoke.log`).
- `bash tools/check-proof-boundary.sh --scan-only`: passes (157 local modules;
  runtime glue excluded). The helper has no imports; it adds no Mathlib
  dependency to either executable. It is transitively in the root through
  the existing C2C import, and was explicitly built.
- `flock /tmp/lcc-wave134-build.lock lake build LCC.Driver.Compiler LCC.Driver.Complements LCC.Driver.CompilerTrace`:
  passes, 158 jobs (`/tmp/lcc-string-proof-build.log`).
- `flock /tmp/lcc-wave134-build.lock lake env lean -DwarningAsError=true tests/ProofBoundary.lean`:
  passes; all five principal theorem reports are exactly
  `[propext, Classical.choice, Quot.sound]`
  (`/tmp/lcc-string-proof-axioms.log`). The full proof-gate script was split
  into its scan/build/query commands so its `lake env` query also held the
  wave build lock.
- `rg -n 'sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|@\[extern\]' LCC/Cfrontend/C2C.lean LCC/Lib/OCamlHashtbl.lean`:
  no matches (exit 1). `git diff --check` on the four owned paths passes.
- `bash -n tests/assembly-review.sh`: passes. A wrapper around the real
  compiler that only adds 1000 to every literal suffix was rejected by
  `LCC=/tmp/lcc-string-rename-injection.py bash tests/assembly-review.sh`,
  exit 1: `assembly mismatch: 13_globals_init`. The retained diff is
  `/tmp/lcc-assembly-review.35g2ON/13_globals_init/raw.diff`. This deliberately
  injected fault confirms the strict gate rejects even pure label renaming.
- Final explicit module build:
  `flock /tmp/lcc-wave134-build.lock lake build LCC.Lib.OCamlHashtbl LCC.Cfrontend.C2C`
  passes, 60 jobs (`/tmp/lcc-string-final-modules.log`).
- Required final executable build:
  `flock /tmp/lcc-wave134-build.lock lake build lcc clightgen` passes,
  685 jobs (`/tmp/lcc-string-final-build.log`). Other owners' concurrent
  frontend edits were included in this build; no parser validator rebuilt.
- Immediately after that build,
  `bash tests/run.sh > /tmp/lcc-string-corpus-after-final-build.log 2>&1`
  again passes: **84/84 byte-identical assemblies, 84/84 run matches,
  zero differing/unexplained cases, 84 complete and unique receipt rows**.
  No unresolved failure remains in this task's checks.

No corpus residue remains. No verified statements have changed; no proof
obligations or proof shortcuts are introduced. Full root/release validation,
parser theorem queries, and randomized-OCaml compatibility are not claimed.
The orchestrator should integrate these verified counts into `PROGRESS.md`,
`README.md`, and `docs/STATE.md`; no other task owner needs a code change for
this fix. Exact next step: integrate the counts above, then run the full
release validator if designating a new engineering candidate.
