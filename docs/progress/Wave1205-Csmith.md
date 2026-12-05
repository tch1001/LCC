# Wave 2026-12-05 — Csmith differential campaign

Task: classify the nine failing Csmith seeds inherited from 2026-11-03, review
the uncommitted glue edits, fix what lies in the unverified C-to-C glue, and
run a fresh campaign against the oracle `/home/degen2/lcc/ccomp`.

Tools: csmith 2.3.0 (`~/.local/csmith`), `tests/csmith/run-csmith.sh`, flags
`-w -fstruct-passing -fpacked-structs`, compile limit 60 s, run limit 10 s.

## 1. Result in one paragraph

Every Csmith program on which `lcc` finishes produces **the same assembly as
`ccomp`, byte for byte**, and the same checksum. No miscompilation, crash or
wrong rejection remains. What remains is a **compile-time** defect in a file
this task does not own: `LCC/Backend/Kildall.lean`, `BBlockSolver.fixpoint`
recomputes the predecessor map on every query, which makes CSE quadratic and
pushes about a third of default-size Csmith programs past the 60 s limit
(`ccomp` needs 2–13 s on them). A two-declaration patch (§4) removes it; it was
validated in a scratch copy of the tree, not applied here.

## 2. The nine inherited seeds

| Seed | 2026-11-03 class | Cause | State now (tree `lcc`, 60 s) | With §4 patch |
|---|---|---|---|---|
| 4  | LCC-REJECT `func_4: type mismatch` | fixed fuel in the C-to-C glue | PASS, asm identical | PASS |
| 16 | LCC-REJECT `func_1: bad definition/use of variable 856` | fixed fuel in the C-to-C glue | PASS, asm identical | PASS |
| 7  | LCC-REJECT `func_47: type mismatch` | fixed fuel (fixed), then CSE compile time | LCC-TIMEOUT (160 s needed) | PASS |
| 10 | LCC-REJECT `func_1: type mismatch` | fixed fuel (fixed), then CSE compile time | LCC-TIMEOUT (68 s) | PASS |
| 2  | LCC-TIMEOUT | CSE compile time (`Kildall.BBlockSolver`) | LCC-TIMEOUT (183 s) | PASS |
| 3  | LCC-TIMEOUT | same | LCC-TIMEOUT (64 s) | PASS |
| 9  | LCC-TIMEOUT | same | LCC-TIMEOUT (158 s) | PASS |
| 11 | LCC-TIMEOUT | same | LCC-TIMEOUT (359 s) | PASS |
| 15 | LCC-TIMEOUT | same | LCC-TIMEOUT (100 s) | PASS |

None of the nine is a miscompilation. Observed, not inferred:

- **Rejections (4, 7, 10, 16).** A binary built from the pre-edit glue
  (`f4e18a8` versions of the eight `LCC/Cparser` files, everything else equal)
  reproduces the four diagnostics exactly; with the edits they disappear.
  The diagnostics are raised by `C2C` on input that the emulation passes left
  half-transformed. The previous agent's explanation — `StructPassing` stopped
  rewriting struct returns/calls (seeds 4, 7, 10) and `Rename` stopped renaming
  shadowed locals (seed 16) when the fuel ran out — matches the messages but
  the per-pass attribution was *not* re-derived here (inferred).
- **Timeouts.** With no limit the unpatched binary compiles all seven; the
  output is identical to `ccomp`'s apart from the `# Command line:` banner
  (the long runs added `-timings`), and the binaries print the same checksum.
  `-timings` puts 93–96 % of the time in the CSE pass:

  | Seed | lcc total | lcc CSE | ccomp total |
  |---|---|---|---|
  | 3  | 63.5 s | 59.9 s | 2.3 s |
  | 10 | 67.3 s | 62.8 s | |
  | 15 | 99.7 s | 90.9 s | |
  | 9  | 158.3 s | 152.3 s | |
  | 7  | 160.1 s | 154.5 s | |
  | 2  | 182.3 s | 174.0 s | |
  | 11 | 358.3 s | 342.0 s | 12.8 s |

  (seven compiles ran concurrently; single-run figure for seed 3 is 57–59 s.)

## 3. Review of the inherited glue edits (commit `ca4aedf`)

The eight files changed only in how recursion fuel is seeded. The OCaml
originals (`cparser/{StructPassing,PackedStructs,Rename,Cleanup,Checks,
Transform,Cprint,Cutil}.ml`) are ordinary unbounded recursions; the Lean ports
thread a `Nat` fuel and return the input unchanged when it reaches zero. The
old seeds were constants (256, 512, 10000). After `Unblock` a function body is
a right-nested `Sseq` chain, one level per statement, and `Rename`/`Cleanup`
spend one unit per list element, so a Csmith function with thousands of
statements exhausted them and the rest of the function was silently left
untransformed.

The edits add node counts (`Cutil.exp_nodes`, `init_nodes`, `stmt_nodes`,
`fundef_nodes`, `program_nodes`, …) and seed each traversal with
`8 * nodes + 1024`. I checked the consumers: no traversal spends more than
three units per node (`Rename`: `exp` → `exp_desc` → `typ`), list walks spend
one per element, and type nesting is covered by the constant. This is a
faithful repair of a port artefact, so the edits were kept. Two additions of
mine in the same commit:

- `Cutil.subst_expr` / `subst_init` (used by `StructPassing` to substitute
  parameters) still had `256`; they now use `exp_budget` / `init_budget`
  (the budget section moved above "Pure substitution").
- `Checks`: the three `iterStmtM 10000` and one `iterInitM 10000` now use
  `stmt_budget` / `init_budget`.

Remaining constant fuels in the glue, left alone because they bound *nesting
depth of types or of one expression*, not program size: `Ceval` (256, constant
expression depth), the type walkers in `Cutil` (`unroll`, `sizeof`, `alignof`,
`compatible`, `combine_types`, … 256), `PackedStructs.canByteSwap`,
`StructPassing.transfType`/`loadWords` (256), `Cleanup.addTyp` and
`Cprint.dcl` (10000). An expression nested more than 256 deep would make
`Ceval` answer "not constant"; not reachable from Csmith, not tested.

## 4. Change needed in a file this task does not own

`LCC/Backend/Kildall.lean` (verified; no owner in this wave).

```lean
def basic_block_map (code) (successors) (entrypoint : Pos) : bbmap :=
  is_basic_block_head (make_predecessors code successors) entrypoint
```

`bbmap` is `Pos → Bool`, so the Lean compiler eta-expands this definition to
four arguments: each call `bb pc` rebuilds `make_predecessors code successors`
(a fold over the whole CFG). `fixpoint` queries `bb` once per node for the
initial worklist and once per successor at every step, so the solver is
quadratic in the function size. In CompCert the extracted OCaml evaluates the
partial application `is_basic_block_head (make_predecessors ...)` once.
Evidence: gdb backtraces of the running compiler show
`PrimIter.iter → BBlockSolver.step → propagate_successors → lean_apply_1 →
basic_block_map → PTree.fold → add_successors → PTree.set`; a standalone Lean
test confirmed that neither `@[inline]` nor an inner `let … fun pc => …` in
`basic_block_map` prevents the recomputation, while a `let` of the predecessor
map in the *caller* does.

Patch (adds two declarations after `BBlockSolver.fixpoint`, changes no existing
definition or theorem statement; `rfl` proof, no axioms):

```lean
def fixpoint_impl (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) : Option (result α) :=
  let preds := make_predecessors code successors
  let bb : bbmap := is_basic_block_head preds entrypoint
  PrimIter.iterate (step code successors transf bb)
    { aval := PMap.init L.top
      worklist := basic_block_list code bb }

@[csimp]
theorem fixpoint_eq_impl : @fixpoint = @fixpoint_impl := rfl
```

Validated in a scratch copy of the tree (`lake build lcc`, 662 jobs, under the
build lock): seed 3 CSE 59.9 s → 1.1 s (total 4.4 s), seed 11 total 358 s →
22 s under load, assembly identical to the unpatched binary's on both.
**Not checked:** the root `lake build` (all proof modules) with the patch, and
`tools/check-proof-boundary.sh`; only the `lcc` closure (which includes
`CSEproof`, `Compiler`) was rebuilt.

## 5. Fresh campaign

Seeds 1001..1300 (300 programs, Csmith defaults), same flags and limits.

**(a) `lcc` + the §4 patch** (scratch binary: tree sources at `29e96f6` plus
the Kildall patch; run completed 2026-12-05):

| | count |
|---|---|
| requested | 300 |
| judged (ccomp and gcc binaries terminate within 10 s) | 264 |
| PASS (same checksum and exit status as ccomp) | 264 |
| fail | 0 |
| excluded, GCC-RUN-TIMEOUT (program does not terminate under gcc and ccomp) | 36 |
| assembly byte-identical to ccomp, judged programs | 264 / 264 |
| assembly byte-identical to ccomp, the 36 excluded programs (separate `lcc -S` run) | 36 / 36 |
| ccomp and gcc disagree (lcc agrees with ccomp) | 2 (seeds 1059: gcc binary prints nothing; 1186: different checksum) |

So on all 300 programs the patched `lcc` emits exactly `ccomp`'s assembly.

The run was repeated with the patched binary rebuilt from HEAD `4a6d699`
(after the C2C, Interp and XTL/Splitting commits landed): again 264/264 PASS,
all assembly-identical, 36 excluded; receipt
`tests/csmith/results/1001-1300-kildall-patched.tsv`. The separate assembly
check of the 36 excluded programs was done only with the first patched binary.

**(b) tree `lcc` (unpatched, HEAD `4a6d699`, binary sha256 `37d9b033…`),
60 s limit, `-j 12`** — receipt `tests/csmith/results/1001-1300.tsv`:

| | count |
|---|---|
| requested | 300 |
| judged | 264 |
| PASS, assembly byte-identical to ccomp | 211 (79.9 % of judged) |
| LCC-TIMEOUT (`lcc -S` > 60 s) | 53 |
| any other failure class | 0 |
| excluded, GCC-RUN-TIMEOUT | 36 |

The script exits 1 on this run. All 53 timeouts pass under (a); the only
failure class is the §4 compile-time defect. (The count of timeouts depends on
machine load: twelve compiles ran concurrently next to other agents' builds.)

Seeds 1..16 with the tree binary: 9 PASS, 7 LCC-TIMEOUT (2 3 7 9 10 11 15);
with the patched binary rebuilt from HEAD `4a6d699`: 16/16 PASS, assembly
identical.

## 6. The script fails closed

`tests/csmith/run-csmith.sh` (commit `29e96f6`) changes made here:

- exit status 0 only if every requested seed produced a well-formed row, at
  least one program was judged, and every judged program is PASS; a worker
  that dies without a row is listed as UNREPORTED and fails the run;
- generator under `timeout`, and its output must contain `platform_main_end`,
  else GEN-FAIL (excluded);
- new excluded class CCOMP-NO-CHECKSUM: the oracle binary must exit 0 and
  print a checksum, so "both printed nothing" cannot be a PASS;
- `gcc` and `libcompcert.a` are checked before starting;
- `SEEDS="2 3 7"` runs an explicit list; `FAILDIR` can be redirected so trial
  binaries do not overwrite the regression inputs.

Checked: `LCC=/bin/false` → LCC-REJECT, exit 1; `CCOMP=/bin/false` →
CCOMP-REJECT (excluded), exit 1; `CSMITH=/bin/false` → GEN-FAIL (excluded),
exit 1; normal run of a passing seed → exit 0. Not checked: the UNREPORTED path
(no worker died during testing).

Excluded programs are never compiled by `lcc` in the script. For the fresh
campaign I compared their assembly separately (§5).

## 7. Commands

```sh
flock /tmp/lcc-wave134-build.lock lake build lcc clightgen   # 685 jobs, ok
bash tests/run.sh                                            # 84/84 run matches
tests/csmith/run-csmith.sh -j 8 1 16                         # the inherited range
SEEDS="2 3 4 7 9 10 11 15 16" tests/csmith/run-csmith.sh 0   # regression seeds only
tests/csmith/run-csmith.sh -j 10 1001 1300                   # fresh campaign
```

## 8. Next step

Apply the §4 patch to `LCC/Backend/Kildall.lean`, run the root `lake build`
and `tools/check-proof-boundary.sh`, then rerun
`tests/csmith/run-csmith.sh -j 10 1001 1300` with the tree binary: the expected
result is the "patched" column of §5.
