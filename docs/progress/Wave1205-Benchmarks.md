# Wave 2026-12-05 — upstream benchmarks and compile time against ccomp

Owner files: `tests/benchmarks/`, `LCC/Backend/{XTL,Splitting,IRC,Regalloc}.lean`,
`LCC/Driver/{Pipeline,Timing}.lean` (performance-only edits), this note.

Status of this note: written in checkpoints because sessions were being
interrupted. Sections say whether a number was **observed** or **inferred**.

## 1. What was run

- Suite: CompCert-small-tests at the pinned revision
  `3cee71da48df9585167d151076371ef3835bb82c`, a fresh clone in a scratch
  directory (`~/lcc/test` was left an uninitialised submodule):
  `git clone https://github.com/AbsInt/CompCert-small-tests && git checkout 3cee71da…`.
- Programs: all 24 of `test/c`, `test/raytracer` (14 units), `test/spass`
  (51 units, 69,081 lines), `test/compression` (arcode, lzw, lzss; 12 units):
  29 programs, 101 translation units, flags from each suite's own Makefile.
- Command:

  ```sh
  UPSTREAM_TEST_DIR=<clone> BENCH_WORK=<empty dir> [BENCH_REPEAT=n] [LCC_TIMINGS=1] \
    bash tests/benchmarks/run-benchmarks.sh [SUITE|SUITE:PROGRAM ...]
  ```

  The script compiles every unit to assembly with `ccomp` and `lcc`, links with
  the same driver, runs both executables as the suite's `make test` does, and
  compares exit status and stdout with each other and with the suite's expected
  results (`Results/<prog>`, `kal.ppm`, `Proof found`, compression round trip).
  It fails closed: a unit that does not compile, a link failure, a timeout, a
  differing output, a selected program the suite does not have, an unreadable
  Makefile, or an empty selection all give a non-zero exit; nothing is skipped.
- Times are user+system CPU seconds from GNU `time` (wall clock is kept in
  `results.tsv`). The host (32 hardware threads) was shared with three other
  agents; load average ranged from about 2 to about 11 during the session, and
  CPU time itself inflated visibly at the high end. Ratios are taken from
  back-to-back ccomp/lcc runs of the same unit and are more reliable than the
  absolute figures.

## 2. Correctness result (observed)

Baseline run, 2026-12-05, binary as found at wave start (`lcc` of 2026-11-03),
`LCC_TIMINGS=1`, one repetition:

**29/29 programs compile with lcc, link, and run with exit status and stdout
equal to the ccomp build and to the suite's expected results. 101/101
translation units compile. Script exit status 0.**

SPASS prints its own CPU-time accounting; its stdout matches after those
lines are removed (the script reports `ok (timing lines differ)`).

Run time of the generated code (CPU s, single run each):

| suite | program | output matches ccomp | expected results | ccomp build | lcc build |
|---|---|---|---|---:|---:|
| c | fib | yes | match | 0.04 | 0.04 |
| c | integr | yes | match | 0.02 | 0.02 |
| c | qsort | yes | match | 0.06 | 0.06 |
| c | fft | yes | match | 0.06 | 0.06 |
| c | fftsp | yes | match | 0.02 | 0.02 |
| c | fftw | yes | match | 0.03 | 0.04 |
| c | sha1 | yes | match | 0.04 | 0.04 |
| c | sha3 | yes | match | 0.02 | 0.02 |
| c | aes | yes | match | 0.04 | 0.05 |
| c | almabench | yes | match | 0.15 | 0.15 |
| c | lists | yes | match | 0.03 | 0.05 |
| c | binarytrees | yes | match | 0.02 | 0.02 |
| c | fannkuch | yes | match | 0.11 | 0.11 |
| c | knucleotide | yes | match | 0.07 | 0.07 |
| c | mandelbrot | yes | match | 0.05 | 0.05 |
| c | nbody | yes | match | 0.08 | 0.08 |
| c | nsieve | yes | match | 0.05 | 0.05 |
| c | nsievebits | yes | match | 0.06 | 0.06 |
| c | spectral | yes | match | 0.10 | 0.10 |
| c | vmach | yes | match | 0.06 | 0.06 |
| c | bisect | yes | match | 0.04 | 0.04 |
| c | chomp | yes | match | 0.10 | 0.10 |
| c | perlin | yes | match | 0.03 | 0.03 |
| c | siphash24 | yes | match | 0.05 | 0.05 |
| raytracer | render | yes | match (`kal.ppm`) | 0.51 | 0.52 |
| spass | spass | yes (timing lines excluded) | `Proof found` | 0.31 | 0.31 |
| compression | arcode | yes | round trip | 0.09 | 0.09 |
| compression | lzw | yes | round trip | 1.19 | 1.23 |
| compression | lzss | yes | round trip | 0.61 | 0.60 |

The upstream programs are short-running at their `make test` inputs, so these
run times are at the resolution of the clock for most of `test/c`; they show no
difference between the two builds beyond noise. The `asm vs ccomp` column of
the baseline run is not usable (see section 6, limitation 1); assembly identity
for these units is taken from the final run in section 5.

## 3. Compile time, baseline (observed)

Same run. CPU seconds summed per suite:

| suite | units | lines | ccomp s | lcc s | lcc/ccomp | max ccomp RSS MB | max lcc RSS MB |
|---|---:|---:|---:|---:|---:|---:|---:|
| c | 24 | 5,388 | 0.79 | 6.89 | 8.7 | 21 | 46 |
| compression | 12 | 4,788 | 0.22 | 2.91 | 13.2 | 17 | 43 |
| raytracer | 14 | 2,568 | 0.52 | 4.99 | 9.6 | 21 | 48 |
| spass | 51 | 69,081 | 18.00 | 150.32 | 8.4 | 67 | 95 |

Per unit: the largest ratio among units where ccomp needs at least 0.1 s is
`spass/top.c`, 1.11 s against 17.36 s (15.6x). Small units show ratios of
11x to 23x that are entirely the fixed start-up cost of section 4.2 (for
example `fib.c`: ccomp 0.01 s, lcc 0.21 s, of which lcc's own
`Total compilation time` is 0.03 s). 28 of 101 units take lcc 1 s or more; the
slowest are `rules-red.c` 17.7 s, `top.c` 17.4 s, `cnf.c` about 14.6 s,
`rules-sort.c` 12.8 s, `rules-inf.c` 12.3 s. Peak memory is not a concern
(95 MB maximum).

`lcc -timings` summed over all 101 units (CPU s):

| pass | lcc | share |
|---|---:|---:|
| Total compilation time | 146.18 | 100 % |
| CSE | 100.21 | 68.6 % |
| C frontend (lex, parse, elaborate, C2C) | 18.70 | 12.8 % |
| Register allocation (oracle 11.06, validation 1.88) | 14.64 | 10.0 % |
| Redundancy elimination | 5.10 | 3.5 % |
| Constant propagation | 4.84 | 3.3 % |
| everything else | < 2.7 | |

The process CPU total is 165 s; the 19 s outside `Total compilation time` is
start-up (about 0.19 s x 101) and `gcc -E`.

Pass-by-pass against `ccomp -timings` on the three slowest units:

| unit | pass | ccomp s | lcc s |
|---|---|---:|---:|
| top.c | CSE | 0.11 | 14.44 |
| top.c | Register allocation | 0.61 | 1.65 |
| top.c | Parsing + Elaboration / C frontend | 0.08 | 0.52 |
| rules-red.c | CSE | 0.36 | 12.28 |
| rules-red.c | Register allocation | 1.05 | 2.36 |
| rules-red.c | Constant propagation | 0.44 | 0.84 |
| rules-red.c | Redundancy elimination | 0.45 | 0.91 |
| rules-sort.c | CSE | 0.21 | 9.45 |
| rules-sort.c | Register allocation | 0.66 | 1.40 |

So: every pass except CSE is within roughly 2x to 3x of the OCaml (the front
end about 6x), and CSE is 35x to 130x slower.

## 4. Where the time goes

Profiles were taken with `tests/benchmarks/gdb-sample.sh` (`perf` is not
permitted on this host).

### 4.1 CSE: predecessor map rebuilt at every basic-block query — NOT in this task's files

**Observed.** In `LCC/Backend/Kildall.lean`:

```lean
def basic_block_map (code : PTree.t A) (successors : A → List Pos)
    (entrypoint : Pos) : bbmap :=
  is_basic_block_head (make_predecessors code successors) entrypoint
```

`bbmap` is `Pos → Bool`, so the Lean compiler emits this as a four-argument
function (`.lake/build/ir/LCC/Backend/Kildall.c`:
`lp_LCC_LCC_BBlockSolver_basic__block__map___redArg(code, successors, entrypoint, pc)`),
and `BBlockSolver.fixpoint`'s `let bb := basic_block_map code successors entrypoint`
is only a partial application. Every `bb pc` — one per successor in
`propagate_successors`, one per node in `basic_block_list` — therefore rebuilds
the whole predecessor map with `make_predecessors`. OCaml evaluates the
argument once when the closure is built. Samples: 190 of 197 samples taken
inside CSE (96 %) on `top.c` and `rules-red.c` are under
`BBlockSolver.basic_block_map` → `PTree.fold` → `add_successors`.

**Proposed fix (typechecked in a scratch file, not applied, run-time effect
not measured).** Add after `BBlockSolver.fixpoint`, changing no existing
definition, statement or proof:

```lean
/-- `fixpoint` with the predecessor map shared by every `bb` query. -/
def fixpointShared (code : PTree.t A) (successors : A → List Pos)
    (transf : Pos → α → α) (entrypoint : Pos) : Option (result α) :=
  let preds := make_predecessors code successors
  let bb : bbmap := is_basic_block_head preds entrypoint
  PrimIter.iterate (step code successors transf bb)
    { aval := PMap.init L.top
      worklist := basic_block_list code bb }

@[csimp] theorem fixpoint_eq_fixpointShared :
    @fixpoint = @fixpointShared := by
  funext A α L code successors transf entrypoint
  rfl
```

Checked with `lake env lean --root=<scratch> KildallFix.lean -c KildallFix.c`
against the tree's `Kildall.olean`: it elaborates, the `rfl` is accepted, and
in the emitted C a client call of `fixpoint` is compiled as `fixpointShared`
with `make_predecessors` called once and `bb` a closure over the result
(`lean_alloc_closure(is_basic_block_head, 3, 2)`). The function computed is
definitionally the same, so the generated assembly cannot change.

**Inferred effect.** Removing 96 % of CSE's 100 s would bring the 101-unit
total from about 165 s to about 70 s of CPU, and the spass ratio from 8.4x to
roughly 3.5x to 4x. This needs a rebuild of every dependent of `Kildall.lean`
and was not done here because the file is outside this task's ownership.

### 4.2 Start-up: 0.19 s per process spent building the parser's item map — NOT in this task's files

**Observed.** `lcc -version` takes 0.19 s of user CPU (0.20 s wall, 39 MB),
three runs. Samples of that process are all in

```
main → initialize_LCC_LCCMain → … → initialize_LCC_LCC_Cparser_Parser__auto
     → lean_obj_once_cold → MenhirLib.Validator_complete.items_map …
```

`LCC/Cparser/Parser_auto.lean:38` (generated by `tools/translate_parser.py:860`)
defines `def itemsMap : StateProdPosMap automaton := Validator_complete.items_map automaton ()`,
a closed constant that the module initializer evaluates at every process
start. Only the completeness certificates use it; the compiler does not. This
fixed cost is the whole of the 11x to 23x ratios on small files, and about
19 s of the 165 s above.

**Not fixed, no fix tested.** Any change to `Parser_auto.lean` invalidates the
kernel-checked certificate modules (10 to 25 GB each to rebuild), so this
needs the parser owner and a planned rebuild; options are to move the constant
to a module that only the certificates import, or to make it a function of
`Unit` (both unverified here).

### 4.3 Register allocator (this task's files)

See section 5 for the two fixes. After them the allocator's profile is
diffuse (sampled with `-fno-cse` so that the allocator is visible: 118 of 290
samples in the oracle, spread over IRC coalescing/colouring, interference
construction, `Splitting`'s solver and liveness; the largest single item is
`IRC.adjacent` materialising a filtered adjacency list inside
`canCoalesceBriggs`/`canCoalesceGeorge`, 11 of 118). No further quadratic
behaviour was found. Not optimised further.

### 4.4 Other passes (not this task's files; measured only)

- C front end: 18.7 s summed, about 6x ccomp's Parsing+Elaboration on the
  units checked. The 13 front-end samples are spread over the lexer, the
  Menhir interpreter, `Elab` and `Cleanup`; no single hot spot was identified.
- Constant propagation, redundancy elimination, allocation validation: each
  about 2x ccomp.

## 5. Performance edits (commit `4a6d699`)

1. `LCC/Backend/XTL.lean`, `transform_basic_blocks`: the termination bound
   `(PTree.elements f.fn_code).length + 1` was recomputed for every extended
   basic-block head, i.e. the whole code was enumerated once per block
   (quadratic). It is now computed once.
2. `LCC/Backend/Splitting.lean`, live-range solver: `LRMap.lub` sorted the
   joined map for every predecessor and `LRMap.beq` sorted both operands at
   every propagation. Now the join input is sorted at most once per solver
   step (lazily, not at all when every predecessor is new), `beq` walks both
   tries in their common structural order, keys are converted to `Nat` once
   per binding instead of twice per comparison, and `lub` no longer re-stores
   an unchanged binding. `beq`'s result is the same function of its inputs;
   the only effect whose order changes is path compression inside `repr`,
   which alters no representative.

**Output identity (observed).** `-S` and `-dltl` output of the binary built
immediately before the edits and of the binary built with them were compared
for the 84 corpus programs and the 101 benchmark units: 185 of 185 `.s` files
byte-identical (excluding the `# Command line:` comment, which quotes the
output path) and 185 of 185 `.ltl` files byte-identical; 4.46 MB of assembly.
`bash tests/run.sh` on the resulting binary: 84 byte-identical to ccomp,
84/84 run matches, exit 0.

**Effect (observed, noisy).** `LCC_PROFILE_PASSES=1` sums over the spass
directory, before → after, one run each under load: allocator spill phase
3.88 s → 0.35 s (-91 %), splitting 6.25 s → 4.00 s (-36 %), allocation oracle
31.3 s → 22.7 s (-27 %), register allocation as a whole 37.8 s → 28.5 s
(-24 %). Unrelated passes moved by -3 % to -9 % between the two runs, so
about 5 points of each figure is load drift. (Absolute values in that
measurement are doubled because the helper also compiled the `.parsed.c` and
`.light.c` dumps lying in the directory; the before/after ratio is
unaffected.) On whole-compile time this is about 3 % while CSE dominates.

## 6. Limitations and what was not measured

1. In the baseline run the `asm vs ccomp` column reads `differs` everywhere
   because `-timings` appears in the `# Command line:` comment of lcc's
   assembly; the script now leaves that comment out of the comparison.
2. Run times of generated code are single runs of very short programs; no
   statistically meaningful run-time comparison was made and none is claimed.
3. The run-time effect of the two out-of-scope fixes (4.1, 4.2) is inferred,
   not measured.
4. Upstream `bench` inputs (`spass problem.dfg`, the `xtime.ml` harness) were
   not used, only the `make test` inputs.
5. No `-g`, `-O0` or other option variants were benchmarked.

## 7. Next steps

1. Owner of `LCC/Backend/Kildall.lean`: apply the `csimp` addition of 4.1,
   rebuild, re-run `tests/benchmarks/run-benchmarks.sh` and `tests/run.sh`.
2. Parser owner: remove `itemsMap` from the executable's initialisation path
   (4.2) at the next planned certificate rebuild.
3. After 1, re-profile: the allocator and the front end become the largest
   passes.
