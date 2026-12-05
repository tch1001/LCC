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

Per unit: among units where ccomp needs at least 0.1 s, six exceed 10x:
`flags.c` 23.5x (0.17 s against 3.99 s), `analyze.c` 23.4x (0.36 / 8.41),
`top.c` 15.6x (1.11 / 17.36), `dfgparser.c` 15.2x, `options.c` 12.1x,
`closure.c` 11.3x; these two exceed the provisional 20x criterion of
docs/production-readiness.md. Small units show ratios of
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

## 8. Final run after the allocator edits (observed)

Binary: `lake build lcc` at `4a6d699` plus the other tasks' commits up to `29e96f6` (sha256 `37d9b033…`), 2026-12-05 21:48 +08, load average about 10 to 14.

### 8.1 test/c, raytracer, compression — `BENCH_REPEAT=3`

Result line: `PASS: 28 programs built by both compilers with matching runs`. All 50 units' assembly is byte-identical to ccomp's.

Compile times are user+system CPU seconds (minimum of 3); ratio uses a 0.01 s floor on ccomp.

| suite | program | file | lines | ccomp s | ccomp RSS MB | lcc s | lcc RSS MB | lcc/ccomp | asm vs ccomp | status |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| c | fib | fib.c | 19 | 0.01 | 14 | 0.23 | 41 | 23.0 | identical | ok |
| c | integr | integr.c | 32 | 0.01 | 15 | 0.23 | 40 | 23.0 | identical | ok |
| c | qsort | qsort.c | 50 | 0.02 | 15 | 0.23 | 41 | 11.5 | identical | ok |
| c | fft | fft.c | 193 | 0.05 | 17 | 0.37 | 44 | 7.4 | identical | ok |
| c | fftsp | fftsp.c | 198 | 0.06 | 17 | 0.38 | 42 | 6.3 | identical | ok |
| c | fftw | fftw.c | 91 | 0.03 | 16 | 0.25 | 40 | 8.3 | identical | ok |
| c | sha1 | sha1.c | 236 | 0.02 | 16 | 0.27 | 41 | 13.5 | identical | ok |
| c | sha3 | sha3.c | 223 | 0.06 | 18 | 0.41 | 43 | 6.8 | identical | ok |
| c | aes | aes.c | 1446 | 0.10 | 21 | 0.63 | 46 | 6.3 | identical | ok |
| c | almabench | almabench.c | 351 | 0.07 | 19 | 0.50 | 45 | 7.1 | identical | ok |
| c | lists | lists.c | 81 | 0.01 | 16 | 0.23 | 41 | 23.0 | identical | ok |
| c | binarytrees | binarytrees.c | 164 | 0.03 | 16 | 0.28 | 41 | 9.3 | identical | ok |
| c | fannkuch | fannkuch.c | 154 | 0.02 | 16 | 0.26 | 41 | 13.0 | identical | ok |
| c | knucleotide | knucleotide.c | 376 | 0.03 | 16 | 0.28 | 41 | 9.3 | identical | ok |
| c | mandelbrot | mandelbrot.c | 92 | 0.02 | 15 | 0.24 | 41 | 12.0 | identical | ok |
| c | nbody | nbody.c | 174 | 0.04 | 17 | 0.32 | 41 | 8.0 | identical | ok |
| c | nsieve | nsieve.c | 63 | 0.02 | 15 | 0.24 | 41 | 12.0 | identical | ok |
| c | nsievebits | nsievebits.c | 79 | 0.02 | 16 | 0.25 | 40 | 12.5 | identical | ok |
| c | spectral | spectral.c | 81 | 0.02 | 17 | 0.29 | 41 | 14.5 | identical | ok |
| c | vmach | vmach.c | 211 | 0.02 | 16 | 0.27 | 41 | 13.5 | identical | ok |
| c | bisect | bisect.c | 377 | 0.04 | 17 | 0.33 | 43 | 8.2 | identical | ok |
| c | chomp | chomp.c | 364 | 0.03 | 16 | 0.27 | 41 | 9.0 | identical | ok |
| c | perlin | perlin.c | 77 | 0.05 | 18 | 0.34 | 41 | 6.8 | identical | ok |
| c | siphash24 | siphash24.c | 256 | 0.03 | 17 | 0.31 | 43 | 10.3 | identical | ok |
| raytracer | render | memory.c | 60 | 0.02 | 16 | 0.28 | 43 | 14.0 | identical | ok |
| raytracer | render | gmllexer.c | 297 | 0.04 | 18 | 0.38 | 42 | 9.5 | identical | ok |
| raytracer | render | gmlparser.c | 102 | 0.02 | 17 | 0.29 | 43 | 14.5 | identical | ok |
| raytracer | render | eval.c | 682 | 0.13 | 21 | 1.05 | 48 | 8.1 | identical | ok |
| raytracer | render | arrays.c | 30 | 0.02 | 16 | 0.29 | 42 | 14.5 | identical | ok |
| raytracer | render | vector.c | 74 | 0.02 | 17 | 0.28 | 44 | 14.0 | identical | ok |
| raytracer | render | matrix.c | 102 | 0.03 | 17 | 0.31 | 43 | 10.3 | identical | ok |
| raytracer | render | object.c | 215 | 0.03 | 18 | 0.34 | 44 | 11.3 | identical | ok |
| raytracer | render | intersect.c | 416 | 0.07 | 19 | 0.50 | 44 | 7.1 | identical | ok |
| raytracer | render | surface.c | 148 | 0.03 | 17 | 0.33 | 43 | 11.0 | identical | ok |
| raytracer | render | light.c | 124 | 0.05 | 18 | 0.37 | 43 | 7.4 | identical | ok |
| raytracer | render | simplify.c | 177 | 0.04 | 18 | 0.36 | 43 | 9.0 | identical | ok |
| raytracer | render | render.c | 128 | 0.04 | 17 | 0.37 | 43 | 9.2 | identical | ok |
| raytracer | render | main.c | 13 | 0.02 | 16 | 0.28 | 43 | 14.0 | identical | ok |
| compression | arcode | optlist.c | 228 | 0.02 | 15 | 0.25 | 41 | 12.5 | identical | ok |
| compression | arcode | bitfile.c | 1043 | 0.02 | 17 | 0.28 | 41 | 14.0 | identical | ok |
| compression | arcode | arcode.c | 926 | 0.04 | 17 | 0.30 | 43 | 7.5 | identical | ok |
| compression | arcode | armain.c | 266 | 0.02 | 16 | 0.27 | 41 | 13.5 | identical | ok |
| compression | lzw | lzwencode.c | 465 | 0.02 | 16 | 0.26 | 41 | 13.0 | identical | ok |
| compression | lzw | lzwdecode.c | 306 | 0.02 | 16 | 0.25 | 41 | 12.5 | identical | ok |
| compression | lzw | lzwmain.c | 260 | 0.02 | 16 | 0.27 | 41 | 13.5 | identical | ok |
| compression | lzss | lzvars.c | 76 | 0.00 | 12 | 0.20 | 38 | 20.0 | identical | ok |
| compression | lzss | lzhash.c | 358 | 0.02 | 15 | 0.24 | 41 | 12.0 | identical | ok |
| compression | lzss | lzencode.c | 300 | 0.02 | 16 | 0.25 | 41 | 12.5 | identical | ok |
| compression | lzss | lzdecode.c | 282 | 0.01 | 15 | 0.27 | 41 | 27.0 | identical | ok |
| compression | lzss | lzssmain.c | 278 | 0.02 | 16 | 0.25 | 41 | 12.5 | identical | ok |

| suite | program | run (ccomp vs lcc) | expected results | run CPU s, ccomp build | run CPU s, lcc build | note |
|---|---|---|---|---:|---:|---|
| c | fib | ok exit=0 | match | 0.04 | 0.04 |  |
| c | integr | ok exit=0 | match | 0.02 | 0.02 |  |
| c | qsort | ok exit=0 | match | 0.07 | 0.07 |  |
| c | fft | ok exit=0 | match | 0.06 | 0.06 |  |
| c | fftsp | ok exit=0 | match | 0.02 | 0.02 |  |
| c | fftw | ok exit=0 | match | 0.02 | 0.02 |  |
| c | sha1 | ok exit=0 | match | 0.04 | 0.03 |  |
| c | sha3 | ok exit=0 | match | 0.02 | 0.02 |  |
| c | aes | ok exit=0 | match | 0.04 | 0.04 |  |
| c | almabench | ok exit=0 | match | 0.16 | 0.16 |  |
| c | lists | ok exit=0 | match | 0.03 | 0.03 |  |
| c | binarytrees | ok exit=0 | match | 0.01 | 0.01 |  |
| c | fannkuch | ok exit=0 | match | 0.12 | 0.12 |  |
| c | knucleotide | ok exit=0 | match | 0.07 | 0.07 |  |
| c | mandelbrot | ok exit=0 | match | 0.05 | 0.05 |  |
| c | nbody | ok exit=0 | match | 0.09 | 0.08 |  |
| c | nsieve | ok exit=0 | match | 0.06 | 0.06 |  |
| c | nsievebits | ok exit=0 | match | 0.06 | 0.06 |  |
| c | spectral | ok exit=0 | match | 0.11 | 0.11 |  |
| c | vmach | ok exit=0 | match | 0.07 | 0.06 |  |
| c | bisect | ok exit=0 | match | 0.04 | 0.04 |  |
| c | chomp | ok exit=0 | match | 0.10 | 0.10 |  |
| c | perlin | ok exit=0 | match | 0.03 | 0.03 |  |
| c | siphash24 | ok exit=0 | match | 0.05 | 0.05 |  |
| raytracer | render | ok exit=0 | match | 0.55 | 0.55 | kal.ppm vs Results/kal.ppm |
| compression | arcode | ok exit=0 | match | 0.10 | 0.11 | round trip of words |
| compression | lzw | ok exit=0 | match | 1.35 | 1.37 | round trip of words |
| compression | lzss | ok exit=0 | match | 0.62 | 0.63 | round trip of words |

| suite | units | lines | asm identical | ccomp total s | lcc total s | ratio | max ccomp RSS MB | max lcc RSS MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| c | 24 | 5388 | 24 | 0.81 | 7.41 | 9.1 | 21 | 46 |
| compression | 12 | 4788 | 12 | 0.23 | 3.09 | 13.4 | 17 | 43 |
| raytracer | 14 | 2568 | 14 | 0.56 | 5.43 | 9.7 | 21 | 48 |

### 8.2 test/spass — `BENCH_REPEAT=2`

Result line: `PASS: 1 programs built by both compilers with matching runs`. All 51 units' assembly is byte-identical to ccomp's.

Compile times are user+system CPU seconds (minimum of 2); ratio uses a 0.01 s floor on ccomp.

| suite | program | file | lines | ccomp s | ccomp RSS MB | lcc s | lcc RSS MB | lcc/ccomp | asm vs ccomp | status |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| spass | spass | analyze.c | 774 | 0.43 | 31 | 9.34 | 57 | 21.7 | identical | ok |
| spass | spass | clause.c | 5008 | 0.67 | 41 | 3.02 | 67 | 4.5 | identical | ok |
| spass | spass | clock.c | 223 | 0.02 | 16 | 0.24 | 41 | 12.0 | identical | ok |
| spass | spass | closure.c | 441 | 0.19 | 24 | 2.25 | 49 | 11.8 | identical | ok |
| spass | spass | cnf.c | 4787 | 1.81 | 67 | 16.25 | 96 | 9.0 | identical | ok |
| spass | spass | component.c | 266 | 0.06 | 19 | 0.48 | 44 | 8.0 | identical | ok |
| spass | spass | condensing.c | 100 | 0.11 | 23 | 0.63 | 49 | 5.7 | identical | ok |
| spass | spass | context.c | 636 | 0.10 | 20 | 0.64 | 47 | 6.4 | identical | ok |
| spass | spass | defs.c | 1359 | 0.38 | 30 | 1.99 | 54 | 5.2 | identical | ok |
| spass | spass | dfgparser.c | 3714 | 0.72 | 42 | 9.55 | 63 | 13.3 | identical | ok |
| spass | spass | dfgscanner.c | 5174 | 0.26 | 35 | 1.44 | 72 | 5.5 | identical | ok |
| spass | spass | doc-proof.c | 247 | 0.16 | 27 | 1.31 | 52 | 8.2 | identical | ok |
| spass | spass | flags.c | 810 | 0.20 | 31 | 4.22 | 54 | 21.1 | identical | ok |
| spass | spass | foldfg.c | 2444 | 0.39 | 29 | 2.23 | 58 | 5.7 | identical | ok |
| spass | spass | graph.c | 318 | 0.04 | 17 | 0.35 | 42 | 8.8 | identical | ok |
| spass | spass | hash.c | 115 | 0.03 | 17 | 0.31 | 41 | 10.3 | identical | ok |
| spass | spass | hasharray.c | 138 | 0.04 | 17 | 0.32 | 41 | 8.0 | identical | ok |
| spass | spass | iaparser.c | 1759 | 0.29 | 29 | 2.55 | 51 | 8.8 | identical | ok |
| spass | spass | iascanner.c | 1991 | 0.09 | 21 | 0.65 | 49 | 7.2 | identical | ok |
| spass | spass | kbo.c | 593 | 0.11 | 23 | 0.93 | 47 | 8.5 | identical | ok |
| spass | spass | list.c | 1660 | 0.12 | 20 | 0.57 | 48 | 4.8 | identical | ok |
| spass | spass | memory.c | 1595 | 0.05 | 17 | 0.33 | 43 | 6.6 | identical | ok |
| spass | spass | misc.c | 147 | 0.02 | 16 | 0.24 | 41 | 12.0 | identical | ok |
| spass | spass | options.c | 1889 | 0.21 | 24 | 2.46 | 51 | 11.7 | identical | ok |
| spass | spass | order.c | 516 | 0.09 | 22 | 0.68 | 47 | 7.6 | identical | ok |
| spass | spass | partition.c | 287 | 0.03 | 16 | 0.28 | 41 | 9.3 | identical | ok |
| spass | spass | proofcheck.c | 1391 | 0.34 | 28 | 2.03 | 52 | 6.0 | identical | ok |
| spass | spass | renaming.c | 1508 | 0.34 | 29 | 2.37 | 55 | 7.0 | identical | ok |
| spass | spass | resolution.c | 178 | 0.09 | 24 | 0.62 | 49 | 6.9 | identical | ok |
| spass | spass | rpos.c | 521 | 0.13 | 22 | 1.12 | 47 | 8.6 | identical | ok |
| spass | spass | rules-inf.c | 4281 | 2.33 | 49 | 12.99 | 79 | 5.6 | identical | ok |
| spass | spass | rules-red.c | 4508 | 2.85 | 59 | 17.93 | 87 | 6.3 | identical | ok |
| spass | spass | rules-sort.c | 1763 | 1.62 | 53 | 12.38 | 74 | 7.6 | identical | ok |
| spass | spass | rules-split.c | 460 | 0.15 | 25 | 1.24 | 49 | 8.3 | identical | ok |
| spass | spass | rules-ur.c | 385 | 0.20 | 26 | 1.55 | 49 | 7.8 | identical | ok |
| spass | spass | search.c | 1271 | 0.31 | 30 | 2.24 | 56 | 7.2 | identical | ok |
| spass | spass | sharing.c | 1143 | 0.12 | 23 | 0.77 | 47 | 6.4 | identical | ok |
| spass | spass | sort.c | 1974 | 0.69 | 38 | 3.86 | 63 | 5.6 | identical | ok |
| spass | spass | st.c | 1691 | 0.25 | 26 | 1.80 | 53 | 7.2 | identical | ok |
| spass | spass | stack.c | 55 | 0.01 | 15 | 0.22 | 41 | 22.0 | identical | ok |
| spass | spass | strings.c | 325 | 0.04 | 18 | 0.33 | 43 | 8.2 | identical | ok |
| spass | spass | subst.c | 647 | 0.07 | 20 | 0.46 | 47 | 6.6 | identical | ok |
| spass | spass | subsumption.c | 2041 | 1.09 | 38 | 7.57 | 66 | 6.9 | identical | ok |
| spass | spass | symbol.c | 1020 | 0.18 | 21 | 0.88 | 48 | 4.9 | identical | ok |
| spass | spass | table.c | 553 | 0.07 | 19 | 0.56 | 45 | 8.0 | identical | ok |
| spass | spass | tableau.c | 880 | 0.15 | 25 | 0.93 | 49 | 6.2 | identical | ok |
| spass | spass | term.c | 2551 | 0.22 | 25 | 1.17 | 53 | 5.3 | identical | ok |
| spass | spass | terminator.c | 319 | 0.23 | 26 | 1.82 | 51 | 7.9 | identical | ok |
| spass | spass | top.c | 1648 | 1.18 | 60 | 18.23 | 72 | 15.4 | identical | ok |
| spass | spass | unify.c | 857 | 0.16 | 22 | 1.20 | 49 | 7.5 | identical | ok |
| spass | spass | vector.c | 120 | 0.01 | 15 | 0.25 | 41 | 25.0 | identical | ok |

| suite | program | run (ccomp vs lcc) | expected results | run CPU s, ccomp build | run CPU s, lcc build | note |
|---|---|---|---|---:|---:|---|
| spass | spass | ok (timing lines differ) exit=0 | match | 0.33 | 0.33 | 'Proof found' as make test |

| suite | units | lines | asm identical | ccomp total s | lcc total s | ratio | max ccomp RSS MB | max lcc RSS MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| spass | 51 | 69081 | 51 | 19.45 | 157.78 | 8.1 | 67 | 96 |

### 8.3 Summary

29/29 programs and 101/101 units compile; every run matches ccomp and the expected results; 101/101 assembly files are byte-identical to ccomp's, so equal run times are expected and observed. `bash tests/run.sh` on the same binary: 84 byte-identical, 84/84 run matches, exit 0.

## 9. Kildall fix applied (commit `d4dd475`) — observed

The section 4.1 addition (`BBlockSolver.fixpointShared` and the `@[csimp]`
lemma `fixpoint_eq_fixpointShared`, proved by `funext …; rfl`) is now in
`LCC/Backend/Kildall.lean`. Nothing else in the file or its dependents was
changed. Sections 4.1 and 7 item 1 above are therefore done.

### 9.1 Before / after

Before = section 8 (binary `37d9b033…`, load average about 8 to 14).
After = binary `0e319d0d…` built from `d4dd475`, same script, same
`BENCH_REPEAT` (3 for c/raytracer/compression, 2 for spass), 2026-12-05
21:58–22:00 +08, load average falling from about 8 to about 3 (the
`tests/run.sh` corpus ran concurrently for the first minute). CPU seconds.

| suite | units | ccomp before | lcc before | ratio before | ccomp after | lcc after | ratio after |
|---|---:|---:|---:|---:|---:|---:|---:|
| c | 24 | 0.81 | 7.41 | 9.1 | 0.73 | 6.48 | 8.9 |
| compression | 12 | 0.23 | 3.09 | 13.4 | 0.19 | 2.69 | 14.2 |
| raytracer | 14 | 0.56 | 5.43 | 9.7 | 0.52 | 4.30 | 8.3 |
| spass | 51 | 19.45 | 157.78 | 8.1 | 17.58 | 51.93 | 3.0 |

| unit | ccomp before | lcc before | ratio before | ccomp after | lcc after | ratio after |
|---|---:|---:|---:|---:|---:|---:|
| spass/flags.c | 0.20 | 4.22 | 21.1 | 0.17 | 0.54 | 3.2 |
| spass/analyze.c | 0.43 | 9.34 | 21.7 | 0.39 | 1.20 | 3.1 |
| spass/top.c | 1.18 | 18.23 | 15.4 | 1.06 | 2.40 | 2.3 |
| spass/rules-red.c | 2.85 | 17.93 | 6.3 | 2.55 | 5.42 | 2.1 |
| spass/cnf.c | 1.81 | 16.25 | 9.0 | 1.59 | 3.61 | 2.3 |

After the fix the largest ratio among units where ccomp needs at least 0.1 s
is 5.9x (`spass/tableau.c`), and the slowest unit is `rules-red.c` at 5.4 s.
No unit with a measurable ccomp time exceeds the provisional 20x criterion.
The small suites barely move because they are dominated by the 0.19 s
start-up cost of section 4.2, which is unchanged: units where ccomp takes
0.01–0.02 s still show 11x–24x. `lcc -timings` on `top.c` after the fix:
total 2.65 s, register allocation 1.29 s, C frontend 0.57 s, constant
propagation 0.26 s; CSE is no longer among the five largest passes.

### 9.2 Gates

| command | result |
|---|---|
| `flock /tmp/lcc-wave134-build.lock lake build LCC.Backend.Kildall` | success |
| `LEAN_NUM_THREADS=4 flock … lake build lcc clightgen` | success, 685 jobs; no `LCC.Cparser.Parser*` module rebuilt |
| `LEAN_NUM_THREADS=4 flock … lake build` (root) | success, 1,889 jobs; no parser module rebuilt |
| `bash tests/run.sh` | exit 0: 84 assembly byte-identical to ccomp, 84/84 run matches |
| `tests/benchmarks/run-benchmarks.sh c raytracer compression` and `… spass` | both PASS: 29/29 programs, 101/101 units, all runs match; 101/101 `.s` identical to ccomp |
| direct `cmp` of the 101 lcc `.s` files, section 8 run vs this run | 0 differ |
| `LEAN_NUM_THREADS=4 bash tools/check-proof-boundary.sh` | exit 0, `proof boundary checks passed`; the five theorems each print `[propext, Classical.choice, Quot.sound]` |

Notes on the gates:

- This Lake has no `-j` option (`error: unknown short option '-j'`);
  `LEAN_NUM_THREADS=4` was used instead, as `tools/build.sh` does with 2.
- `tools/check-proof-boundary.sh` calls `rg --pcre2`, and the host's
  `/usr/bin/rg` (2022 build) has no PCRE2: the unmodified script first failed
  with `PCRE2 is not available in this build of ripgrep` / `proof source
  search failed: LCC/Backend/Allocation.lean (status 2)`. It was then run,
  unmodified, with a PCRE2-capable ripgrep 15.2.0 first on `PATH`. The gate
  has an undeclared dependency on such an `rg`.
- The dependent proof modules (`CSEproof`, `Deadcodeproof`, `Compiler`, …)
  were rebuilt by the `lcc clightgen` build (their `.olean`s are newer than
  `Kildall.olean`), so the proof gate checked the new `Kildall`.

### 9.3 Not checked

- The rest of the test scripts (`tests/*.sh` other than `run.sh`) and
  `tools/validate-release.sh` were not run.
- Timing is one run per suite under changing load; the per-suite ratios are
  back-to-back and stable, the absolute seconds are not.

### 9.4 Full tables after the fix

Compile times are user+system CPU seconds (minimum of 3); ratio uses a 0.01 s floor on ccomp.

| suite | program | file | lines | ccomp s | ccomp RSS MB | lcc s | lcc RSS MB | lcc/ccomp | asm vs ccomp | status |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| c | fib | fib.c | 19 | 0.01 | 14 | 0.22 | 41 | 22.0 | identical | ok |
| c | integr | integr.c | 32 | 0.01 | 16 | 0.21 | 41 | 21.0 | identical | ok |
| c | qsort | qsort.c | 50 | 0.02 | 15 | 0.23 | 41 | 11.5 | identical | ok |
| c | fft | fft.c | 193 | 0.05 | 17 | 0.34 | 44 | 6.8 | identical | ok |
| c | fftsp | fftsp.c | 198 | 0.05 | 17 | 0.33 | 42 | 6.6 | identical | ok |
| c | fftw | fftw.c | 91 | 0.02 | 16 | 0.23 | 40 | 11.5 | identical | ok |
| c | sha1 | sha1.c | 236 | 0.02 | 16 | 0.24 | 41 | 12.0 | identical | ok |
| c | sha3 | sha3.c | 223 | 0.05 | 18 | 0.30 | 43 | 6.0 | identical | ok |
| c | aes | aes.c | 1446 | 0.09 | 22 | 0.42 | 46 | 4.7 | identical | ok |
| c | almabench | almabench.c | 351 | 0.07 | 19 | 0.39 | 46 | 5.6 | identical | ok |
| c | lists | lists.c | 81 | 0.01 | 16 | 0.22 | 41 | 22.0 | identical | ok |
| c | binarytrees | binarytrees.c | 164 | 0.02 | 17 | 0.26 | 41 | 13.0 | identical | ok |
| c | fannkuch | fannkuch.c | 154 | 0.02 | 15 | 0.24 | 41 | 12.0 | identical | ok |
| c | knucleotide | knucleotide.c | 376 | 0.03 | 17 | 0.26 | 41 | 8.7 | identical | ok |
| c | mandelbrot | mandelbrot.c | 92 | 0.01 | 15 | 0.23 | 41 | 23.0 | identical | ok |
| c | nbody | nbody.c | 174 | 0.03 | 17 | 0.30 | 41 | 10.0 | identical | ok |
| c | nsieve | nsieve.c | 63 | 0.01 | 15 | 0.22 | 41 | 22.0 | identical | ok |
| c | nsievebits | nsievebits.c | 79 | 0.01 | 15 | 0.23 | 41 | 23.0 | identical | ok |
| c | spectral | spectral.c | 81 | 0.03 | 17 | 0.26 | 41 | 8.7 | identical | ok |
| c | vmach | vmach.c | 211 | 0.02 | 16 | 0.24 | 41 | 12.0 | identical | ok |
| c | bisect | bisect.c | 377 | 0.04 | 17 | 0.30 | 44 | 7.5 | identical | ok |
| c | chomp | chomp.c | 364 | 0.03 | 16 | 0.25 | 41 | 8.3 | identical | ok |
| c | perlin | perlin.c | 77 | 0.05 | 17 | 0.30 | 43 | 6.0 | identical | ok |
| c | siphash24 | siphash24.c | 256 | 0.03 | 17 | 0.26 | 43 | 8.7 | identical | ok |
| raytracer | render | memory.c | 60 | 0.02 | 16 | 0.27 | 43 | 13.5 | identical | ok |
| raytracer | render | gmllexer.c | 297 | 0.04 | 17 | 0.31 | 42 | 7.8 | identical | ok |
| raytracer | render | gmlparser.c | 102 | 0.02 | 16 | 0.28 | 44 | 14.0 | identical | ok |
| raytracer | render | eval.c | 682 | 0.12 | 21 | 0.52 | 47 | 4.3 | identical | ok |
| raytracer | render | arrays.c | 30 | 0.02 | 16 | 0.26 | 41 | 13.0 | identical | ok |
| raytracer | render | vector.c | 74 | 0.02 | 17 | 0.27 | 43 | 13.5 | identical | ok |
| raytracer | render | matrix.c | 102 | 0.03 | 17 | 0.28 | 44 | 9.3 | identical | ok |
| raytracer | render | object.c | 215 | 0.03 | 18 | 0.30 | 44 | 10.0 | identical | ok |
| raytracer | render | intersect.c | 416 | 0.06 | 20 | 0.35 | 44 | 5.8 | identical | ok |
| raytracer | render | surface.c | 148 | 0.03 | 17 | 0.30 | 43 | 10.0 | identical | ok |
| raytracer | render | light.c | 124 | 0.04 | 18 | 0.32 | 44 | 8.0 | identical | ok |
| raytracer | render | simplify.c | 177 | 0.03 | 17 | 0.29 | 43 | 9.7 | identical | ok |
| raytracer | render | render.c | 128 | 0.04 | 17 | 0.29 | 44 | 7.2 | identical | ok |
| raytracer | render | main.c | 13 | 0.02 | 16 | 0.26 | 43 | 13.0 | identical | ok |
| compression | arcode | optlist.c | 228 | 0.01 | 15 | 0.22 | 41 | 22.0 | identical | ok |
| compression | arcode | bitfile.c | 1043 | 0.03 | 17 | 0.25 | 41 | 8.3 | identical | ok |
| compression | arcode | arcode.c | 926 | 0.03 | 17 | 0.26 | 43 | 8.7 | identical | ok |
| compression | arcode | armain.c | 266 | 0.01 | 16 | 0.23 | 41 | 23.0 | identical | ok |
| compression | lzw | lzwencode.c | 465 | 0.02 | 16 | 0.23 | 41 | 11.5 | identical | ok |
| compression | lzw | lzwdecode.c | 306 | 0.01 | 16 | 0.22 | 41 | 22.0 | identical | ok |
| compression | lzw | lzwmain.c | 260 | 0.02 | 16 | 0.23 | 41 | 11.5 | identical | ok |
| compression | lzss | lzvars.c | 76 | 0.00 | 12 | 0.18 | 38 | 18.0 | identical | ok |
| compression | lzss | lzhash.c | 358 | 0.02 | 15 | 0.21 | 41 | 10.5 | identical | ok |
| compression | lzss | lzencode.c | 300 | 0.01 | 16 | 0.22 | 41 | 22.0 | identical | ok |
| compression | lzss | lzdecode.c | 282 | 0.02 | 15 | 0.22 | 41 | 11.0 | identical | ok |
| compression | lzss | lzssmain.c | 278 | 0.01 | 16 | 0.22 | 41 | 22.0 | identical | ok |

| suite | program | run (ccomp vs lcc) | expected results | run CPU s, ccomp build | run CPU s, lcc build | note |
|---|---|---|---|---:|---:|---|
| c | fib | ok exit=0 | match | 0.03 | 0.04 |  |
| c | integr | ok exit=0 | match | 0.02 | 0.02 |  |
| c | qsort | ok exit=0 | match | 0.06 | 0.06 |  |
| c | fft | ok exit=0 | match | 0.06 | 0.06 |  |
| c | fftsp | ok exit=0 | match | 0.02 | 0.02 |  |
| c | fftw | ok exit=0 | match | 0.03 | 0.02 |  |
| c | sha1 | ok exit=0 | match | 0.03 | 0.03 |  |
| c | sha3 | ok exit=0 | match | 0.02 | 0.02 |  |
| c | aes | ok exit=0 | match | 0.04 | 0.04 |  |
| c | almabench | ok exit=0 | match | 0.15 | 0.15 |  |
| c | lists | ok exit=0 | match | 0.03 | 0.03 |  |
| c | binarytrees | ok exit=0 | match | 0.02 | 0.02 |  |
| c | fannkuch | ok exit=0 | match | 0.11 | 0.11 |  |
| c | knucleotide | ok exit=0 | match | 0.06 | 0.06 |  |
| c | mandelbrot | ok exit=0 | match | 0.05 | 0.05 |  |
| c | nbody | ok exit=0 | match | 0.08 | 0.08 |  |
| c | nsieve | ok exit=0 | match | 0.05 | 0.05 |  |
| c | nsievebits | ok exit=0 | match | 0.06 | 0.06 |  |
| c | spectral | ok exit=0 | match | 0.10 | 0.10 |  |
| c | vmach | ok exit=0 | match | 0.06 | 0.06 |  |
| c | bisect | ok exit=0 | match | 0.04 | 0.04 |  |
| c | chomp | ok exit=0 | match | 0.09 | 0.09 |  |
| c | perlin | ok exit=0 | match | 0.03 | 0.03 |  |
| c | siphash24 | ok exit=0 | match | 0.05 | 0.05 |  |
| raytracer | render | ok exit=0 | match | 0.51 | 0.52 | kal.ppm vs Results/kal.ppm |
| compression | arcode | ok exit=0 | match | 0.09 | 0.09 | round trip of words |
| compression | lzw | ok exit=0 | match | 1.23 | 1.23 | round trip of words |
| compression | lzss | ok exit=0 | match | 0.57 | 0.57 | round trip of words |

| suite | units | lines | asm identical | ccomp total s | lcc total s | ratio | max ccomp RSS MB | max lcc RSS MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| c | 24 | 5388 | 24 | 0.73 | 6.48 | 8.9 | 22 | 46 |
| compression | 12 | 4788 | 12 | 0.19 | 2.69 | 14.2 | 17 | 43 |
| raytracer | 14 | 2568 | 14 | 0.52 | 4.30 | 8.3 | 21 | 47 |

Compile times are user+system CPU seconds (minimum of 2); ratio uses a 0.01 s floor on ccomp.

| suite | program | file | lines | ccomp s | ccomp RSS MB | lcc s | lcc RSS MB | lcc/ccomp | asm vs ccomp | status |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| spass | spass | analyze.c | 774 | 0.39 | 32 | 1.20 | 57 | 3.1 | identical | ok |
| spass | spass | clause.c | 5008 | 0.64 | 40 | 1.83 | 68 | 2.9 | identical | ok |
| spass | spass | clock.c | 223 | 0.01 | 16 | 0.23 | 41 | 23.0 | identical | ok |
| spass | spass | closure.c | 441 | 0.18 | 24 | 0.73 | 49 | 4.1 | identical | ok |
| spass | spass | cnf.c | 4787 | 1.59 | 67 | 3.61 | 96 | 2.3 | identical | ok |
| spass | spass | component.c | 266 | 0.06 | 19 | 0.41 | 44 | 6.8 | identical | ok |
| spass | spass | condensing.c | 100 | 0.07 | 23 | 0.54 | 49 | 7.7 | identical | ok |
| spass | spass | context.c | 636 | 0.09 | 20 | 0.47 | 47 | 5.2 | identical | ok |
| spass | spass | defs.c | 1359 | 0.32 | 29 | 1.10 | 53 | 3.4 | identical | ok |
| spass | spass | dfgparser.c | 3714 | 0.58 | 42 | 1.68 | 63 | 2.9 | identical | ok |
| spass | spass | dfgscanner.c | 5174 | 0.24 | 35 | 1.15 | 73 | 4.8 | identical | ok |
| spass | spass | doc-proof.c | 247 | 0.14 | 28 | 0.69 | 52 | 4.9 | identical | ok |
| spass | spass | flags.c | 810 | 0.17 | 31 | 0.54 | 54 | 3.2 | identical | ok |
| spass | spass | foldfg.c | 2444 | 0.36 | 29 | 1.10 | 59 | 3.1 | identical | ok |
| spass | spass | graph.c | 318 | 0.04 | 17 | 0.29 | 43 | 7.2 | identical | ok |
| spass | spass | hash.c | 115 | 0.03 | 16 | 0.28 | 41 | 9.3 | identical | ok |
| spass | spass | hasharray.c | 138 | 0.03 | 17 | 0.29 | 41 | 9.7 | identical | ok |
| spass | spass | iaparser.c | 1759 | 0.27 | 29 | 0.93 | 51 | 3.4 | identical | ok |
| spass | spass | iascanner.c | 1991 | 0.08 | 22 | 0.50 | 49 | 6.2 | identical | ok |
| spass | spass | kbo.c | 593 | 0.10 | 22 | 0.54 | 46 | 5.4 | identical | ok |
| spass | spass | list.c | 1660 | 0.11 | 20 | 0.45 | 48 | 4.1 | identical | ok |
| spass | spass | memory.c | 1595 | 0.04 | 17 | 0.29 | 43 | 7.2 | identical | ok |
| spass | spass | misc.c | 147 | 0.02 | 16 | 0.22 | 41 | 11.0 | identical | ok |
| spass | spass | options.c | 1889 | 0.19 | 25 | 0.66 | 51 | 3.5 | identical | ok |
| spass | spass | order.c | 516 | 0.08 | 22 | 0.50 | 47 | 6.2 | identical | ok |
| spass | spass | partition.c | 287 | 0.03 | 16 | 0.25 | 41 | 8.3 | identical | ok |
| spass | spass | proofcheck.c | 1391 | 0.32 | 28 | 1.10 | 53 | 3.4 | identical | ok |
| spass | spass | renaming.c | 1508 | 0.32 | 29 | 0.96 | 53 | 3.0 | identical | ok |
| spass | spass | resolution.c | 178 | 0.08 | 24 | 0.55 | 49 | 6.9 | identical | ok |
| spass | spass | rpos.c | 521 | 0.12 | 22 | 0.53 | 49 | 4.4 | identical | ok |
| spass | spass | rules-inf.c | 4281 | 2.06 | 50 | 4.44 | 79 | 2.2 | identical | ok |
| spass | spass | rules-red.c | 4508 | 2.55 | 59 | 5.42 | 89 | 2.1 | identical | ok |
| spass | spass | rules-sort.c | 1763 | 1.51 | 54 | 3.29 | 73 | 2.2 | identical | ok |
| spass | spass | rules-split.c | 460 | 0.14 | 25 | 0.67 | 49 | 4.8 | identical | ok |
| spass | spass | rules-ur.c | 385 | 0.19 | 26 | 0.73 | 48 | 3.8 | identical | ok |
| spass | spass | search.c | 1271 | 0.30 | 30 | 1.03 | 56 | 3.4 | identical | ok |
| spass | spass | sharing.c | 1143 | 0.11 | 23 | 0.55 | 47 | 5.0 | identical | ok |
| spass | spass | sort.c | 1974 | 0.68 | 38 | 1.72 | 64 | 2.5 | identical | ok |
| spass | spass | st.c | 1691 | 0.24 | 26 | 0.82 | 52 | 3.4 | identical | ok |
| spass | spass | stack.c | 55 | 0.01 | 15 | 0.20 | 41 | 20.0 | identical | ok |
| spass | spass | strings.c | 325 | 0.04 | 17 | 0.30 | 44 | 7.5 | identical | ok |
| spass | spass | subst.c | 647 | 0.07 | 20 | 0.43 | 46 | 6.1 | identical | ok |
| spass | spass | subsumption.c | 2041 | 1.06 | 39 | 2.54 | 66 | 2.4 | identical | ok |
| spass | spass | symbol.c | 1020 | 0.15 | 21 | 0.57 | 48 | 3.8 | identical | ok |
| spass | spass | table.c | 553 | 0.06 | 19 | 0.37 | 44 | 6.2 | identical | ok |
| spass | spass | tableau.c | 880 | 0.11 | 24 | 0.65 | 49 | 5.9 | identical | ok |
| spass | spass | term.c | 2551 | 0.20 | 25 | 0.67 | 53 | 3.4 | identical | ok |
| spass | spass | terminator.c | 319 | 0.20 | 26 | 0.77 | 51 | 3.9 | identical | ok |
| spass | spass | top.c | 1648 | 1.06 | 60 | 2.40 | 72 | 2.3 | identical | ok |
| spass | spass | unify.c | 857 | 0.13 | 21 | 0.53 | 49 | 4.1 | identical | ok |
| spass | spass | vector.c | 120 | 0.01 | 15 | 0.21 | 41 | 21.0 | identical | ok |

| suite | program | run (ccomp vs lcc) | expected results | run CPU s, ccomp build | run CPU s, lcc build | note |
|---|---|---|---|---:|---:|---|
| spass | spass | ok (timing lines differ) exit=0 | match | 0.30 | 0.30 | 'Proof found' as make test |

| suite | units | lines | asm identical | ccomp total s | lcc total s | ratio | max ccomp RSS MB | max lcc RSS MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| spass | 51 | 69081 | 51 | 17.58 | 51.93 | 3.0 | 67 | 96 |
