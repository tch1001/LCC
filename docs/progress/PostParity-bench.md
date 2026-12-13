# 2026-12-14 — x86-64 Linux generated-code benchmark

## Runner checkpoint

Added [the opt-in runner](../../tests/benchmarks/RUNTIME.md) and fault
injection tests. In the bench worktree at the parity checkpoint with cached
LCC `0e319d0d…`, Ubuntu GCC 11.4.0 and the local CompCert checkout
`/home/degen2/lcc`, Python tests passed 6/6. The documented detached
checkout command with CPU 15, two pairs and **no case filter** passed 25
programs, 75 preflights and 100 timed executions. LCC emitted 16 literal
range warnings for the raytracer. Its image matched. Screening uncovered
two signed shift sanitizer failures before case selection (see runner notes).
No compiler, proof or integration changes. These checks are empirical.
Next run ten pairs per case and profile the largest discrepancies outside
the timing interval. Optimiser implementation stays deferred until pipeline
formalisation.

## Ten-pair baseline and follow-up experiments

Measured on 2026-12-14 Singapore time, revision `5dfcb87`, no compiler
changes from `4813629`. The [machine record](bench-2026-12-14/run.json)
identifies the actual drivers. The wrapped `lake build LCC lcc` completed
(2,222 jobs) and the LCC SHA-256 remained `0e319d0d…`. This benchmark adds
no Lean modules or theorems. No other lanes were included.

```sh
ccroot=/home/degen2/lcc
run=.lake/bench-baseline
python3 tests/benchmarks/runtime.py --output "$run" --cpu 15 \
  --upstream "$ccroot/test" --runtime "$ccroot/runtime" \
  --config "$ccroot/compcert.ini"
python3 -B tests/benchmarks/gcc_probes.py "$run"
python3 -B tests/benchmarks/hotspots.py "$run" \
    integr perlin fib spectral arcode binarytrees lzw render
python3 -B tests/benchmarks/test_runtime.py
python3 -B tests/benchmarks/test_results.py
```

All 75 [builds](bench-2026-12-14/build.tsv) and preflights passed. The
16 raytracer range warnings persisted. Every one of the 500
[timed invocations](bench-2026-12-14/runs.tsv) passed, as did 200
[additional paired GCC runs](bench-2026-12-14/probe-runs.tsv) across
[10 alternate builds](bench-2026-12-14/probe-build.tsv) and 16 profiles.
Six runner tests and four receipt/profile tests passed. No timeout, mismatch
or rejected sample. Compiler CPU time stays in separate build tables.

On this Ryzen 9 5950X (32 logical CPUs, CPU 15, SMT sibling 31, ondemand
governor, one-minute load 3.27 → 3.74), the **15 primary cases took 1.404×
GCC 11.4.0 time** as an equal-weight geometric mean of paired median CPU
ratios. Ten pairs per case, alternating first compiler. See
[all 25 rows](bench-2026-12-14/summary.tsv) for absolute CPU ms, ratio range,
relative MAD and wall ratios. Primary relative MADs ran from 0.21% to
1.75%. Several cases have outliers, e.g. nbody 0.874–1.155. This is a
shared, frequency-scaling host. These are short whole-program runs with
startup and I/O, one machine and fixed inputs. The two fastest relative
results were fannkuch (0.849) and nbody (0.898). Preserve both as controls.
The ten diagnostic-only cases and two UBSan exclusions are described in
[the protocol](../../tests/benchmarks/RUNTIME.md).

## Ranked optimisation queue, after formalisation

Ranking weighs direct evidence, applicability across programs, and proof
cost. [Callgrind 3.18.1 and objdump counts](bench-2026-12-14/hotspots.tsv)
and [GCC flag probes](bench-2026-12-14/probes.tsv) support hypotheses,
not causal speedup estimates. The first exploratory profile used Callgrind's
default PLT handling, which charged some trampoline instructions to the
caller. The recorded profiles all use `--skip-plt=no`. GCC sources inspected
read-only for design ideas were **16.0.1** at
`9bf2a58cb76531db78391fdc04dc5280dd3a4def` (`gcc/ipa-inline.cc`,
`tree-tailcall.cc`, `tree-ssa-loop-im.cc`, `tree-ssa-loop-ivopts.cc`).
This source revision differs from the GCC 11.4.0 binary tested. No source
was copied or ported.

1. **Bounded inlining of small leaf functions.** Perlin took 32.38 vs
   13.03 ms (2.489×), with 8,242,408 calls to `grad`. LZW took 154.99 vs
   130.70 ms (1.186×), with 84,241,230 calls to `MakeKey`, which alone
   accounts for 1,010,894,760 LCC image instructions. Neither GCC binary
   executed those calls. Adding `-fno-inline` to GCC increased paired CPU
   time by factors of 2.347 and 1.165 respectively. Disabling only the
   `floor` builtin did not reproduce the Perlin gap (0.947×). Start at
   `Inliningaux.should_inline` and its analysis. Include small direct
   internal nonrecursive callees with multiple sites. Bound total expansion
   by call count × body size and preserve noinline and option handling.
   Reuse the oracle-parametric `Inliningproof.transf_program_correct`.
   Check text size, compile time, fixture bytes, hot calls, and ratios.
   Preserve external definitions for separate compilation.
2. **Inline newly resolved calls.** Integr took 27.75 vs 8.07 ms
   (3.434×). LCC executed ten million `call square` and about 70 million
   explicit stack references. GCC's six-instruction loop has no call or
   stack reference. GCC `-fno-inline` cost 1.719×. To reproduce, run the
   same LCC with `-O3 -drtl -S c/integr.c` inside a scratch copy of
   `work/`, retaining the config and stdlib switches. In `test`, RTL.3
   calls through x10. RTL.4 and RTL.8 call `square` directly.
   `Constprop.transf_ros` resolves the address **after** the only inlining
   pass. Changing only the initial heuristic cannot handle this site.
   Try one bounded leaf-only pass after Constprop, admitting address-taken
   functions at proven direct sites. Compose inlining and renumbering
   simulations and linking relations again in `Compiler.transf_rtl_program`,
   its match/pass sequence and `CompilerTrace`, retaining indirect-call
   fallbacks and fresh registers. Check no change for unknown pointers.
3. **Carry a stored value in an RTL register across loop iterations.**
   Spectral took 104.80 vs 41.22 ms (2.544×). Both execute 40,000,001
   scalar divides. LCC reloads and writes the accumulator at 0x11df/0x11f5
   and 0x126f/0x1285, 20 million times per pair of sites. GCC accumulates in
   an XMM register and stores once per row, e.g. 0x1218/0x1220. Disabling
   vectorization, loop invariant motion or induction-variable optimization
   individually on GCC gave ratios within 0.2% of one. None identifies a
   single missing pass. First test **reload forwarding while retaining
   stores**. Extend the facts behind `CSE.add_store_result` beyond basic
   blocks with a checked loop invariant. Require the same address, access
   size, value normalization and a valid preceding store on every path.
   Invalidate on possibly interfering writes, calls, volatile operations
   and uncertain joins. Prove register and memory agreement on entry and
   back edges without reassociating floating-point additions. Removing
   stores would separately require proving non-aliasing, exit and trace
   conditions. Watch the two site pairs and the runtime independently.
4. **Reduce call-frame traffic.** Render took 519.60 vs 449.03 ms
   (1.156×, a 70.57 ms absolute gap). Both call `intersect_ray_object`
   38,330,828 times. Executable-wide explicit RSP memory references were
   1.182 billion vs 326 million. Arcode took 17.37 vs 13.59 ms (1.279×)
   with 13.89 million vs 0.48 million such references. Profile again
   after item 1. Separate spills from frame linkage and saves using
   `-dalloctrace -dltl -dmach`. Try live-range splitting and spill-cost
   changes in `Regalloc` under the existing `Allocation.check_function`
   validator first. Reject invalid colorings. Any frame-layout change
   needs a separate Stacking/Asmgen simulation and ABI/unwind checks.
   An RSP reference alone does not establish a spill.
5. **Bounded recursive expansion and integer accumulator conversion.**
   Fib took 38.15 vs 11.51 ms (3.321×), with 29,860,703 vs 1,594,080
   calls to `fib`. GCC `-fno-inline` cost 1.601×, and disabling sibling
   calls separately cost 1.274×. Existing `Tailcall.is_return` only looks
   through moves and no-ops. An addition after a call is substantive.
   First evaluate bounded expansion under the existing inliner. A later
   RTL accumulator pass would need a simulation relating pending returns
   to the accumulator, modular integer arithmetic, stack allocation,
   call order, traces, termination and divergence. Exclude floating point
   and calls with unresolved effects. Test recursive base cases, generated
   integer examples, growth and binarytrees (1.205×) to avoid tuning
   solely for fib.

No optimisation has been implemented. Resume only once the requested
pipeline formalisation is complete. For each candidate retain the original
path, inspect proof dependencies and run the root and affected module
builds, proof boundary and behavioral regressions. Re-run these identical
pairs and profiles on the same CPU. Keep comparisons to the unoptimised
baseline separate from ccomp assembly parity, which new code generation
can intentionally change.
