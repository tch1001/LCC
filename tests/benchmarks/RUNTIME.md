# Generated-code runtime on x86-64 Linux

This opt-in experiment measures complete processes built by LCC and GCC.
`run-benchmarks.sh` remains the compile-time and ccomp comparison. No Lean
source or release gate changes are required.

Use Python 3.10+, Git, a matching x86-64 Linux CompCert config and runtime,
LCC, GCC with libubsan and binutils. The default paths assume a checkout
inside CompCert with the test submodule initialized. The script reads Git
blobs at CompCert-small-tests `3cee71da48df9585167d151076371ef3835bb82c`
into the new output directory. Uncommitted source or fixture changes there
have no effect. Use a trusted compiler and checkout.

```sh
lake build lcc
python3 -B tests/benchmarks/test_runtime.py
python3 tests/benchmarks/runtime.py --output .lake/runtime-baseline
# Smoke test with a detached CompCert checkout
ccroot=/home/degen2/lcc
python3 tests/benchmarks/runtime.py --output .lake/runtime-smoke \
    --upstream "$ccroot/test" --config "$ccroot/compcert.ini" \
    --runtime "$ccroot/runtime" --cpu 15 --rounds 2 integr render
```

Choose an allowed idle CPU, including an idle SMT sibling, or omit `--cpu`
for the first allowed CPU. Leave the governor, SMT and turbo settings
unchanged across runs. Keep the host quiet. Run serially. Use a fresh output
path per run and `--lcc PATH` to select an exact compiler binary.

## Cases and gates

Both compilers see the same unmodified source files and inputs. Each driver
preprocesses with its own normal headers and links its own complete program
with `-lm`. The timed builds use `-O3`. For LCC this aliases `-O` (see
`LCC/Driver/Driver.lean`). LCC also gets `-conf`, `-stdlib` and, only for
the 14-unit raytracer, `-fstruct-passing`. No mixed ABI objects, native CPU
flags, fast math, LTO or PGO. Every program must first pass a separate GCC
`-O2 -fsanitize=undefined -fno-sanitize-recover=all` run and a warmup of
each actual binary. Every invocation must return zero with empty stderr and
match the fixture byte for byte. A timeout, failed build, mismatch, or missing
output aborts the run. An incomplete directory without `run.json` is invalid.

- Primary set of 15. Run `binarytrees chomp fannkuch fib integr lists
  mandelbrot nbody nsieve perlin qsort spectral` with upstream defaults and
  compare binary stdout with `c/Results/<name>`. Run `render < kal.gml` and
  compare the PPM to `raytracer/Results/kal.ppm`. Time the `arcode` and
  `lzw` encoders on that same pinned 480,029-byte image. Require the exact
  sanitizer-build compressed stream and independently decode with the
  encoder's own build, comparing to the original. Decoder time is excluded.
- Ten supplemental cases get identical gates and separate numbers. Some
  have work not directly observed in the output (`aes almabench fftw
  knucleotide sha1 siphash24`), pointers formed before array beginnings
  (`bisect fft fftsp`) or negative constant shifts in bytecode initializers
  (`vmach`). Do not rely on their ratios for the aggregate. The pinned
  `Results/knucleotide-input.txt` supplies the file input.
- Two other test/c cases are excluded. During screening the same sanitizer
  flags reported signed left-shift overflow in `nsievebits.c:27` (1 by 31)
  and `sha3.c:103` (128 by 24). No benchmark source was patched. This is a
  selected workload, excluding SPASS and LZSS. Runtime comparisons and a
  clean UBSan run cannot establish defined behavior or semantic preservation.
  Even primary fixtures can observe only part of a computation, e.g. the
  displayed precision or last repetition.

## Reading the results

`build.tsv` reports one compile-and-link per program and variant, including
the sanitizer control. `runs.tsv` holds each timed execution in order. The
single process runner takes deltas of Linux child user + system CPU usage
and monotonic wall time around a blocking process launch and wait. Both
include launch, dynamic loading, I/O and exit, excluding fixture checks.
The default is ten adjacent pairs per program, alternating LCC-first and
GCC-first. No samples are filtered. `summary.tsv` gives each variant's
median CPU ms, **median of paired LCC/GCC CPU ratios** (above one means LCC
took longer), relative median absolute deviation of the ratios in percent,
their range, and median paired wall ratio. MAD is descriptive, not a
confidence interval. The geometric mean in `run.json` gives equal weight
to each **selected** primary case, so compare only matching selections.

`run.json` also records machine, load averages, build inputs and tool
hashes. The Git revision describes the worktree, while the executable hash
identifies the actual LCC used. `work/` contains the scratch tree, binaries
and build logs. Keep them locally for disassembly. Do not distribute them.
