#!/usr/bin/env python3
"""Paired x86-64 Linux generated-code comparison. See tests/benchmarks/RUNTIME.md."""

import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shutil
import signal
from statistics import geometric_mean, median
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
REV = "3cee71da48df9585167d151076371ef3835bb82c"
PRIMARY = """binarytrees chomp fannkuch fib integr lists mandelbrot nbody nsieve
             perlin qsort spectral render arcode lzw""".split()
# See RUNTIME.md for source caveats. Never include these in the aggregate.
DIAGNOSTIC = "aes almabench bisect fft fftsp fftw knucleotide sha1 siphash24 vmach".split()
CASES = PRIMARY + DIAGNOSTIC
COMPRESS = {
    "arcode": "optlist bitfile arcode armain",
    "lzw": "optlist bitfile lzwencode lzwdecode lzwmain",
}
RENDER = """memory gmllexer gmlparser eval arrays vector matrix object intersect
            surface light simplify render main"""
PAIR = ("lcc", "gcc")
SANITIZE = ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def upstream(checkout, work):
    # Read only pinned blobs, independent of untracked files or edits to fixtures.
    def git(*args):
        return subprocess.check_output(["git", "-C", checkout, *args], timeout=30)

    names = git("ls-tree", "-r", "--name-only", REV, "c", "raytracer", "compression")
    for name in names.decode().splitlines():
        if not (name.endswith((".h", ".c", ".gml")) or "/Results/" in name):
            continue
        dest = work / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(git("cat-file", "blob", REV + ":" + name))


def sources(name):
    if name == "render":
        folder, stems = "raytracer", RENDER
    elif name in COMPRESS:
        folder, stems = "compression", COMPRESS[name]
    else:
        folder, stems = "c", name
    return [f"{folder}/{stem}.c" for stem in stems.split()]


def child_us():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e6 * (usage.ru_utime + usage.ru_stime))


def timed(cmd, work, stdin=None, timeout=120):
    # Blocking waitpid, no polling backoff in wall time. No other concurrent children.
    def expired(*_):
        raise TimeoutError(f"timeout after {timeout}s: {cmd}")

    previous = signal.signal(signal.SIGALRM, expired)
    try:
        signal.alarm(timeout)
        cpu = child_us()
        start = time.perf_counter_ns()
        proc = subprocess.run(cmd, cwd=work, stdin=stdin or subprocess.DEVNULL,
                              capture_output=True)
        wall = (time.perf_counter_ns() - start) // 1000
        cpu = child_us() - cpu
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, previous)
    if proc.returncode or cpu <= 0 or wall <= 0:
        raise RuntimeError(f"{cmd} returned {proc.returncode}, cpu={cpu}, wall={wall}: "
                           f"{proc.stderr[:2000]!r}")
    return proc, cpu, wall


def check(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"{label} mismatch: got {len(actual)} bytes, "
                           f"expected {len(expected)}, first bytes {actual[:100]!r}")


def execute(work, name, variant, prefix=()):
    """Time just the program, excluding comparison and optional decompression."""
    binary = f"./{name}.{variant}"
    cmd = [*prefix, binary]
    if name in COMPRESS:
        output = work / "encoded"
        output.unlink(missing_ok=True)
        cmd += ["-c", "-i", "raytracer/Results/kal.ppm", "-o", output.name]
    if name == "render":
        output = work / "kal.ppm"
        output.unlink(missing_ok=True)
        with (work / "raytracer/kal.gml").open("rb") as stream:
            proc, cpu, wall = timed(cmd, work, stream)
    else:
        proc, cpu, wall = timed(cmd, work)
    check(proc.stderr, b"", binary + " stderr")
    if name == "render" or name in COMPRESS:
        check(proc.stdout, b"", binary + " stdout")
        image = (work / "raytracer/Results/kal.ppm").read_bytes()
        if name in COMPRESS:
            # Require the exact UBSan reference stream AND a successful round trip.
            ref = work / (name + ".reference")
            if variant == "ubsan":
                ref.write_bytes(output.read_bytes())
            check(output.read_bytes(), ref.read_bytes(), binary + " encoded stream")
            decoded = work / "decoded"
            decoded.unlink(missing_ok=True)
            decoder, _, _ = timed([binary, "-d", "-i", output.name, "-o", decoded.name], work)
            check(decoder.stdout + decoder.stderr, b"", binary + " decoder output")
            output = decoded
        check(output.read_bytes(), image, binary + " image")
    else:
        check(proc.stdout, (work / "c/Results" / name).read_bytes(), binary + " stdout")
    return cpu, wall


def build(work, name, variant, compiler, flags):
    binary = f"{name}.{variant}"
    cmd = [compiler, *flags, *sources(name), "-lm", "-o", binary]
    proc, cpu, wall = timed(cmd, work)
    (work / (binary + ".log")).write_bytes(proc.stdout + proc.stderr)
    return [name, variant, cpu, wall, sha(work / binary), len(proc.stderr.splitlines())]


def pairs(rounds):
    for index in range(rounds):
        yield PAIR if index % 2 == 0 else PAIR[::-1]


def summary(rows):
    ratios = [r["lcc"][0] / r["gcc"][0] for r in rows]
    center = median(ratios)
    mad = median(abs(r - center) for r in ratios)
    return [*[median(r[v][0] for r in rows) / 1000 for v in PAIR],
            center, 100 * mad / center, min(ratios), max(ratios),
            median(r["lcc"][1] / r["gcc"][1] for r in rows)]


def tsv(path, header, rows):
    with path.open("x", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(rows)


def run(args, work):
    if sys.platform != "linux" or platform.machine() != "x86_64":
        raise ValueError("requires x86-64 Linux")
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    if cpu not in os.sched_getaffinity(0):
        raise ValueError(f"CPU {cpu} unavailable")
    os.sched_setaffinity(0, {cpu})
    os.environ.update(LC_ALL="C", TMPDIR=str(work))
    upstream(args.upstream, work)
    # knucleotide opens this relative path.
    shutil.copytree(work / "c/Results", work / "Results")
    config, runtime = args.config.resolve(), args.runtime.resolve()
    lcc, gcc = args.lcc.resolve(), Path(shutil.which("gcc") or "gcc").resolve()
    lflags = ["-conf", str(config), "-stdlib", str(runtime), "-O3"]
    cpudir = Path(f"/sys/devices/system/cpu/cpu{cpu}")

    def optional(path):
        return path.read_text().strip() if path.exists() else None

    def version(*cmd):
        return subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT).splitlines()[0]

    meta = dict(start_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                cpu=cpu, model=next(line.split(":")[-1].strip() for line in
                                    Path("/proc/cpuinfo").read_text().splitlines()
                                    if line.startswith("model name")),
                siblings=optional(cpudir / "topology/thread_siblings_list"),
                governor=optional(cpudir / "cpufreq/scaling_governor"),
                logical_cpus=os.cpu_count(), kernel=platform.release(),
                glibc=platform.libc_ver(), python=platform.python_version(),
                lcc=version(lcc, "-version"), gcc=version(gcc, "--version"),
                gcc_target=version(gcc, "-dumpmachine"), ld=version("ld", "--version"),
                upstream=REV, rounds=args.rounds, programs=args.cases,
                lcc_flags=lflags, gcc_flags=["-O3"], sanitizer=SANITIZE,
                render_lcc_extra=["-fstruct-passing"],
                git=version("git", "-C", ROOT, "rev-parse", "HEAD"),
                sha256={p.name: sha(p) for p in
                        (Path(__file__), lcc, gcc, config, runtime / "libcompcert.a")})
    builds, samples, summaries, aggregate = [], [], [], []
    for name in args.cases:
        flags = lflags + (["-fstruct-passing"] if name == "render" else [])
        for variant, compiler, opts in [("ubsan", gcc, SANITIZE),
                                        ("lcc", lcc, flags), ("gcc", gcc, ["-O3"])]:
            builds.append(build(work, name, variant, compiler, opts))
            execute(work, name, variant)  # preflight + warmup
    print("Preflight passed. Timing adjacent process pairs on CPU", cpu, flush=True)
    meta["load_start"] = os.getloadavg()
    for name in args.cases:
        rows = []
        for number, order in enumerate(pairs(args.rounds), 1):
            row = {}
            for variant in order:
                row[variant] = execute(work, name, variant)
                samples.append([name, number, variant, *row[variant]])
            rows.append(row)
        stats = summary(rows)
        if name in PRIMARY:
            aggregate.append(stats[2])
        summaries.append([name, "primary" if name in PRIMARY else "diagnostic",
                          *(f"{x:.4f}" for x in stats)])
        print(f"{name:14s} {stats[2]:.3f}x  relative MAD {stats[3]:.2f}%", flush=True)
    meta["load_end"] = os.getloadavg()
    if aggregate:
        meta["primary_geomean"] = geometric_mean(aggregate)
    tsv(args.output / "build.tsv", "program variant cpu_us wall_us sha256 stderr_lines", builds)
    tsv(args.output / "runs.tsv", "program pair variant cpu_us wall_us", samples)
    tsv(args.output / "summary.tsv",
        "program group lcc_ms gcc_ms cpu_ratio mad_pct min max wall_ratio", summaries)
    (args.output / "run.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(f"PASS {len(args.cases)} programs, {len(samples)} timed executions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new directory")
    parser.add_argument("--cpu", type=int, help="logical CPU (default first allowed)")
    parser.add_argument("--rounds", type=int, default=10)
    parser.add_argument("--lcc", type=Path, default=ROOT / ".lake/build/bin/lcc")
    parser.add_argument("--upstream", type=Path, default=ROOT.parent / "test")
    parser.add_argument("--config", type=Path, default=ROOT.parent / "compcert.ini")
    parser.add_argument("--runtime", type=Path, default=ROOT.parent / "runtime")
    parser.add_argument("cases", nargs="*", help="default all: " + " ".join(CASES))
    args = parser.parse_args()
    args.cases = args.cases or CASES
    if set(args.cases) - set(CASES) or len(set(args.cases)) != len(args.cases):
        parser.error("unknown or repeated case")
    if args.rounds < 2 or args.rounds % 2:
        parser.error("--rounds must be even and >= 2")
    work = args.output.resolve() / "work"
    args.output.mkdir()
    work.mkdir()
    run(args, work)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        sys.exit(f"runtime: {error}")
