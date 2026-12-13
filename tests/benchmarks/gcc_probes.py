#!/usr/bin/env python3
"""Measure GCC flag sensitivity on a successful runtime.py baseline."""

import csv
import json
import os
from pathlib import Path
import shutil
from statistics import median
import sys

from runtime import build, execute, sha, tsv


PROBES = {
    "integr": ["inline"],
    "perlin": ["inline", "builtin-floor"],
    "lzw": ["inline"],
    "fib": ["inline", "optimize-sibling-calls"],
    "spectral": ["inline", "tree-loop-im", "ivopts", "tree-vectorize"],
}


def main(run):
    work = run / "work"
    meta = json.loads((run / "run.json").read_text())
    os.sched_setaffinity(0, {meta["cpu"]})
    os.environ.update(LC_ALL="C", TMPDIR=str(work))
    gcc = Path(shutil.which("gcc")).resolve()
    if sha(gcc) != meta["sha256"][gcc.name]:
        raise ValueError("different GCC driver")
    with (run / "build.tsv").open() as stream:
        originals = {row["program"]: row["sha256"] for row in
                     csv.DictReader(stream, delimiter="\t") if row["variant"] == "gcc"}
    builds, samples, summary = [], [], []
    for name, probes in PROBES.items():
        if sha(work / (name + ".gcc")) != originals[name]:
            raise ValueError("different reference binary")
        for probe in probes:
            flag = "-fno-" + probe
            builds.append(build(work, name, probe, gcc, ["-O3", flag]))
            order = ("gcc", probe)
            for variant in order:
                execute(work, name, variant)
            ratios = []
            for number in range(1, meta["rounds"] + 1):
                pair = {}
                for variant in order:
                    cpu, wall = execute(work, name, variant)
                    samples.append([name, flag, number, variant, cpu, wall])
                    pair[variant] = cpu
                ratios.append(pair[probe] / pair["gcc"])
                order = order[::-1]
            center = median(ratios)
            mad = median(abs(r - center) for r in ratios)
            summary.append([name, flag, f"{center:.4f}", f"{100 * mad / center:.3f}"])
            print(*summary[-1], flush=True)
    tsv(run / "probe-build.tsv", "program variant cpu_us wall_us sha256 stderr_lines", builds)
    tsv(run / "probe-runs.tsv", "program flag pair variant cpu_us wall_us", samples)
    tsv(run / "probes.tsv", "program flag disabled_over_O3 mad_pct", summary)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 -B tests/benchmarks/gcc_probes.py BASELINE")
    main(Path(sys.argv[1]).resolve())
