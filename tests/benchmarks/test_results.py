"""Replay the committed runtime summaries from raw samples, without benchmarking."""

import csv
import json
from statistics import geometric_mean, median
import unittest

from gcc_probes import PROBES
from hotspots import counts
from runtime import CASES, PAIR, PRIMARY, REV, ROOT, pairs, summary


BASE = ROOT / "docs/progress/bench-2026-12-14"
ROUNDS = 10


def records(name):
    with (BASE / name).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


class TestResults(unittest.TestCase):
    def test_complete(self):
        meta = json.loads((BASE / "run.json").read_text())
        self.assertEqual((meta["programs"], meta["rounds"], meta["upstream"]),
                         (CASES, ROUNDS, REV))
        self.assertEqual([(r["program"], r["variant"]) for r in records("build.tsv")],
                         [(name, variant) for name in CASES for variant in ("ubsan", *PAIR)])
        samples = iter(records("runs.tsv"))
        summaries = records("summary.tsv")
        self.assertEqual([s["program"] for s in summaries], CASES)
        aggregate = []
        for s in summaries:
            name = s["program"]
            rows = []
            for index, order in enumerate(pairs(ROUNDS), 1):
                row = {}
                for variant in order:
                    r = next(samples)
                    self.assertEqual((r["program"], int(r["pair"]), r["variant"]),
                                     (name, index, variant))
                    row[variant] = (int(r["cpu_us"]), int(r["wall_us"]))
                    self.assertGreater(min(row[variant]), 0)
                rows.append(row)
            stats = summary(rows)
            self.assertEqual(list(s.values())[2:], [f"{v:.4f}" for v in stats])
            self.assertEqual(s["group"], "primary" if name in PRIMARY else "diagnostic")
            if name in PRIMARY:
                aggregate.append(stats[2])
        self.assertIsNone(next(samples, None))
        self.assertAlmostEqual(geometric_mean(aggregate), meta["primary_geomean"])

    def test_probes(self):
        samples = iter(records("probe-runs.tsv"))
        result = []
        for name, probes in PROBES.items():
            for probe in probes:
                flag = "-fno-" + probe
                order = ("gcc", probe)
                ratios = []
                for index in range(1, ROUNDS + 1):
                    row = {}
                    for variant in order:
                        r = next(samples)
                        self.assertEqual((r["program"], r["flag"], int(r["pair"]), r["variant"]),
                                         (name, flag, index, variant))
                        row[variant] = int(r["cpu_us"])
                    ratios.append(row[probe] / row["gcc"])
                    order = order[::-1]
                center = median(ratios)
                mad = median(abs(r - center) for r in ratios)
                result.append([name, flag, f"{center:.4f}", f"{100 * mad / center:.3f}"])
        self.assertIsNone(next(samples, None))
        self.assertEqual([list(r.values()) for r in records("probes.tsv")], result)

    def test_callgrind(self):
        lines = ["ob=own", "0x1000 0 3", "calls=3 0x2000 0", "0x1000 0 27",
                 "ob=other", "0x2000 0 27", "totals: 30"]
        self.assertEqual(counts(lines, "own"), ({4096: 3}, 30))
        with self.assertRaises(ValueError):
            counts(lines[:-1], "own")
        with self.assertRaises(ValueError):
            counts(lines, "missing")

    def test_hotspots(self):
        profiles = records("hotspots.tsv")
        names = "integr perlin fib spectral arcode binarytrees lzw render".split()
        self.assertEqual([(p["program"], p["variant"]) for p in profiles],
                         [(name, v) for name in names for v in PAIR])
        for p in profiles:
            self.assertGreaterEqual(int(p["process_Ir"]), int(p["image_Ir"]))
            self.assertGreaterEqual(int(p["image_Ir"]), int(p["top_Ir"]))
            self.assertGreaterEqual(int(p["call"]), int(p["calls_to_top"]))


if __name__ == "__main__":
    unittest.main()
