"""Fault injection for runtime.py. Run with python3 -B tests/benchmarks/test_runtime.py."""

from pathlib import Path
import tempfile
import unittest

import runtime


class TestComparison(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        for name in ("c", "raytracer"):
            (self.work / name / "Results").mkdir(parents=True)
        (self.work / "c/Results/fib").write_bytes(b"ok\n")
        (self.work / "raytracer/Results/kal.ppm").write_bytes(b"image")
        (self.work / "raytracer/kal.gml").write_bytes(b"scene")

    def fake(self, name, script):
        exe = self.work / (name + ".lcc")
        exe.write_text("#!/bin/sh\nset -eu\n" + script + "\n")
        exe.chmod(0o755)
        return runtime.execute(self.work, name, "lcc")

    def test_gate_each_invocation(self):
        cpu, wall = self.fake("fib", "echo ok")
        self.assertGreater(min(cpu, wall), 0)
        for cmd in ["echo no", "echo ok; echo diagnostic >&2", "echo ok; exit 1", "kill -TERM $$"]:
            with self.subTest(cmd=cmd), self.assertRaises(RuntimeError):
                self.fake("fib", cmd)

    def test_render_stale_or_wrong(self):
        self.fake("render", 'test "$(cat)" = scene; printf image > kal.ppm')
        with self.assertRaises(FileNotFoundError):
            self.fake("render", "true")
        with self.assertRaisesRegex(RuntimeError, "image mismatch"):
            self.fake("render", "printf Image > kal.ppm")

    def test_compression_checks_both_streams(self):
        (self.work / "lzw.reference").write_bytes(b"stream")
        script = 'if test "$1" = -c; then printf stream; else printf image; fi > "$5"'
        self.fake("lzw", script)
        for word in ("stream", "image"):
            with self.subTest(word=word), self.assertRaisesRegex(RuntimeError, "mismatch"):
                self.fake("lzw", script.replace(word, "wrong"))

    def test_timeout(self):
        with self.assertRaises(TimeoutError):
            runtime.timed(["sleep", "5"], self.work, timeout=1)

    def test_counterbalance(self):
        self.assertEqual(list(runtime.pairs(4)), [("lcc", "gcc"), ("gcc", "lcc")] * 2)

    def test_paired_ratios(self):
        rows = [{"lcc": (10, 10), "gcc": (1, 5)},
                {"lcc": (20, 20), "gcc": (20, 20)},
                {"lcc": (50, 50), "gcc": (25, 25)}]
        self.assertEqual(runtime.summary(rows), [0.02, 0.02, 2, 50, 1, 10, 2])


if __name__ == "__main__":
    unittest.main()
