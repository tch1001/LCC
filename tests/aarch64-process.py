#!/usr/bin/env python3
"""Run executable files in the Lean model of the process theorems, and compare
with the model of the tests that Linux itself was compared with.

usage: aarch64-process.py WORK_DIR NAME=FILE.c ...

WORK_DIR is that of aarch64-elf.sh, with NAME.elf and NAME.stack. For each
program, .lake/build/bin/aarch64-process (tests/AArch64Process.lean) executes
the file step by step: the rights are `Elf.zones` with the bytes of stack in
NAME.stack, an instruction is `Machine.advance`, a system call is one of
`Machine.Kernel`. The bytes that it writes and its exit status must be those
of aarch64-elf.py, which runs the same file in Unicorn with a kernel of a few
lines of Python, and whose results tests/aarch64-linux.py compares with Linux.

The model is slow. A run stops after $LIMIT steps (default 20,000,000); then
what it has written must be the beginning of the expected output.

  JOBS=<n>   runs in parallel (default 8)
  RUN=<file> the interpreter
"""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("elf", HERE / "aarch64-elf.py")
elf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elf)


def main():
    work = Path(sys.argv[1])
    names = [item.split("=", 1)[0] for item in sys.argv[2:]]
    limit = os.environ.get("LIMIT", "20000000")
    run = os.environ.get("RUN", str(HERE.parent / ".lake/build/bin/aarch64-process"))

    def model(name):
        given = work / f"{name}.in"
        command = [run, str(work / f"{name}.elf"), (work / f"{name}.stack").read_text().strip(),
                   str(given if given.exists() else "/dev/null"), limit]
        r = subprocess.run(command, capture_output=True)
        return r.stdout, r.stderr.decode(errors="replace").strip().splitlines()[-1:]

    with ThreadPoolExecutor(int(os.environ.get("JOBS", "8"))) as pool:
        results = list(pool.map(model, names))
    same = begun = faults = bad = steps = 0
    for name, (out, last) in zip(names, results):
        given = work / f"{name}.in"
        data = given.read_bytes() if given.exists() else b""
        heap = [] if (work / f"{name}.heap").exists() else None
        want_out, want_status = elf.process((work / f"{name}.elf").read_bytes(), int((work / f"{name}.stack").read_text()),
                                            data, 300, heap)
        verdict = last[0] if last else "no verdict"
        words = verdict.split()
        if words[-1:] == ["steps"]:
            steps += int(words[-2])
        if verdict.startswith("exit ") and (out, int(words[1])) == (want_out, want_status):
            same += 1
        elif verdict.startswith("limit ") and want_out.startswith(out):
            begun += 1
        elif verdict.startswith("fault ") and want_status is None and out == want_out:
            faults += 1
        else:
            bad += 1
            n = next((k for k, (a, b) in enumerate(zip(want_out, out)) if a != b), min(len(out), len(want_out)))
            print(f"{name}: the model: {verdict}, output {out[max(n - 30, 0):n + 60]!r}; expected status {want_status}, "
                  f"output {want_out[max(n - 30, 0):n + 60]!r}")
    print(f"{len(names)} programs, {steps} steps of the model: {same} write the same and end with the same status, "
          f"{begun} write the beginning of the same up to the limit of {limit} steps, {faults} fault at the same point, "
          f"{bad} differ")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
