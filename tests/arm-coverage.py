#!/usr/bin/env python3
"""Count the programs of tests/c by what `lcc-arm -static` proves about them.

usage: arm-coverage.py [-j N] [-target NAME[,NAME...]] [DIRECTORY]

Every program is compiled and run as tests/arm-static.py does it, and put into
one class by the answer of the compiler and the result of the run. The table is
Markdown, with one column for each target. Needs what tests/arm-static.py needs.
"""
from concurrent.futures import ProcessPoolExecutor
import importlib.util
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("arm_static", ROOT / "tests/arm-static.py")
static = importlib.util.module_from_spec(spec)
sys.modules["arm_static"] = static  # for pickle
spec.loader.exec_module(static)
run = static.run

# In the order of the table. The first classes have a theorem about the file.
CLASSES = [
    ("covered", "`Pipeline.hosted_correct`: the stack is checked, no premise about the program"),
    ("covered, two files", "`Pipeline.Units.hosted_correct`: linked with `tests/arm-static/libc.c`"),
    ("covered, stack assumed", "`Pipeline.hosted_runnable`: premise that 1 MiB of stack is enough"),
    ("covered as another program", "the same theorems about the program with its volatile global variables as memory"),
    ("accepted, nothing promised", "the C program goes wrong, as CompCert C sees it"),
    ("refused: variadic definition", "a function with `...` in its definition"),
    ("refused: no machine words", "a 64-bit volatile access or a builtin function without machine words"),
    ("refused: needs a function", "a library function that is not `putchar` or `getchar` and has no C code here"),
    ("refused: other", ""),
    ("FAIL", "wrong output or status"),
]


def classify(verdict, detail):
    if verdict.startswith("pass"):
        if "volatile" in verdict:
            return "covered as another program"
        if "stack" in verdict:
            return "covered, stack assumed"
        return "covered, two files" if "libc" in verdict else "covered"
    if verdict == "undefined":
        return "accepted, nothing promised"
    if verdict.startswith("refused: needs"):
        return "refused: needs a function"
    if verdict == "refused":
        if "outside of the verified calling convention" in detail:
            return "refused: variadic definition"
        if "without machine code" in detail:
            return "refused: no machine words"
        return "refused: other"
    return "FAIL"


def main(argv):
    jobs, targets = 4, "armv7a-eabihf"
    while argv and argv[0].startswith("-"):
        option, value, *argv = argv
        if option == "-j":
            jobs = int(value)
        elif option == "-target":
            targets = value
        else:
            sys.exit(__doc__)
    sources = sorted(Path(argv[0] if argv else ROOT / "tests/c").glob("*.c"))
    table = {}
    with tempfile.TemporaryDirectory(prefix="arm-coverage.", dir=ROOT / ".lake") as work:
        work = Path(work)
        targets = [run.Target(t) for t in targets.split(",")]
        libs = {t.name: run.library(t, work) for t in targets}
        tasks = [(s, t, libs[t.name], work, "65536") for t in targets for s in sources]
        with ProcessPoolExecutor(jobs) as pool:
            for name, target, verdict, detail in pool.map(static.job, tasks):
                table.setdefault(classify(verdict, detail), {}).setdefault(target, []).append(name)
    print(f"| {len(sources)} programs | " + " | ".join(t.name for t in targets) + " | what it means |")
    print("|---|" + "---:|" * len(targets) + "---|")
    for name, meaning in CLASSES:
        if name in table:
            print(f"| {name} | " + " | ".join(str(len(table[name].get(t.name, []))) for t in targets) + f" | {meaning} |")
    print()
    for name, _ in CLASSES[2:]:
        for t in targets:
            if table.get(name, {}).get(t.name):
                print(f"{name}, {t.name}: " + ", ".join(sorted(table[name][t.name])))
    return 1 if "FAIL" in table else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
