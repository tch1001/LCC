#!/usr/bin/env python3
"""Compare the code of lcc-arm with that of upstream CompCert.

usage: arm-upstream.py [-j N] [-target NAME[,NAME...]] [-keep DIR] [FILE.c ...]

Each program is preprocessed once and compiled by lcc-arm and by the compiler
that tests/arm-upstream.sh builds. The assembled objects must have the same
contents, code, data and relocations in every section. Without files these are
tests/c and CompCert's own tests; the latter use the headers of the host's C
library. Targets are those of arm-run.py, by default all of them.

A file outside of lcc-arm's verified expansion is compiled with -fallback and
counted apart. So is a file that is the same but for __builtin_bswap16: for that
upstream has the instruction rev16, which does not clear the upper half of the
result if the argument has more than 16 bits, and lcc-arm has rev and lsr.
Needs COMPCERT_ROOT, clang and llvm-objdump 14 or later.
"""
import importlib.util
import json
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("arm_run", ROOT / "tests/arm-run.py")
arm_run = importlib.util.module_from_spec(spec)
sys.modules["arm_run"] = arm_run
spec.loader.exec_module(arm_run)
sh = arm_run.sh

TESTS = arm_run.COMPCERT / "test"
# The options in the makefiles of CompCert's tests that change code.
SETS = {"regression": ["-fall"], "c": [], "compression": [], "raytracer": ["-fstruct-passing"],
        "spass": ["-fstruct-passing"]}
TARGETS = ["armv7a-eabihf", "armv7a-eabi", "armv7a-eabihf-thumb", "armebv7a-eabihf", "armebv7a-eabi", "armv6-eabi",
           "armebv6-eabi", "armv7m-eabihf", "armv7r-eabi", "armv6t2-eabihf-thumb"]


def one(source, target, work):
    base = work / f"{source.parent.name}-{source.stem}-{target.name}"
    pre, ours, theirs = (base.with_name(base.name + e) for e in (".i", ".lcc.s", ".ccomp.s"))
    flags = arm_run.flags_of(source)
    if TESTS in source.parents:
        flags = [*SETS.get(source.parent.name, []), "-DARCH_arm", f"-DMODEL_{target.model}"]
        # Bits of glibc for the compilers with these macros use their extensions.
        headers = [f"--target={'armeb' if target.big else 'arm'}-linux-gnueabi{'hf' if target.hard else ''}",
                   "-isystem", f"/usr/include/{os.uname().machine}-linux-gnu", "-U__clang_major__",
                   "-U__clang_minor__", "-I", arm_run.COMPCERT / "runtime/include",
                   *(f for f in flags if f.startswith("-D"))]
    else:
        headers = arm_run.headers(flags)
    arm_run.preprocess(source, target, flags, headers, pre)
    options = [f for f in flags if not f.startswith(("-D", "-std="))]
    fallback, errors = "", []
    try:
        fallback = "" if arm_run.lcc(target, options, pre, ours) else ", not verified"
    except RuntimeError as e:
        errors.append(str(e))
    try:
        arm_run.ccomp(target, options, pre, theirs)
    except RuntimeError as e:
        errors.append(str(e))
    if errors:
        return ("rejected by both" if len(errors) == 2 else "REJECTED BY ONE"), " ".join(errors)
    a, b = dump(target, ours), dump(target, theirs)
    if a != b:
        text = re.sub(r"\trev\t(\w+), (\w+)\n\tmovs?\t\1, \1, lsr #16\n", r"\trev16\t\1, \2\n", ours.read_text())
        swap = base.with_name(base.name + ".swap.s")
        swap.write_text(text)
        if dump(target, swap) == b:
            return "same but for bswap16" + fallback, ""
    if a == b:
        return "same" + fallback, ""
    a, b = a.splitlines(), b.splitlines()
    first = next((n for n, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    return "DIFFERENT" + fallback, " / ".join(d[first].strip() if first < len(d) else "end" for d in (a, b))


def dump(target, text):
    """The contents of an object, without the lines that have its name. The
    text of inline assembly becomes data: a test of CompCert has no real code."""
    obj, plain = text.with_suffix(".o"), text.with_suffix(".plain.s")
    plain.write_text(re.sub(r"(?s)(?<=@ begin inline assembly\n)(.*?)(?=@ end inline assembly)", lambda m:
        ".pushsection .inline\n" + "".join(f".ascii {json.dumps(x)}\n" for x in m[1].splitlines()) + ".popsection\n",
        text.read_text()))
    sh(*target.clang, "-c", "-o", obj, plain)
    out = sh("llvm-objdump", "-d", "-r", "-s", obj).decode().split("\n", 3)[-1]
    text.with_suffix(".dump").write_text(out)
    return out


def job(args):
    source, target = args[:2]
    try:
        return source, target.name, *one(*args)
    except Exception as e:
        return source, target.name, "ERROR", f"{type(e).__name__}: {e}"


def main(argv):
    jobs, targets, keep = 4, ",".join(TARGETS), None
    while argv and argv[0].startswith("-"):
        option, value, *argv = argv
        if option == "-j":
            jobs = int(value)
        elif option == "-target":
            targets = value
        elif option == "-keep":
            keep = Path(value)
            keep.mkdir(parents=True, exist_ok=True)
        else:
            sys.exit(__doc__)
    if not (arm_run.UPSTREAM / "ccomp").exists():
        sys.exit("run tests/arm-upstream.sh first")
    files = [Path(f).resolve() for f in argv] or \
        [f for d in [ROOT / "tests/c", *(TESTS / s for s in SETS)] for f in sorted(d.glob("*.c"))]
    counts = {}
    with tempfile.TemporaryDirectory(prefix="arm-upstream.", dir=ROOT / ".lake") as work:
        work = keep or Path(work)
        targets = [arm_run.Target(t) for t in targets.split(",")]
        with ProcessPoolExecutor(jobs) as pool:
            for source, target, result, detail in pool.map(job, [(f, t, work) for t in targets for f in files]):
                counts[result] = counts.get(result, 0) + 1
                if result[0:2].isupper():
                    name = f"{source.parent.name}/{source.name}"
                    print(f"{result}: {name} {target}: {' | '.join(detail.splitlines())[:600]}", flush=True)
    print(", ".join(f"{v} {k}" for k, v in sorted(counts.items())))
    return 1 if any(k[0:2].isupper() for k in counts) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
