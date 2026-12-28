#!/usr/bin/env python3
"""GNU C: variable arguments of a macro with a name, `#define f(a, rest...)`.

usage: preprocess-named.py [COUNT [SEED]]

The verified preprocessor reads such a definition as `#define f(a, ...)` with
`__VA_ARGS__` for `rest` in the replacement list (`named` in
LCC/Cparser/Preprocess/Directives.lean). Random macros of this form use the
name plainly, after `#` and next to `##`, and are called with one to four
arguments, also with parentheses and empty ones. Fails if gcc -E gives another
text for the two forms, or if a text that the preprocessor accepts differs from
that of gcc. Sources that are refused are counted: a call that leaves the
variable arguments out is one of them.
"""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile


def source(r):
    def body(count):
        out = []
        for _ in range(count):
            k = r.random()
            if k < .3:
                out.append("rest")
            elif k < .45:
                out.append("a")
            elif k < .55:
                out += ["#", r.choice(["rest", "a"])]
            elif k < .7 and out and out[-1] != "##":
                out += ["##", r.choice(["rest", "a", "x", "1"])]
            elif k < .8:
                out += ["g", "(", r.choice(["rest", "a", "a, rest", "rest, a"]), ")"]
            else:
                out.append(r.choice(["x", "1", "+", ",", '"s"', "(", ")", "f"]))
        return " ".join(out)

    def argument():
        return r.choice(["1", "x y", "(p, q)", "", '"s"', "f", "g(2, 3)", "x+1", "A"])

    lines = ["#define A 7", "#define g(p, more...) [p|more]",
             f"#define f(a, rest...) {body(r.randint(1, 6))}", f"#define h(rest...) {body(r.randint(1, 4)).replace('a', 'x')}"]
    for _ in range(3):
        name = r.choice(["f", "f", "h", "g"])
        args = [argument() for _ in range(r.randint(1, 4))]
        lines.append(f"{name}({r.choice([', ', ','])  .join(args)})")
    lines.append(";")
    return "\n".join(lines) + "\n"


def unnamed(text):
    """The same source with `...` and `__VA_ARGS__`."""
    lines = []
    for line in text.splitlines():
        m = re.match(r"(#define \w+\((?:\w+, )?)(\w+)\.\.\.\) (.*)", line)
        if m:
            line = m[1] + "...) " + re.sub(r"\b%s\b" % m[2], "__VA_ARGS__", m[3])
        lines.append(line)
    return "\n".join(lines) + "\n"


def compact(text):
    """The text without white space, except inside of literals."""
    return re.sub(r'("(?:\\.|[^"\\])*")|\s+', lambda m: m.group(1) or "", text)


def main():
    count, seed = (int(a) for a in (sys.argv[1:] + ["500", "1"][len(sys.argv) - 1:]))
    r, bad, equal, refused, errors = random.Random(seed), 0, 0, 0, 0
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for i in range(count):
            (work / f"{i}.c").write_text(source(r))
        root = Path(__file__).resolve().parent.parent
        subprocess.run(["lake", "env", "lean", "--run", "tests/PreprocessRandom.lean", work, str(count)], cwd=root, check=True)
        for i in range(count):
            path, out, other = work / f"{i}.c", work / f"{i}.out", work / "other.c"
            other.write_text(unnamed(path.read_text()))
            gcc = [subprocess.run(["gcc", "-std=gnu11", "-E", "-P", "-undef", p], capture_output=True, text=True)
                   for p in (path, other)]
            fine = gcc[0].returncode == 0 and not gcc[0].stderr
            if (gcc[0].returncode, compact(gcc[0].stdout)) != (gcc[1].returncode, compact(gcc[1].stdout)):
                bad += 1
                print(f"{path.read_text()}gcc, with a name: {gcc[0].stdout}gcc, with __VA_ARGS__: {gcc[1].stdout}")
            elif not out.exists():
                refused += 1
                errors += not fine
            elif fine and compact(out.read_text()) == compact(gcc[0].stdout):
                equal += 1
            else:
                bad += 1
                print(f"{path.read_text()}accepted with\n{out.read_text()}\ngcc: {gcc[0].stdout}{gcc[0].stderr}")
    print(f"{equal} texts equal to those of gcc, {refused} sources refused ({errors} of them also by gcc), {bad} wrong")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
