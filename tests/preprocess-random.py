#!/usr/bin/env python3
"""Random macros, texts and conditions: where the verified preprocessor accepts
a source, its tokens are those of gcc -E.

usage: preprocess-random.py [COUNT [SEED]]

The macros use # and ## in every position, call each other with too few or too
many arguments, and are called across replacements and lines. `__LINE__` is in
arguments and replacements, and `#line` between the lines. A text ends with
`;`, since a macro name at the end of a file is refused. Fails if a text
differs, or if gcc reports an error for an accepted source. Prints the refused
sources that gcc accepts without `#` in its text, since these can only be the
cases that C leaves open. Refused conditions are only counted: gcc allows
shifts by 64 and more, and operands without a value that have no effect.
"""
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

NAMES = ["f", "g", "h", "A", "B", "C", "cat", "str", "sel"]
OTHER = ["x", "y", "1", "2", "+", "-", '"s"', "A1", "f1", "__LINE__"]


class Generator:
    def __init__(self, seed):
        self.random = random.Random(seed)

    def tokens(self, count, params, arity, depth=0):
        r, out = self.random, []
        for _ in range(count):
            k = r.random()
            if params and k < .35:
                out.append(r.choice(params))
            elif k < .5:
                out.append(r.choice(OTHER))
            elif k < .58 and params:
                out += ["#", r.choice(params)]
            elif k < .7 and out and out[-1] != "##":
                out += ["##", r.choice((params or ["x"]) + ["x", "1", "A", "f"])]
            elif k < .9 and depth < 2:
                name = r.choice(NAMES)
                out.append(name)
                if arity[name] is not None and r.random() < .8:
                    n = max(arity[name] + r.choice([0, 0, 0, 0, 0, 1]), 1)
                    args = [" ".join(self.tokens(r.randint(0, 2), params, arity, depth + 1)) for _ in range(n)]
                    out.append("(" + r.choice([", ", ",", " ,"]).join(args) + ")")
            elif k < .95 and depth < 2:
                out += ["(", *self.tokens(r.randint(0, 2), params, arity, depth + 1), ")"]
            else:
                out.append(r.choice(["f", "g", "cat", "str", "sel", ","]))
        return out

    def spell(self, tokens):
        text = ""
        for t in tokens:
            joins = text and (text[-1].isalnum() or text[-1] == "_") and (t[0].isalnum() or t[0] == "_")
            text += self.random.choice([" ", "  "] if joins else ["", " "]) + t
        return text

    def condition(self, depth=3):
        r = self.random
        if depth == 0 or r.random() < .15:
            n = r.choice([0, 1, 2, 3, 7, 62, 63, 2**31, 2**32 - 1, 2**63 - 1, r.randint(0, 2**63 - 1), 2**63, 2**64 - 1])
            text = r.choice([str(n), hex(n), hex(n).upper().replace("X", "x"), "0" + oct(n)[2:]])
            return text + r.choice(["", "", "", "u", "L", "ul", "LLU"]) if r.random() < .95 else "name"
        k = r.random()
        if k < .15:
            return r.choice("!~+-") + " " * r.randint(0, 1) + self.condition(depth - 1)
        if k < .3:
            return f"({self.condition(depth - 1)})"
        if k < .37:
            return " ".join([self.condition(depth - 1), "?", self.condition(depth - 1), ":", self.condition(depth - 1)])
        op = r.choice(["||", "&&", "|", "^", "&", "==", "!=", "<", ">", "<=", ">=", "<<", ">>", "+", "-", "*", "/", "%"])
        return f"{self.condition(depth - 1)} {op} {self.condition(depth - 1)}"

    def source(self):
        r = self.random
        if r.random() < .5:
            return "".join(f"#if {self.condition()}\n{i}\n#endif\n" for i in range(2))
        arity = {name: r.choice([None, 0, 1, 1, 2, 2]) for name in NAMES}
        arity |= {"A": None, "B": None, "C": None, "cat": 2, "str": 1}
        lines = []
        for name, n in arity.items():
            params = ["a", "b"][:n or 0]
            usual = {"cat": "a##b", "str": "#a"}.get(name)
            body = usual if usual and r.random() < .8 else self.spell(self.tokens(r.randint(0, 4), params, arity))
            lines.append(f"#define {name}" + ("" if n is None else f"({','.join(params)})") + " " + body)
        for _ in range(3):
            lines.append(self.spell(t for t in self.tokens(r.randint(1, 5), [], arity) if t not in ("#", "##")))
            if r.random() < .1:
                lines += [";", "#"]
            if r.random() < .2:
                end = r.choice(["", ' "a.c"', ' "b.c"\n__FILE__', " /*\n*/", " \\\n"])
                lines += [";", f"#line {r.randint(1, 99)}{end}"]
            if r.random() < .3:
                lines.append(r.choice(["(1)", "( x, y )", "", "  )"]))
        lines.append(";")
        return "\n".join(lines) + "\n"


def compact(text):
    """The text without white space, except inside of literals."""
    return re.sub(r'("(?:\\.|[^"\\])*")|\s+', lambda m: m.group(1) or "", text)


def main():
    count, seed = (int(a) for a in (sys.argv[1:] + ["2000", "1"][len(sys.argv) - 1:]))
    generator, bad, equal, refused, unclear = Generator(seed), 0, 0, 0, 0
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for i in range(count):
            (work / f"{i}.c").write_text(generator.source())
        root = Path(__file__).resolve().parent.parent
        subprocess.run(["lake", "env", "lean", "--run", "tests/PreprocessRandom.lean", work, str(count)], cwd=root, check=True)
        for i in range(count):
            source, out = work / f"{i}.c", work / f"{i}.out"
            gcc = subprocess.run(["gcc", "-std=c11", "-pedantic-errors", "-E", "-P", "-undef", source],
                                 capture_output=True, text=True)
            fine = gcc.returncode == 0 and not gcc.stderr
            if out.exists():
                if fine and compact(out.read_text()) == compact(gcc.stdout):
                    equal += 1
                    continue
                why = f"accepted with\n{out.read_text()}"
            else:
                refused += 1
                if fine and "#" not in re.sub(r'"(?:\\.|[^"\\])*"', "", gcc.stdout):
                    unclear += 1
                    if not source.read_text().startswith("#if"):
                        print(f"{source.read_text()}refused\ngcc: {gcc.stdout}")
                continue
            bad += 1
            print(f"{source.read_text()}{why}\ngcc: {gcc.stdout}{gcc.stderr}")
    print(f"{equal} texts equal to those of gcc, {refused} sources refused, of which gcc accepts {unclear}, {bad} wrong")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
