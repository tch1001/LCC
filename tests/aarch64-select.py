#!/usr/bin/env python3
"""C files that exercise instruction selection, constant propagation and the
addressing modes of AArch64, for a comparison of lcc-aarch64 with upstream
CompCert.

  tests/aarch64-select.py DIR FIRST LAST

writes DIR/selN.c for the seeds FIRST to LAST. Each file has 40 functions.
Most return a random expression over their parameters: integer and
floating-point arithmetic of every width, shifts by constants and by
variables, masks, extensions by casts, comparisons, conditional expressions,
the builtin functions, and accesses to global arrays with computed indices. The constants are the
ones for which the selection has special cases (powers of two, masks, bit
patterns of logical immediates, values near the ends of the ranges). Some
functions test such an expression in an `if`, and some call an inline
function with constant arguments, so that the same operators reach constant
propagation and the combination of operators. The files are compiled, not
run:

  tests/aarch64-select.py DIR 1 200 && tests/aarch64-c-compare.sh linux DIR/*.c
"""
import random
import sys

INTS = ["signed char", "unsigned char", "short", "unsigned short", "int", "unsigned", "long",
        "unsigned long", "long long", "unsigned long long"]
FLOATS = ["float", "double"]
CONSTANTS = [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 16, 17, 24, 31, 32, 33, 48, 63, 64, 100, 127, 128,
             255, 256, 1000, 4095, 4096, 4097, 0x7fff, 0x8000, 0xffff, 0x10000, 0xff00, 0xff00ff,
             0x00ffff00, 0xf0f0f0f0, 0x55555555, 0x7fffffff, 0x80000000, 0xffffffff, 0xfffff000,
             0x123456, 0x12345678]
LONGS = [0x100000000, 0xffffffff00000000, 0x7fffffffffffffff, 0x8000000000000000, 0xff00ff00ff00ff00,
         0x0000ffffffff0000, 0x123456789abcdef, 0x5555555555555555, 0xfffffffffffff000]
BUILTINS = [("clz", False), ("clzl", True), ("clzll", True), ("ctz", False), ("ctzl", True), ("ctzll", True),
            ("bswap", False), ("bswap32", False), ("bswap16", False), ("bswap64", True), ("cls", False),
            ("clsl", True), ("clsll", True), ("sel", False), ("expect", True)]
FLOAT_BUILTINS = [("fabs", 1), ("fabsf", 1), ("fsqrt", 1), ("sqrt", 1), ("fmadd", 3), ("fmsub", 3),
                  ("fnmadd", 3), ("fnmsub", 3), ("fmax", 2), ("fmin", 2), ("sel", 2)]
ARRAYS = {"gc": "signed char", "guc": "unsigned char", "gs": "short", "gus": "unsigned short", "gi": "int",
          "gu": "unsigned", "gl": "long", "gul": "unsigned long"}


class Gen:
    def __init__(self, rng, params):
        self.rng = rng
        self.params = params  # name -> type

    def constant(self, wide):
        r = self.rng
        if wide and r.random() < 0.4:
            return f"{r.choice(LONGS):#x}UL"
        c = r.choice(CONSTANTS)
        if r.random() < 0.25:
            return f"(-{c})" if not wide else f"(-{c}L)"
        if wide:
            return f"{c}L"
        return f"{c}U" if c >= 0x80000000 else str(c)

    def shift(self, wide):
        r = self.rng
        if r.random() < 0.8:
            return str(r.choice([0, 1, 2, 3, 4, 7, 8, 15, 16, 24, 31] + ([32, 33, 48, 63] if wide else [])))
        return f"({self.integer(1, False)} & {63 if wide else 31})"

    def leaf(self, kind):
        r = self.rng
        names = [n for n, t in self.params.items() if (t in FLOATS) == (kind == "f")]
        if kind == "f":
            if names and r.random() < 0.8:
                return r.choice(names)
            return r.choice(["0.0", "1.0", "2.0", "0.5", "(-1.0)", "3.25", "1e10", "1.5f"])
        if names and r.random() < 0.7:
            return r.choice(names)
        return self.constant(kind == "l")

    def integer(self, depth, wide):
        r = self.rng
        if depth <= 0 or r.random() < 0.15:
            leaf = self.leaf("l" if wide else "i")
            return f"(long){leaf}" if wide and not leaf[0].isdigit() and leaf[0] != "(" else leaf
        k = r.random()
        a = lambda: self.integer(depth - 1, wide)
        if k < 0.30:
            return f"({a()} {r.choice(['+', '-', '*', '&', '|', '^', '+', '-', '&'])} {a()})"
        if k < 0.42:
            return f"({a()} {r.choice(['<<', '>>'])} {self.shift(wide)})"
        if k < 0.50:
            return f"({a()} {r.choice(['/', '%'])} {r.choice([a(), self.constant(wide)])})"
        if k < 0.58:
            return f"({r.choice(['~', '-', '!'])}{a()})"
        if k < 0.70:
            ty = r.choice(INTS)
            return f"({'long' if wide else 'int'})({ty}){self.integer(depth - 1, r.random() < 0.5)}"
        if k < 0.78:
            op = r.choice(["==", "!=", "<", "<=", ">", ">="])
            return f"({self.any(depth - 1)} {op} {self.any(depth - 1)})"
        if k < 0.85:
            return f"({self.condition(depth - 1)} ? {a()} : {a()})"
        if k < 0.91:
            return self.memory(depth - 1, wide)
        if k < 0.95:
            name, wide_argument = r.choice(BUILTINS)
            if name == "sel":
                return f"__builtin_sel({self.condition(depth - 1)}, {a()}, {a()})"
            if name == "expect":
                return f"__builtin_expect({self.integer(depth - 1, True)}, {self.constant(True)})"
            return f"__builtin_{name}({self.integer(depth - 1, wide_argument)})"
        if k < 0.97:
            return f"({'long' if wide else 'int'}){self.floating(depth - 1)}"
        return f"(({'unsigned long' if wide else 'unsigned'}){a()} {r.choice(['>>', '/', '%'])} " \
               f"{self.shift(wide) if r.random() < 0.5 else self.constant(wide)})"

    def floating(self, depth):
        r = self.rng
        if depth <= 0 or r.random() < 0.2:
            return self.leaf("f")
        k = r.random()
        a = lambda: self.floating(depth - 1)
        if k < 0.5:
            return f"({a()} {r.choice(['+', '-', '*', '/'])} {a()})"
        if k < 0.6:
            return f"(-{a()})"
        if k < 0.75:
            return f"({r.choice(FLOATS)}){self.integer(depth - 1, r.random() < 0.5)}"
        if k < 0.85:
            return f"({r.choice(FLOATS)}){a()}"
        if k < 0.90:
            return f"({self.condition(depth - 1)} ? {a()} : {a()})"
        if k < 0.96:
            name, arity = r.choice(FLOAT_BUILTINS)
            if name == "sel":
                return f"__builtin_sel({self.condition(depth - 1)}, (double){a()}, (double){a()})"
            return f"__builtin_{name}({', '.join(a() for _ in range(arity))})"
        return r.choice(["gd", "gf"]) + f"[{self.integer(depth - 1, False)} & 15]"

    def any(self, depth):
        k = self.rng.random()
        if k < 0.45:
            return self.integer(depth, False)
        if k < 0.8:
            return self.integer(depth, True)
        return self.floating(depth)

    def condition(self, depth):
        r = self.rng
        k = r.random()
        if k < 0.3:
            return f"({self.integer(depth, r.random() < 0.5)} & {self.constant(False)})"
        if k < 0.5:
            return f"(({self.integer(depth, r.random() < 0.5)} & {1 << r.randint(0, 31)}) != 0)"
        op = r.choice(["==", "!=", "<", "<=", ">", ">="])
        return f"({self.any(depth)} {op} {r.choice([self.any(depth), '0', '0.0'])})"

    def memory(self, depth, wide):
        r = self.rng
        array = r.choice(list(ARRAYS))
        index = self.integer(depth, r.random() < 0.5)
        k = r.random()
        if k < 0.3:
            return f"{array}[{index} & 63]"
        if k < 0.5:
            return f"{array}[({r.choice(['unsigned', 'int', 'long'])}){index} + {r.randint(0, 40)}]"
        if k < 0.7:
            return f"*(({ARRAYS[array]} *)((char *)gl + ({index} << {r.randint(0, 3)})))"
        if k < 0.85:
            return f"gst.{r.choice(['a', 'b', 'c', 'd'])}"
        return f"gp[{index}].{r.choice(['a', 'b', 'c', 'd'])}"


HEADER = """signed char gc[64]; unsigned char guc[64]; short gs[64]; unsigned short gus[64];
int gi[64]; unsigned gu[64]; long gl[64]; unsigned long gul[64]; float gf[16]; double gd[16];
struct st { char a; short b; int c; long d; } gst, *gp;
extern void use(long);
"""


def function(rng, i, out):
    n = rng.randint(1, 4)
    params = {f"p{k}": rng.choice(INTS + FLOATS + ["int", "long", "unsigned", "unsigned long"]) for k in range(n)}
    g = Gen(rng, params)
    decl = ", ".join(f"{t} {name}" for name, t in params.items())
    result = rng.choice(INTS + FLOATS + ["int", "long"])
    body = g.floating(4) if result in FLOATS else g.integer(4, "long" in result)
    kind = rng.random()
    if kind < 0.6:
        out.append(f"{result} f{i}({decl}) {{ return {body}; }}")
    elif kind < 0.8:
        out.append(f"void f{i}({decl}) {{ if ({g.condition(3)}) use({g.integer(2, True)}); "
                   f"else if ({g.condition(2)}) use({g.integer(2, True)}); }}")
    else:
        args = ", ".join(g.constant("long" in t) if t not in FLOATS else "2.5" for t in params.values())
        keep = rng.randrange(n)
        args = ", ".join(a if k != keep else "x" for k, a in enumerate(args.split(", ")))
        out.append(f"static inline {result} h{i}({decl}) {{ return {body}; }}")
        out.append(f"{result} f{i}({list(params.values())[keep]} x) {{ return h{i}({args}); }}")


def main():
    directory, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, last + 1):
        rng = random.Random(seed)
        out = [HEADER]
        for i in range(40):
            function(rng, i, out)
        with open(f"{directory}/sel{seed}.c", "w") as f:
            f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
