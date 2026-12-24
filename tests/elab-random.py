#!/usr/bin/env python3
"""Random units for the source semantics of objects.

usage: elab-random.py DIRECTORY COUNT [SEED [temps]]

Each unit defines structures, unions, enumerations and arrays, initializes
objects with and without braces and designators, changes them through
pointers, and returns a hash of their members. With a last argument `temps`,
functions take and return structures, and there are compound literals. The units have no
undefined behaviour, so every compiler gives the same exit value.
"""
import random
import sys
from pathlib import Path

INTS = {"char": 7, "signed char": 7, "unsigned char": 8, "short": 15, "unsigned short": 16,
        "int": 31, "unsigned": 32, "long": 63, "unsigned long": 64, "_Bool": 1}


class Scalar:
    def __init__(self, name):
        self.name = name

    def declare(self, x):
        return f"{self.name} {x}"


class Array:
    def __init__(self, elem, n):
        self.elem, self.n = elem, n

    def declare(self, x):
        return self.elem.declare(f"{x}[{self.n}]")

    def parts(self):
        return [(f"[{i}]", self.elem) for i in range(self.n)]


class Record:
    def __init__(self, name, fields, union):
        self.name, self.fields, self.union = name, fields, union

    def declare(self, x):
        return f"{self.name} {x}"

    def parts(self):
        return [(f".{f}", t) for f, t in self.fields]


class Unit:
    def __init__(self, seed, temps):
        self.r = random.Random(seed)
        self.temps = temps
        self.builders = []
        self.records = []
        self.count = 0
        self.text = []
        self.live = []
        self.functions = []
        self.walkers = []
        self.auto = False

    def fresh(self, p):
        self.count += 1
        return f"{p}{self.count}"

    # Types

    def scalar(self):
        r = self.r
        return Scalar(r.choice(list(INTS) + ["int", "int", "double", "float", "byte", "enum color"]))

    def type(self, depth):
        k = self.r.random()
        if depth > 0 and k < 0.25:
            return Array(self.type(depth - 1), self.r.randint(1, 3))
        if depth > 0 and k < 0.6 and self.records:
            return self.r.choice(self.records)
        return self.scalar()

    def record(self):
        """A definition. Some members define another structure in place."""
        r = self.r
        union = r.random() < 0.25
        kw = "union" if union else "struct"
        tag = self.fresh("t")
        fields, text = [], []
        for _ in range(r.randint(1, 4)):
            f = self.fresh("m")
            if r.random() < 0.15:
                inner = [(self.fresh("m"), self.scalar()) for _ in range(r.randint(1, 3))]
                name = self.fresh("t") if r.random() < 0.5 else ""
                t = Record(f"struct {name}" if name else None, inner, False)
                body = " ".join(u.declare(x) + ";" for x, u in inner)
                text.append(f"struct {name} {{ {body} }} {f};")
            else:
                t = self.type(2)
                text.append(t.declare(f) + ";")
            fields.append((f, t))
        name = f"{kw} {tag}"
        if r.random() < 0.3:
            alias = self.fresh("T")
            self.text.append(f"typedef {kw} {tag} {{ {' '.join(text)} }} {alias};")
            name = r.choice([alias, name])
        else:
            self.text.append(f"{kw} {tag} {{ {' '.join(text)} }};")
        self.records.append(Record(name, fields, union))

    # Values

    def number(self, t):
        r = self.r
        if t.name in ("double", "float"):
            return r.choice(["1.5", "0x1p4", "2.25f", ".5", "3", "'b'", "-7.75", "1e2"])
        if t.name == "enum color":
            return r.choice(["RED", "GREEN", "BLUE"])
        if t.name == "_Bool":
            return r.choice(["0", "1", "5"])
        return r.choice([str(r.randint(0, 120)), str(r.randint(0, 120)), "'a'", "BLUE",
                         "sizeof(int)", "1 << 5", "-3" if "unsigned" not in t.name else "3u",
                         "RED ? 2 : 9", "7L", "(char) 260"])

    def whole(self, t):
        """An initializer for all of an object, with its own braces."""
        if isinstance(t, Scalar):
            s = self.number(t)
            return "{" + s + "}" if self.r.random() < 0.04 else s
        if self.auto and self.r.random() < 0.2:
            same = [x for x, u in self.live if u is t]
            if same:
                return self.r.choice(same)
        if isinstance(t, Array) and getattr(t.elem, "name", "") in ("char", "signed char", "unsigned char") \
                and self.r.random() < 0.6:
            s = '"' + "xyz\\n"[: self.r.randint(0, t.n)] + '"'
            if s.endswith('\\"'):
                s = '"ab"'[: t.n + 1] + '"' if t.n < 2 else '"ab"'
            return s if self.r.random() < 0.7 else "{" + s + "}"
        return "{" + ", ".join(self.items(t)) + "}"

    def items(self, t):
        """The items between the braces of an aggregate."""
        r = self.r
        parts = t.parts()
        if isinstance(t, Record) and t.union:
            f, u = r.choice(parts) if r.random() < 0.5 else (None, parts[0][1])
            return [self.whole(u) if f is None else f"{f} = {self.whole(u)}"]
        out, i = [], 0
        while i < len(parts):
            if out and r.random() < 0.15:
                break
            f, u = parts[i]
            if r.random() < 0.2:
                i = r.randrange(len(parts))
                f, u = parts[i]
                path = f
                while not isinstance(u, Scalar) and r.random() < 0.5:
                    g, u = r.choice(u.parts())
                    path += g
                out.append(f"{path} = {self.whole(u)}")
                if path != f:
                    # The next item without a designator would go inside.
                    i = r.randrange(len(parts))
                    f, u = parts[i]
                    out.append(f"{f} = {self.whole(u)}")
            elif r.random() < 0.3 and not isinstance(u, Scalar):
                out += self.flat(u)
            else:
                out.append(self.whole(u))
            i += 1
        return out or [self.whole(parts[0][1])]

    def flat(self, t):
        """Items for every member, without braces. An opening brace at the
        start would be that of the object itself."""
        if isinstance(t, Scalar):
            return [self.number(t)]
        parts = t.parts()
        if isinstance(t, Record) and t.union:
            parts = parts[:1]
        out = []
        for _, u in parts:
            if not out or isinstance(u, Scalar) or self.r.random() < 0.6:
                out += self.flat(u)
            else:
                out.append(self.whole(u))
        return out

    # Statements

    def leaves(self, t, path):
        """The members that can be read, those of a union as bytes."""
        if isinstance(t, Scalar):
            return [(path, t)]
        if isinstance(t, Record) and t.union:
            return []
        return [x for f, u in t.parts() for x in self.leaves(u, path + f)]

    def unions(self, t, path):
        if isinstance(t, Scalar):
            return []
        if isinstance(t, Record) and t.union:
            return [path]
        return [x for f, u in t.parts() for x in self.unions(u, path + f)]

    def change(self, x, t):
        r = self.r
        ls = self.leaves(t, x)
        if not ls:
            return ""
        p, u = r.choice(ls)
        q, v = r.choice(ls)
        fp = u.name in ("double", "float")
        k = r.randrange(6)
        if k == 0:
            # The hash converts a floating member to int.
            wide = "unsigned" in v.name if fp else v.name in ("double", "float")
            return f"{p} = 1;" if wide else f"{p} = {q};"
        if k == 1:
            return f"{p} += {r.randint(1, 9)};" if u.name not in ("char", "signed char", "enum color") else f"{p} = 3;"
        if k == 2 and u.name not in ("_Bool", "int", "long", "enum color"):
            return f"{p}++;"
        if k == 3 and not fp:
            return f"{p} = {p} ? {r.randint(0, 9)} : {r.randint(0, 9)};"
        if k == 4 and u.name != "enum color":
            y = self.fresh("p")
            return f"{{ {u.name} *{y} = &{p}; *{y} = {self.number(u)}; }}"
        return f"if ({p} == {self.number(u)}) {p} = {r.randint(0, 9)};"

    # Expressions. `reads` has members with their types. Signed operands are
    # masked, so that nothing overflows.

    def atom(self, reads):
        r = self.r
        if reads and r.random() < 0.75:
            p, t = r.choice(reads)
            if t.name in ("double", "float"):
                return f"({p} > {r.choice(['0', '1.5', '2.25f', '-1'])})"
            k = r.random()
            if k < 0.3:
                return f"({p} & {r.choice(['7', '63', '0x7fu', '31L', '15ul'])})"
            if k < 0.5:
                return f"({r.choice(['unsigned', 'unsigned long', 'unsigned char', 'unsigned short', 'signed char', '_Bool'])}) {p}"
            if k < 0.6:
                return f"{r.choice(['!', '~', '-', '+'])}({p} & 31)"
            if t.name in ("unsigned", "unsigned long", "byte", "unsigned char", "_Bool"):
                return p
            return f"({p} & 255)"
        return r.choice(["1", "2u", "3L", "'d'", "5ul", "BLUE", "sizeof(short)", "077", "0x1Fu"])

    def expr(self, reads, depth):
        r = self.r
        if depth == 0 or r.random() < 0.15:
            return self.atom(reads)
        a, b = self.expr(reads, depth - 1), self.expr(reads, depth - 1)
        k = r.random()
        if k < 0.4:
            # A 64-bit unsigned operand, or small ones.
            u = r.choice(["unsigned long", "unsigned"])
            return f"(({u}) {a} {r.choice(['+', '-', '*', '&', '|', '^'])} {b})"
        if k < 0.5:
            return f"((unsigned) {a} {r.choice(['/', '%'])} (({b}) | 1u))"
        if k < 0.6:
            return f"((unsigned long) {a} {r.choice(['<<', '>>'])} (({b}) & 15))"
        if k < 0.75:
            return f"({a} {r.choice(['<', '>', '<=', '>=', '==', '!='])} {b})"
        if k < 0.85:
            return f"({a} {r.choice(['&&', '||'])} {b})"
        if k < 0.95:
            return f"({a} ? {b} : {self.expr(reads, depth - 1)})"
        return f"({a}, {b})"

    def function(self):
        """A function that walks over a structure or an array."""
        r = self.r
        t = r.choice(self.records)
        reads = self.leaves(t, "(*p)")
        if not reads:
            return
        f = self.fresh("f")
        n = r.randint(2, 4)
        small = [x for x in reads if x[1].name not in ("enum color", "_Bool")]
        step = ""
        if small:
            q, u = r.choice(small)
            step = f"{q} = {'1.5' if u.name in ('double', 'float') else self.expr(reads, 1)};"
        local = Scalar("unsigned long")
        reads += [("a", Scalar("int")), ("s", local), ("i", Scalar("int"))]
        other = f" + {self.r.choice(self.functions)[0]}(a, a)" if self.functions and r.random() < 0.4 else ""
        kind = r.random()
        if kind < 0.4:
            body = f"for (i = 0; i < {n}; i++) {{ if (i == a) {r.choice(['continue', 'break'])}; s += {self.expr(reads, 2)}; {step} }}"
        elif kind < 0.7:
            cases = " ".join(f"case {c}: s = {self.expr(reads, 1)}; {r.choice(['', 'break;'])}"
                             for c in r.sample(range(8), 3))
            body = f"switch (a & 7) {{ {cases} default: s ^= {self.expr(reads, 2)}; }} {step}"
        else:
            body = f"while (i < {n}) {{ s = s * 3 + {self.expr(reads, 2)}; i++; if (s & 64) goto out; {step} }} out: s++;"
        self.text.append(f"static unsigned long {f}({t.declare('*p')}, int a) {{ int i = 0; unsigned long s = 1; "
                         f"{body} return s{other}; }}")
        self.walkers.append((f, t))

    # Structures as values

    def literal(self, t):
        """An object without a name. `t` is a record."""
        self.auto = False
        return f"({t.name}) {self.whole(t)}"

    def builder(self):
        """A function that takes and returns a structure."""
        r = self.r
        t = r.choice(self.records)
        f = self.fresh("mk")
        self.auto = False
        first = self.change("x", t)
        k = r.random()
        if k < 0.3:
            body = f"return a > {r.randint(0, 9)} ? y : {self.literal(t)};"
        elif k < 0.6:
            body = f"{t.name} x = {self.whole(t)}; {first} if (a & 1) return y; return x;"
        else:
            other = [g for g, u in self.builders if u is t]
            call = f"{r.choice(other)}(a + 1, x)" if other else "x"
            body = f"{t.name} x = y; {first} while (a < 4) {{ {self.change('x', t)} a++; }} return {call};"
        self.text.append(f"static {t.name} {f}(int a, {t.name} y) {{ {body} }}")
        self.builders.append((f, t))

    def made(self, x, t, depth=2):
        """A structure of type `t` that is no variable."""
        r = self.r
        fs = [f for f, u in self.builders if u is t]
        if fs and depth and r.random() < 0.6:
            arg = x if r.random() < 0.5 else self.made(x, t, depth - 1)
            return f"{r.choice(fs)}({r.randint(0, 9)}, {arg})"
        return self.literal(t)

    def exchange(self, x, t):
        """A statement that uses new objects of the type of the variable x."""
        r = self.r
        walk = [f for f, u in self.walkers if u is t]
        reads = self.leaves(t, "")
        k = r.randrange(6)
        if k == 0 and walk:
            return f"h = h * 31 + {r.choice(walk)}(&{self.literal(t)}, {r.randint(0, 9)});"
        if k == 1:
            y = self.fresh("p")
            return f"{{ {t.name} *{y} = &{self.literal(t)}; {self.change('(*' + y + ')', t)} {x} = *{y}; }}"
        if k == 2 and reads:
            p, u = r.choice(reads)
            cast = "(int) " if u.name in ("double", "float") else ""
            return f"h += {cast}({self.literal(t)}){p};"
        if k == 3:
            y, i = self.fresh("v"), self.fresh("i")
            return (f"for (int {i} = 0; {i} < {r.randint(1, 3)}; {i}++) "
                    f"{{ {t.name} {y} = {self.made(x, t)}; {self.change(y, t)} {x} = {y}; }}")
        if k == 4:
            y = self.fresh("p")
            n = r.randint(1, 3)
            items = ", ".join(r.choice([x, self.literal(t), self.made(x, t)]) for _ in range(n))
            return f"{{ {t.name} *{y} = ({t.name}[]) {{ {items} }}; {x} = {y}[{r.randrange(n)}]; }}"
        return f"{x} = {self.made(x, t)};"

    def plain(self):
        f = self.fresh("g")
        reads = [("x", Scalar(self.r.choice(list(INTS)))), ("y", Scalar(self.r.choice(list(INTS))))]
        t = self.r.choice(["unsigned long", "int", "unsigned char", "short", "_Bool", "unsigned"])
        e = self.expr(reads, 3)
        # The conversion of a large value to a signed type is defined by gcc.
        self.text.append(f"static {t} {f}({reads[0][1].name} x, {reads[1][1].name} y) {{ return {e}; }}")
        self.functions.append((f, t))

    def mix(self, x, t):
        out, ls = [], self.leaves(t, x)
        for p, u in ls if len(ls) <= 40 else self.r.sample(ls, 40):
            k = "(int) (4 * {})" if u.name in ("double", "float") else "{}"
            out.append(f"h = h * 31 + {k.format(p)};")
        return out

    def unit(self):
        r = self.r
        # With a negative constant, gcc also takes int for the type.
        self.text += ["typedef unsigned char byte;", "enum color { RED, GREEN = 'c', BLUE, DARK = -9 };"]
        for _ in range(r.randint(2, 5)):
            self.record()
        for _ in range(r.randint(0, 2)):
            self.plain()
        for _ in range(r.randint(0, 2)):
            self.function()
        for _ in range(r.randint(1, 3) if self.temps else 0):
            self.builder()
        body, last = [], []
        for _ in range(r.randint(2, 5)):
            t = self.type(3)
            x = self.fresh("v")
            where = r.random()
            open_ = isinstance(t, Array) and r.random() < 0.3 and not isinstance(t.elem, Array)
            decl = t.declare(x)
            self.auto = where >= 0.55
            init = self.whole(t)
            if open_:
                t = Array(t.elem, 1)
                init = "{" + self.whole(t.elem) + "}"
                decl = t.elem.declare(x + "[]")
            if where < 0.4:
                s = r.choice(["", "static "])
                init = "" if r.random() < 0.1 and not open_ else " = " + init
                self.text.append(f"{s}{decl}{init};")
            elif where < 0.55:
                body.append(f"static {decl} = {init};")
            else:
                body.append(f"{decl} = {init};")
            if isinstance(t, Record):
                self.live.append((x, t))
            if isinstance(t, Record) and r.random() < 0.4:
                y = self.fresh("v")
                body.append(f"{t.declare(y)} = {x};")
                if r.random() < 0.5:
                    last.append(self.change(y, t))
                last += self.mix(y, t)
            for _ in range(r.randint(0, 3)):
                last.append(self.change(x, t))
            for _ in range(r.randint(1, 3) if self.temps and isinstance(t, Record) else 0):
                last.append(self.exchange(x, t))
            for f, u in self.walkers:
                if u is t:
                    last.append(f"h = h * 31 + {f}(&{x}, {r.randint(0, 9)});")
            reads = self.leaves(t, x)[:20]
            if reads and r.random() < 0.7:
                last.append(f"h ^= {self.expr(reads, 3)};")
            if reads and self.functions and r.random() < 0.5:
                g, _ = r.choice(self.functions)
                last.append(f"h += {g}({self.expr(reads, 1)}, {self.expr(reads, 1)});")
            last += self.mix(x, t)
            if r.random() < 0.3:
                last.append(f"h += sizeof {x};")
        lines = self.text + ["int main(void) {", "  unsigned h = 7;"]
        lines += ["  " + s for s in body + last if s]
        return "\n".join(lines + ["  return h % 251;", "}", ""])


def main():
    out, count = Path(sys.argv[1]), int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    temps = sys.argv[4:] == ["temps"]
    out.mkdir(parents=True, exist_ok=True)
    for i in range(seed, seed + count):
        (out / f"r{i:05}.c").write_text(Unit(i, temps).unit())


main()
