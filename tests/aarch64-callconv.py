#!/usr/bin/env python3
"""C files that exercise the calling conventions of AArch64, for a comparison
of lcc-aarch64 with upstream CompCert.

  tests/aarch64-callconv.py DIR FIRST LAST

writes DIR/callN.c for the seeds FIRST to LAST. Each file has functions with
up to 14 parameters of random scalar types and small structures: a
definition that reads every parameter, a call of it with constants, a call of
an external function with the same types, and a call of a variadic function
with these arguments after one or two named ones. So the code has arguments
in integer and floating-point registers, on the stack with the padding of
each ABI, the normalization of small arguments and results, and results of
every type. The files are compiled, not run:

  tests/aarch64-callconv.py DIR 1 200 &&
    FLAGS=-fstruct-passing tests/aarch64-c-compare.sh linux DIR/*.c
"""
import random
import sys

SCALARS = ["char", "signed char", "unsigned char", "short", "unsigned short", "int", "unsigned",
           "long", "unsigned long", "long long", "unsigned long long", "float", "double", "_Bool",
           "char *", "double *"]
STRUCTS = {
    "struct s1": "struct s1 { char a; };",
    "struct s2": "struct s2 { int a; short b; };",
    "struct s3": "struct s3 { long a; double b; };",
    "struct s4": "struct s4 { float a; float b; };",
    "struct s5": "struct s5 { long a; long b; long c; };",
    "union u1": "union u1 { int a; double b; };",
}


def constant(rng, ty):
    if ty in ("float", "double"):
        return f"{rng.randint(-999, 999)}.{rng.randint(0, 99)}" + ("f" if ty == "float" else "")
    if ty == "_Bool":
        return str(rng.randint(0, 1))
    if ty.endswith("*"):
        return f"({ty})0"
    if ty in STRUCTS:
        return f"g_{ty.split()[1]}"
    return str(rng.randint(-120, 120) if "unsigned" not in ty else rng.randint(0, 250))


def value(ty, name):
    """An expression of type long or double that reads the parameter."""
    if ty in STRUCTS:
        return f"(long){name}.a"
    if ty.endswith("*"):
        return f"({name} != 0)"
    return name


def function(rng, i, out):
    n = rng.choice([0, 1, 2, 3, 5, 7, 8, 9, 10, 12, 14])
    kinds = SCALARS + (list(STRUCTS) if rng.random() < 0.4 else [])
    params = [rng.choice(kinds) for _ in range(n)]
    result = rng.choice(SCALARS[:14] + ["void"] + (list(STRUCTS) if rng.random() < 0.2 else []))
    decl = ", ".join(f"{t} a{k}" for k, t in enumerate(params)) or "void"
    types = ", ".join(params) or "void"
    args = ", ".join(constant(rng, t) for t in params)
    total = " + ".join(f"{k + 1} * {value(t, f'a{k}')}" for k, t in enumerate(params)) or "0"
    out.append(f"{result} ext{i}({types});")
    out.append(f"{result} def{i}({decl})\n{{")
    if result == "void":
        out.append(f"  sink = {total};\n}}")
    elif result in STRUCTS:
        out.append(f"  {result} r = g_{result.split()[1]};\n  r.a = {total};\n  return r;\n}}")
    elif result.endswith("*"):
        out.append(f"  sink = {total};\n  return 0;\n}}")
    else:
        out.append(f"  return ({result})({total});\n}}")
    keep = "" if result == "void" else f"{result} x = "
    use = "" if result == "void" else (" sink = x.a;" if result in STRUCTS else " sink = x;")
    out.append(f"void call{i}(void) {{ {keep}def{i}({args});{use} }}")
    out.append(f"void callext{i}(void) {{ {keep}ext{i}({args});{use} }}")
    named = rng.randint(1, 2)
    fixed = ", ".join(["int", "double"][:named])
    first = ", ".join(["1", "2.5"][:named])
    scalar = [constant(rng, t) for t in params if t not in STRUCTS]
    out.append(f"int var{i}({fixed}, ...);")
    out.append(f"void callvar{i}(void) {{ sink = var{i}({', '.join([first] + scalar)}); }}")


def main():
    directory, first, last = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, last + 1):
        rng = random.Random(seed)
        out = [d for d in STRUCTS.values()]
        out += [f"{t} g_{t.split()[1]};" for t in STRUCTS]
        out.append("double sink;")
        for i in range(8):
            function(rng, i, out)
        with open(f"{directory}/call{seed}.c", "w") as f:
            f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
