#!/usr/bin/env python3
"""Run with lake env python3 tests/riscv-leaf.py after lake build LCC.RISCV.

Differential register tests for the experimental RISC-V path. Requires
clang with both RISC-V targets, ld.lld, pyelftools, and Unicorn 2.
"""
from pathlib import Path
import os
import random
import shutil
import subprocess
import tempfile

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_MODE_RISCV64
from unicorn.riscv_const import UC_RISCV_REG_X0, UC_RISCV_REG_PC, UC_RISCV_REG_F10, UC_RISCV_REG_MSTATUS


def functions(bits):
    """Return function name, C parameter declaration, return type, expression."""
    for ty, tag in [("int", "i"), ("unsigned", "u"),
                    ("long", "l"), ("unsigned long", "ul")]:
        params = f"{ty} x, {ty} y"
        for name, op in [("eq", "=="), ("ne", "!="), ("lt", "<"),
                         ("le", "<="), ("gt", ">"), ("ge", ">=")]:
            yield tag + name, params, "int", f"x {op} y"
        for name, op in [("add", "+"), ("sub", "-"), ("mul", "*"),
                         ("and", "&"), ("or", "|"), ("xor", "^")]:
            yield tag + name, params, ty, f"x {op} y"
        for name, op in [("div", "/"), ("rem", "%")]:
            # Avoid zero divisors and signed MIN / -1.
            yield tag + name, params, ty, f"x {op} ((y & 255) + 1)"
        yield tag + "shr", params, ty, "x >> (y & 31)"
        if ty.startswith("unsigned"):
            yield tag + "shl", params, ty, "x << (y & 31)"
        yield tag + "inv", params, ty, "~x"
        yield tag + "neg", params, ty, "-x"
        yield tag + "not", params, "int", "!x"
    yield "cast8s", "int x", "int", "(signed char)x"
    yield "cast8u", "int x", "int", "(unsigned char)x"
    yield "cast16s", "int x", "int", "(short)x"
    yield "cast16u", "int x", "int", "(unsigned short)x"
    yield "mix", "unsigned x, unsigned y", "unsigned", "(x ^ (y << 4)) + 0xdeadbeefU"
    yield "mixed", "int x, unsigned y", "int", "x < y"
    yield "longsize", "unsigned long x", "unsigned long", "(x + 1UL) >> 1"
    yield "deep", "int x, int y", "int", "x + (y + (x + (y + (x + y))))"
    yield "args", ", ".join(f"int a{i}" for i in range(8)), "int", \
        "a0 + a1 * a2 + a3 - a4 * a5 + (a6 ^ a7)"
    for n in (0, 1, 2047, 2048, 4095, 4096, 0x7ffff7ff, 0x7ffff800,
              0x7fffffff, 0x80000000, 0x80000800, 0xfffff800, 0xffffffff):
        yield f"lit{n}", "void", "unsigned", f"{n}U"
    for ty, tag in [("long long", "ll"), ("unsigned long long", "ull")]:
        for k, expr in enumerate(["x + y", "x - y", "x * y", "(x * y) + x", "x ^ y", "x & y", "x | y",
                                  "-x", "~x", "-(~(x + y))", "(x - y) + 0x80000000ULL"]):
            yield f"{tag}_op{k}", f"{ty} x, {ty} y", ty, expr
        for shift in (0, 1, 17, 31, 32, 33, 47, 63):
            yield f"{tag}_shr{shift}", f"{ty} x", ty, f"x >> {shift}"
            if ty.startswith("unsigned"):
                yield f"{tag}_shl{shift}", f"{ty} x", ty, f"x << {shift}"
    yield "llargs", ", ".join(f"long long a{i}" for i in range(4)), "long long", \
        "a0 - a1 + a2 - a3"
    yield "llconst", "void", "unsigned long long", "0x123456789abcdef0ULL"
    if bits == 64:
        yield "widen", "unsigned x", "unsigned long", "x"
        yield "widen_s", "int x", "long", "x"
        yield "narrow_long", "long x", "int", "(int)x"
        yield "widen_mix", "long x, unsigned y", "long", "x * y"
        yield "wide_shift", "unsigned long x, int y", "unsigned long", "x << (y & 63)"
        for n in (0x7ffff800, 0x7fffffff, 0x80000000, 0x123456789abcdef0,
                  0x8000000000000000, 0xffffffff80000000, 0xffffffffffffffff,
                  0xfffffffffffff7ff, 0xfffff80080080080, 0x7ff7ff7ff7ff7ff7,
                  0x8008008008008008, 0xabcdefabcdefabcd, 0x7fffffffffffffff):
            yield f"wide{n}", "void", "unsigned long long", f"0x{n:x}ULL"


def fp_functions():
    for ty, tag in [("float", "s"), ("double", "d")]:
        params = f"{ty} x, {ty} y, {ty} z"
        suf = "f" if tag == "s" else ""
        exprs = {"add": "x + y", "sub": "x - y", "mul": "x * y", "div": "x / y",
                 "mix": "(x - y) * (y + z)", "neg": "-x",
                 "neg_sum": "-(x+y)", "abs_quotient": f"__builtin_fabs{suf}(x/y)",
                 "deep": "(x + y) / (y - z) - (z + x) * (z / x)",
                 "abs": f"__builtin_fabs{suf}(x)", "sqrt": f"__builtin_sqrt{suf}(x)",
                 "fma": f"__builtin_fma{suf}(x, y, z)",
                 "nested": f"__builtin_fma{suf}(x + z, y / x, -z)"}
        for name, expr in exprs.items():
            yield tag + name, params, ty, expr
    yield "fp_eight", ", ".join(f"double f{i}" for i in range(8)), "double", \
        "f0 + f1 * f2 + f3 - f4 * f5 + (f6 / f7)"


def build(bits, source, exe, compressed, entry="ieq"):
    obj = exe.with_suffix(".o")
    ext = "imafdc" if compressed else "imafd"
    abi = "lp64d" if bits == 64 else "ilp32d"
    # Lake prepends Lean's bootstrap LLVM, which lacks RISC-V. Use system tools.
    clang = os.getenv("CLANG") or shutil.which("clang", path=os.defpath) or "clang"
    lld = os.getenv("LD_LLD") or shutil.which("ld.lld", path=os.defpath) or "ld.lld"
    opts = ["-O2", "-fwrapv", "-fno-pic", "-ffp-contract=off", "-fno-math-errno"] if source.suffix == ".c" else []
    subprocess.run([clang, f"--target=riscv{bits}-linux-gnu", f"-march=rv{bits}{ext}",
                    f"-mabi={abi}", *opts, "-mno-relax",
                    "-c", str(source), "-o", str(obj)], check=True)
    subprocess.run([lld, "-e", entry, "-Ttext=0x10000", "--no-relax",
                    str(obj), "-o", str(exe)], check=True)


class Machine:
    def __init__(self, bits, path, compressed):
        self.uc = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32 if bits == 32 else UC_MODE_RISCV64)
        self.uc.reg_write(UC_RISCV_REG_MSTATUS, 0x6000)
        self.uc.mem_map(0x10000, 0x20000)
        self.mask = (1 << bits) - 1
        with path.open("rb") as f:
            elf = ELFFile(f)
            assert elf.elfclass == bits and elf.little_endian
            assert elf["e_flags"] & 6 == 4, "wrong RISC-V floating-point ABI"
            assert bool(elf["e_flags"] & 1) == compressed
            self.entries = {s.name: s["st_value"] for s in
                            elf.get_section_by_name(".symtab").iter_symbols()}
            self.sizes = {s.name: s["st_size"] for s in
                          elf.get_section_by_name(".symtab").iter_symbols()}
            for section in elf.iter_sections():
                if section["sh_flags"] & 2 and section.data_size:
                    self.uc.mem_write(section["sh_addr"], section.data())

    def function_bytes(self, name):
        return bytes(self.uc.mem_read(self.entries[name], self.sizes[name]))

    def call(self, name, args, fp_width=None, split=False):
        uc = self.uc
        stop = 0x2ff00
        uc.reg_write(UC_RISCV_REG_X0 + 1, stop)
        for i, value in enumerate(args):
            if fp_width:
                uc.reg_write(UC_RISCV_REG_F10 + i, value)
            else:
                uc.reg_write(UC_RISCV_REG_X0 + 10 + i, value & self.mask)
        saved = [2, 3, 4, 8, 9, *range(18, 28)]
        for i in saved:
            uc.reg_write(UC_RISCV_REG_X0 + i, 0x20000 + 16 * i)
        uc.emu_start(self.entries[name], stop, count=256)
        assert uc.reg_read(UC_RISCV_REG_PC) == stop, name
        for i in saved:
            assert uc.reg_read(UC_RISCV_REG_X0 + i) == 0x20000 + 16 * i, (name, i)
        if fp_width:
            return uc.reg_read(UC_RISCV_REG_F10) & ((1 << fp_width) - 1)
        result = uc.reg_read(UC_RISCV_REG_X0 + 10) & self.mask
        if split:
            result |= (uc.reg_read(UC_RISCV_REG_X0 + 11) & self.mask) << 32
        return result


def emit(bits, src, *options):
    return subprocess.run(["lean", "--run", "tests/RISCVEmit.lean", f"rv{bits}", *options, str(src)],
                          text=True, capture_output=True, check=False)


def encode(bits, src, dst):
    result = subprocess.run(["lean", "--run", "tests/RISCVBytes.lean",
                             f"rv{bits}", str(src), str(dst)], text=True, capture_output=True)
    assert result.returncode == 0, result.stderr + result.stdout
    return result.stdout


def check_integer_fields(bits, cases, work, machine):
    src = work / "integer.i"
    src.write_text("".join(f"{ret} {name}({args}) {{ return {expr}; }}\n"
                           for name, args, ret, expr in cases))
    fields = {}
    for line in encode(bits, src, "--dump").splitlines():
        name, *ns = line.split()
        fields[name] = bytes(map(int, ns))
    assert set(fields) == {name for name, *_ in cases}
    for name, body in fields.items():
        expected = machine.function_bytes(name)
        assert body == expected, (bits, name, body.hex(), expected.hex())


def checked_main(bits, work, compressed):
    src = work / "main.c"
    src.write_text("int main(void) { return (int)((0xffffffffUL + 1UL) >> 16) - 7; }")
    result = emit(bits, src, "--checked-main")
    assert result.returncode == 0, result.stderr + result.stdout
    asm = work / "main.s"
    asm.write_text(result.stdout)
    expected = (1 << 32) - 7 if bits == 32 else 65529
    for path, name in [(asm, "lcc-main"), (src, "clang-main")]:
        exe = work / name
        build(bits, path, exe, compressed, "main")
        machine = Machine(bits, exe, compressed)
        if not compressed and path == asm:
            raw = work / "main.bin"
            encode(bits, src, raw)
            assert raw.read_bytes() == machine.function_bytes("main")
        got = machine.call("main", [])
        assert got == expected, (bits, name, hex(expected), hex(got))
    src.write_text("int main(void) { return 1 / 0; }")
    bad = emit(bits, src, "--checked-main")
    assert bad.returncode == 2 and "stuck" in bad.stderr and not bad.stdout


def test(bits, work, compressed):
    cases = list(functions(bits))
    fp_cases = list(fp_functions())
    # Upstream CompCert names and the equivalent Clang builtin expressions.
    aliases = {"fmadd": "__builtin_fma(x,y,z)", "fmsub": "__builtin_fma(x,y,-z)",
               "fnmadd": "__builtin_fma(-x,y,-z)", "fnmsub": "__builtin_fma(-x,y,z)"}
    fp_cases += [("test_" + op, "double x, double y, double z", "double",
                  f"__builtin_{op}(x,y,z)") for op in aliases]
    src = work / "cases.c"
    src.write_text("".join(f"{ret} {name}({args}) {{ return {expr}; }}\n"
                           for name, args, ret, expr in cases + fp_cases))
    result = emit(bits, src)
    assert result.returncode == 0, result.stderr + result.stdout
    assert "\tli\t" not in result.stdout
    asm = work / "lcc.s"
    asm.write_text(result.stdout)
    ref_c = src.read_text()
    for op, expr in aliases.items():
        ref_c = ref_c.replace(f"__builtin_{op}(x,y,z)", expr)
    src.write_text(ref_c)
    build(bits, asm, work / "lcc", compressed)
    build(bits, src, work / "ref", compressed)
    lcc, ref = (Machine(bits, work / n, compressed) for n in ["lcc", "ref"])
    if not compressed:
        check_integer_fields(bits, cases, work, lcc)
    rng = random.Random(0xC317 + bits)
    count = 0
    for name, args, ret, _ in cases:
        specs = args.split(", ")
        widths = [64 if "long long" in s else bits if "long" in s else 32 for s in specs]
        split = bits == 32 and "long long" in ret
        edge = [0, 1, -1, -2, 2048, -2048, 0x7fffffff, 0x80000000,
                0xffffffff, 0x7fffffffffffffff, 0x8000000000000000]
        for j in range(40):
            inputs = []
            for i, width in enumerate(widths):
                v = edge[(j + i) % len(edge)] if j < len(edge) else rng.getrandbits(width)
                # The RV64 ABI sign-extends even unsigned 32-bit arguments.
                sign = 1 << (width - 1)
                if bits == 32 and width == 64:
                    inputs.extend([v & 0xffffffff, (v >> 32) & 0xffffffff])
                else:
                    inputs.append(((v & (2 * sign - 1)) ^ sign) - sign)
            a, b = lcc.call(name, inputs, split=split), ref.call(name, inputs, split=split)
            assert a == b, (bits, name, inputs, hex(a), hex(b))
            count += 1
    fp_count = 0
    for name, params, ty, _ in fp_cases:
        size = 32 if ty == "float" else 64
        box = 0xffffffff00000000 if size == 32 else 0
        sign = 1 << (size - 1)
        inf = 0x7f800000 if size == 32 else 0x7ff0000000000000
        one = 0x3f800000 if size == 32 else 0x3ff0000000000000
        edges = [0, sign, one, sign | one, inf, inf | sign, 1, inf - 1, inf + 77,
                 inf + (1 << (22 if size == 32 else 51)) + 1, sign | (inf + 91)]
        for j in range(40):
            inputs = [box | (edges[(j + i) % len(edges)] if j < len(edges) else
                             rng.getrandbits(size)) for i in range(len(params.split(", ")))]
            a, b = lcc.call(name, inputs, size), ref.call(name, inputs, size)
            assert a == b, (bits, name, inputs, hex(a), hex(b))
            fp_count += 1
    src.write_text("int ok(void) { return 1; } int bad(int *x) { return *x; }")
    bad = emit(bits, src)
    assert bad.returncode == 2 and "unsupported" in bad.stderr and not bad.stdout
    checked_main(bits, work, compressed)
    print(f"RV{bits}IMAFD{'C' if compressed else ''}: {len(cases)} integer and {len(fp_cases)} FP functions, "
          f"{count} + {fp_count} matching calls, checked main and two rejections")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for width in [32, 64]:
            for compressed in [False, True]:
                test(width, Path(tmp), compressed)
