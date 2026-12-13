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
from unicorn.riscv_const import UC_RISCV_REG_X0, UC_RISCV_REG_PC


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
    if bits == 64:
        yield "widen", "unsigned x", "unsigned long", "x"
        yield "widen_s", "int x", "long", "x"
        yield "narrow_long", "long x", "int", "(int)x"
        yield "widen_mix", "long x, unsigned y", "long", "x * y"
        yield "wide_shift", "unsigned long x, int y", "unsigned long", "x << (y & 63)"
        for n in (0x7ffff800, 0x7fffffff, 0x80000000, 0x123456789abcdef0,
                  0x8000000000000000, 0xffffffff80000000, 0xffffffffffffffff):
            yield f"wide{n}", "void", "unsigned long long", f"0x{n:x}ULL"


def build(bits, source, exe):
    obj = exe.with_suffix(".o")
    abi = "lp64d" if bits == 64 else "ilp32d"
    # Lake prepends Lean's bootstrap LLVM, which lacks RISC-V. Use system tools.
    clang = os.getenv("CLANG") or shutil.which("clang", path=os.defpath) or "clang"
    lld = os.getenv("LD_LLD") or shutil.which("ld.lld", path=os.defpath) or "ld.lld"
    opts = ["-O2", "-fwrapv", "-fno-pic"] if source.suffix == ".c" else []
    subprocess.run([clang, f"--target=riscv{bits}-linux-gnu", f"-march=rv{bits}imafd",
                    f"-mabi={abi}", *opts, "-mno-relax",
                    "-c", str(source), "-o", str(obj)], check=True)
    subprocess.run([lld, "-e", "ieq", "-Ttext=0x10000", "--no-relax",
                    str(obj), "-o", str(exe)], check=True)


class Machine:
    def __init__(self, bits, path):
        self.uc = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32 if bits == 32 else UC_MODE_RISCV64)
        self.uc.mem_map(0x10000, 0x20000)
        self.mask = (1 << bits) - 1
        with path.open("rb") as f:
            elf = ELFFile(f)
            assert elf.elfclass == bits and elf.little_endian
            assert elf["e_flags"] & 6 == 4, "wrong RISC-V floating-point ABI"
            self.entries = {s.name: s["st_value"] for s in
                            elf.get_section_by_name(".symtab").iter_symbols()}
            for section in elf.iter_sections():
                if section["sh_flags"] & 2 and section.data_size:
                    self.uc.mem_write(section["sh_addr"], section.data())

    def call(self, name, args):
        uc = self.uc
        stop = 0x2ff00
        uc.reg_write(UC_RISCV_REG_X0 + 1, stop)
        for i, value in enumerate(args):
            uc.reg_write(UC_RISCV_REG_X0 + 10 + i, value & self.mask)
        saved = [2, 3, 4, 8, 9, *range(18, 28)]
        for i in saved:
            uc.reg_write(UC_RISCV_REG_X0 + i, 0x20000 + 16 * i)
        uc.emu_start(self.entries[name], stop, count=256)
        assert uc.reg_read(UC_RISCV_REG_PC) == stop, name
        for i in saved:
            assert uc.reg_read(UC_RISCV_REG_X0 + i) == 0x20000 + 16 * i, (name, i)
        return uc.reg_read(UC_RISCV_REG_X0 + 10) & self.mask


def emit(bits, src):
    return subprocess.run(["lean", "--run", "tests/RISCVEmit.lean", f"rv{bits}", str(src)],
                          text=True, capture_output=True, check=False)


def test(bits, work):
    cases = list(functions(bits))
    src = work / "cases.c"
    src.write_text("".join(f"{ret} {name}({args}) {{ return {expr}; }}\n"
                           for name, args, ret, expr in cases))
    result = emit(bits, src)
    assert result.returncode == 0, result.stderr + result.stdout
    asm = work / "lcc.s"
    asm.write_text(result.stdout)
    build(bits, asm, work / "lcc")
    build(bits, src, work / "ref")
    lcc, ref = (Machine(bits, work / n) for n in ["lcc", "ref"])
    rng = random.Random(0xC317 + bits)
    count = 0
    for name, args, _, _ in cases:
        specs = args.split(", ")
        widths = [bits if "long" in s else 32 for s in specs]
        edge = [0, 1, -1, -2, 2048, -2048, 0x7fffffff, 0x80000000,
                0xffffffff, 0x7fffffffffffffff, 0x8000000000000000]
        for j in range(40):
            inputs = []
            for i, width in enumerate(widths):
                v = edge[(j + i) % len(edge)] if j < len(edge) else rng.getrandbits(width)
                # The RV64 ABI sign-extends even unsigned 32-bit arguments.
                sign = 1 << (width - 1)
                inputs.append(((v & (2 * sign - 1)) ^ sign) - sign)
            a, b = lcc.call(name, inputs), ref.call(name, inputs)
            assert a == b, (bits, name, inputs, hex(a), hex(b))
            count += 1
    src.write_text("int ok(void) { return 1; } int bad(int *x) { return *x; }")
    bad = emit(bits, src)
    assert bad.returncode == 2 and "unsupported" in bad.stderr and not bad.stdout
    print(f"RV{bits}: {len(cases)} functions, {count} matching calls and fail-closed rejection")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for width in [32, 64]:
            test(width, Path(tmp))
