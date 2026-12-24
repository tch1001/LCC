#!/usr/bin/env python3
"""Run compiled AArch64 programs in Unicorn and compare them with a reference build.

usage: aarch64-run.py linux|macos WORK_DIR NAME=FILE.c ...

WORK_DIR/NAME.lean.s is assembled and linked with clang and lld (ELF or Mach-O)
against a small library. Standard output and the exit status must agree with the
same source compiled by clang for AArch64 or, if clang rejects it, by x86-64
CompCert ($COMPCERT_ROOT/ccomp). The CPU is QEMU's model inside Unicorn; it does
not check the alignment of SP or the DWARF directives.
"""
import math
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_CODE
from unicorn.arm64_const import (UC_ARM64_REG_X0, UC_ARM64_REG_X30, UC_ARM64_REG_D0,
                                 UC_ARM64_REG_SP, UC_ARM64_REG_PC, UC_ARM64_REG_CPACR_EL1)

HERE = Path(__file__).resolve().parent / "aarch64-upstream"
RUNTIME = Path(os.environ.get("UPSTREAM", HERE.parents[1] / ".lake/upstream"))
STACK, STACK_SIZE, STOP = 0x7F0000000000, 1 << 27, 0x7F1000000000
TARGET = {"linux": "aarch64-linux-gnu", "macos": "arm64-apple-macos11"}
MATH = "sin cos tan asin acos atan atan2 pow sqrt floor ceil exp log fmod fabs".split()


def sh(*args, **kw):
    r = subprocess.run([str(a) for a in args], capture_output=True, **kw)
    if r.returncode:
        raise RuntimeError(f"{args[0]}: {r.stderr.decode(errors='replace')[:2000]}")
    return r.stdout


def tool(name):
    for candidate in [name] + [f"{name}-{v}" for v in range(25, 13, -1)]:
        if shutil.which(candidate):
            return candidate
    raise RuntimeError(f"{name} is not installed")


def link(system, work, objects, out, *options):
    if system == "linux":
        sh(tool("ld.lld"), "-static", "-e", "main", "-z", "max-page-size=4096", *options, "-o", out, *objects)
    else:
        sh(tool("ld64.lld"), "-arch", "arm64", "-platform_version", "macos", "11.0", "11.0",
           "-no_fixup_chains", "-no_adhoc_codesign", "-dead_strip_dylibs", "-e", "_main",
           "-undefined", "error", *options, "-o", out, *objects)


def segments(system, data):
    """Yield (address, size, contents) for each loadable segment."""
    if system == "linux":
        phoff, = struct.unpack_from("<Q", data, 32)
        phnum, = struct.unpack_from("<H", data, 56)
        for i in range(phnum):
            kind, _, off, addr, _, filesz, memsz, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + 56 * i)
            if kind == 1:
                yield addr, memsz, data[off:off + filesz]
    else:
        ncmds, = struct.unpack_from("<I", data, 16)
        at = 32
        for _ in range(ncmds):
            cmd, size = struct.unpack_from("<II", data, at)
            if cmd == 0x19:  # LC_SEGMENT_64
                addr, memsz, off, filesz = struct.unpack_from("<QQQQ", data, at + 24)
                if filesz or addr:
                    yield addr, memsz, data[off:off + filesz]
            at += size


class Machine:
    def __init__(self, system, image):
        self.system, self.out, self.status = system, [], None
        self.symbols = symbols = {}
        for line in sh("llvm-nm", "--defined-only", image).decode().splitlines():
            addr, _, name = line.split()
            symbols[name[1:] if system == "macos" else name] = int(addr, 16)
        self.uc = uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        loaded = list(segments(system, image.read_bytes()))
        ranges = []  # whole pages, merged where segments share or touch one
        for lo, hi in sorted((a & ~4095, (a + n + 4095) & ~4095) for a, n, _ in loaded):
            if ranges and lo <= ranges[-1][1]:
                ranges[-1][1] = max(hi, ranges[-1][1])
            else:
                ranges.append([lo, hi])
        for lo, hi in ranges:
            uc.mem_map(lo, hi - lo)
        for addr, _, contents in loaded:
            uc.mem_write(addr, contents)
        uc.mem_map(STACK, STACK_SIZE)
        uc.mem_map(STOP, 4096)
        uc.reg_write(UC_ARM64_REG_CPACR_EL1, 3 << 20)
        for name in MATH + ["printf", "fprintf", "exit", "abort", "write"]:
            if name in symbols:
                uc.hook_add(UC_HOOK_CODE, self.hook(name), begin=symbols[name], end=symbols[name])
        self.entry = symbols["main"]

    def reg(self, n):
        return self.uc.reg_read(UC_ARM64_REG_X0 + n)

    def fp(self, n):
        return struct.unpack("<d", struct.pack("<Q", self.uc.reg_read(UC_ARM64_REG_D0 + n)))[0]

    def string(self, addr):
        s = b""
        while (c := bytes(self.uc.mem_read(addr, 1))) != b"\0":
            s, addr = s + c, addr + 1
        return s

    def varargs(self, fixed):
        """The variable arguments of a call, in the calling convention of the system."""
        sp, ints, floats = self.uc.reg_read(UC_ARM64_REG_SP), fixed, 0
        while True:
            kind = yield
            if self.system == "linux" and kind == "d" and floats < 8:
                value, floats = self.fp(floats), floats + 1
            elif self.system == "linux" and kind == "i" and ints < 8:
                value, ints = self.reg(ints), ints + 1
            else:
                value = struct.unpack("<d" if kind == "d" else "<Q", self.uc.mem_read(sp, 8))[0]
                sp += 8
            yield value

    def format(self, fmt, fixed):
        args = self.varargs(fixed)

        def arg(kind):
            next(args)
            return args.send(kind)

        def one(m):
            flags, width, size, conv = m.groups()
            if conv == b"%":
                return b"%"
            if width and b"*" in width:
                width = re.sub(rb"\*", lambda _: b"%d" % signed(arg("i"), 32), width)
            spec = (b"%" + flags + (width or b"")).decode()
            c = conv.decode()
            if c in "fFeEgG":
                return ((spec + c) % arg("d")).encode()
            v = arg("i")
            bits = 64 if size in (b"l", b"ll", b"z", b"j", b"t") else 32
            if c in "di":
                return ((spec + "d") % signed(v, bits)).encode()
            if c in "uxXo":
                return ((spec + ("d" if c == "u" else c)) % (v & ((1 << bits) - 1))).encode()
            if c == "c":
                return bytes([v & 255])
            if c == "s":
                return ((spec + "s") % self.string(v).decode("latin1")).encode("latin1")
            if c == "p":
                return hex(v).encode() if v else b"(nil)"
            raise RuntimeError(f"printf conversion {c}")

        def signed(v, bits):
            v &= (1 << bits) - 1
            return v - (1 << bits) if v >> (bits - 1) else v

        return re.sub(rb"%([-+ #0]*)((?:\d+|\*)?(?:\.(?:\d+|\*)?)?)(hh|h|ll|l|z|j|t)?(.)", one, fmt, flags=re.S)

    def hook(self, name):
        def run(uc, addr, size, data):
            try:
                if name == "printf":
                    text = self.format(self.string(self.reg(0)), 1)
                    self.out.append(text)
                    uc.reg_write(UC_ARM64_REG_X0, len(text))
                elif name == "fprintf":
                    self.format(self.string(self.reg(1)), 2)
                elif name == "write":
                    if self.reg(0) & 0xFFFFFFFF == 1:
                        self.out.append(bytes(uc.mem_read(self.reg(1), self.reg(2))))
                    uc.reg_write(UC_ARM64_REG_X0, self.reg(2))
                elif name in ("exit", "abort"):
                    self.status = self.reg(0) & 255 if name == "exit" else 134
                    uc.emu_stop()
                else:
                    f = getattr(math, name)
                    v = f(self.fp(0), self.fp(1)) if name in ("atan2", "pow", "fmod") else f(self.fp(0))
                    uc.reg_write(UC_ARM64_REG_D0, struct.unpack("<Q", struct.pack("<d", v))[0])
                # The library may clobber every caller-saved register.
                for n in range(1, 19):
                    uc.reg_write(UC_ARM64_REG_X0 + n, 0xBAD0BAD0BAD0BAD0)
            except Exception as e:  # reported by run()
                self.error = e
                uc.emu_stop()
        return run

    def run(self, limit):
        self.error = None
        top = STACK + STACK_SIZE - 4096
        self.uc.reg_write(UC_ARM64_REG_SP, top)
        self.uc.reg_write(UC_ARM64_REG_X30, STOP)
        saved = {n: 0x1111 * n for n in range(19, 29)}
        for n, v in saved.items():
            self.uc.reg_write(UC_ARM64_REG_X0 + n, v)
        self.uc.emu_start(self.entry, STOP, timeout=limit * 1000000)
        if self.error:
            raise self.error
        if self.status is None:
            if self.uc.reg_read(UC_ARM64_REG_PC) != STOP:
                raise RuntimeError("time limit")
            if self.uc.reg_read(UC_ARM64_REG_SP) != top:
                raise RuntimeError("stack pointer not restored")
            for n, v in saved.items():
                if self.reg(n) != v:
                    raise RuntimeError(f"x{n} not preserved")
            self.status = self.reg(0) & 255
        return b"".join(self.out), self.status


def flags_of(source):
    m = re.search(r"^// FLAGS: (.*)", source.read_text(errors="replace"), re.M)
    return ["-DWAVE_LEVEL=2"] + (m.group(1).split() if m else [])


def by_clang(source, base, system, libs, limit):
    """The program compiled by clang for the same target, in the same emulator."""
    obj, image = base.with_suffix(".clang.o"), base.with_suffix(".clang.image")
    sh("clang", f"--target={TARGET['linux']}", "-isystem", "/usr/include/x86_64-linux-gnu", "-w", "-O0",
       "-ffp-contract=off", "-fno-stack-protector", *flags_of(source), *(
           ["-fsigned-char"] if system == "macos" else []), "-c", "-o", obj, source)
    link("linux", obj.parent, [obj, *libs], image)
    return Machine("linux", image).run(limit)


def by_ccomp(source, base):
    """The program compiled by x86-64 CompCert, for sources with its extensions."""
    exe, root = base.with_suffix(".native"), Path(os.environ["COMPCERT_ROOT"])
    sh(root / "ccomp", "-stdlib", root / "runtime", "-I", root / "runtime/include", "-fall",
       *flags_of(source), "-o", exe, source, "-lm")
    r = subprocess.run([str(exe)], capture_output=True, timeout=60)
    return r.stdout, r.returncode if r.returncode >= 0 else 128 - r.returncode


def reference(source, base, system, libs, limit):
    """The compiler that accepts the source, and what the program then does."""
    try:
        return "clang", by_clang(source, base, system, libs, limit)
    except RuntimeError as e:
        if not str(e).startswith(("clang", "ld")):
            raise
        return "CompCert", by_ccomp(source, base)


def library(target, work):
    """Compile the library and CompCert's own runtime for variable arguments."""
    libs = [work / f"libc-{target}.o", work / f"vararg-{target}.o"]
    sh("clang", f"--target={TARGET[target]}", "-O1", "-w", "-ffreestanding", "-fno-builtin",
       "-fno-stack-protector", "-c", "-o", libs[0], HERE / "libc.c")
    sh("clang", f"--target={TARGET[target]}", "-c", "-o", libs[1], "-DMODEL_default",
       "-DABI_" + ("apple" if target == "macos" else "standard"), "-DENDIANNESS_little",
       f"-DSYS_{target}", RUNTIME / f"ccomp-{target}/runtime/aarch64/vararg.S")
    return libs


def main():
    system, work = sys.argv[1], Path(sys.argv[2])
    limit = int(os.environ.get("LIMIT", "60"))
    libs = {target: library(target, work) for target in {system, "linux"}}
    ok, bad = {"clang": 0, "CompCert": 0}, 0
    suffix = os.environ.get("SUFFIX", ".lean.s")
    for item in sys.argv[3:]:
        name, source = item.split("=", 1)
        source, base = Path(source), work / name
        try:
            compiler, expected = reference(source, base, system, libs["linux"], limit)
            obj, image = base.with_suffix(".o"), base.with_suffix(".image")
            sh("clang", f"--target={TARGET[system]}", "-c", "-o", obj, work / (name + suffix))
            link(system, work, [obj, *libs[system]], image)
            actual = Machine(system, image).run(limit)
            if actual != expected:
                raise RuntimeError(f"expected {expected[1]}, {expected[0][-200:]!r}\n"
                                   f"     got {actual[1]}, {actual[0][-200:]!r}")
            ok[compiler] += 1
        except (RuntimeError, UcError, subprocess.TimeoutExpired) as e:
            bad += 1
            print(f"{name}: {e}")
    print(f"{system}: {ok['clang']} programs agree with clang, {ok['CompCert']} with x86-64 "
          f"CompCert, {bad} do not")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
