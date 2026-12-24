#!/usr/bin/env python3
"""Compile C programs with lcc-arm, run them in Unicorn and compare them with clang.

usage: arm-run.py [-j N] [-target NAME[,NAME...]] [-stack BYTES] FILE.c ...

A target is MODEL-ABI as for lcc-arm, with -thumb for Thumb code. Each program is
preprocessed by clang with the headers of tests/arm/include and of CompCert,
compiled by lcc-arm, assembled and linked by clang and lld with CompCert's
runtime for 64-bit integers and a small library (tests/arm/libc.c). Standard
output and the exit status must agree with the same source compiled by clang -O0
for the same target and run in the same emulator. If clang refuses the source,
the reference is upstream CompCert, if tests/arm-upstream.sh has built it. Unicorn
checks no alignment. A program outside of lcc-arm's verified expansion is compiled
with -fallback and counted apart.
Needs COMPCERT_ROOT, clang and lld 14 or later, and Unicorn 2.
"""
import math
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import unicorn as uc
from unicorn import arm_const as arm

ROOT = Path(__file__).resolve().parent.parent
HERE = ROOT / "tests/arm"
COMPCERT = Path(os.environ.get("COMPCERT_ROOT", ROOT.parent))
LCC = ROOT / ".lake/build/bin/lcc-arm"
UPSTREAM = ROOT / ".lake/upstream/ccomp-armv7a-eabihf"
LLD = os.environ.get("ARM_LLD", "ld.lld-19")
STACK, STACK_SIZE, STOP = 0x70000000, 1 << 26, 0x7F000000
MATH = "sin cos tan asin acos atan atan2 pow sqrt floor ceil exp log fmod fabs".split()
AEABI = ("idiv uidiv idivmod uidivmod ldivmod uldivmod l2d ul2d l2f ul2f d2lz d2ulz f2lz f2ulz").split()
# Where long has 32 bits.
UNDEFINED = {n: "%ld with a constant of type long long" for n in ("15_printf", "51_miniprintf")}
RUNTIME = ("dtos dtou sar sdiv shl shr smod smulh stod stof udivmod udiv umod umulh utod utof").split()


def sh(*args, **kw):
    r = subprocess.run([str(a) for a in args], capture_output=True, **kw)
    if r.returncode:
        raise RuntimeError(f"{Path(str(args[0])).name}: {r.stderr.decode(errors='replace')[:1500]}")
    return r.stdout


class Target:
    def __init__(self, name):
        self.name = name
        base, _, mode = name.partition("-thumb")
        self.lcc = base
        model, abi = base.split("-")
        self.thumb = name.endswith("-thumb") or model.endswith("v7m")
        self.big = model.startswith("armeb")
        self.model = "arm" + model[5:] if self.big else model
        self.hard = abi == "eabihf"
        self.be8 = self.big and self.model != "armv6"
        prefix = ("thumbeb" if self.big else "thumb") if self.model == "armv7m" else ("armeb" if self.big else "arm")
        self.clang = ["clang", f"--target={prefix}-none-{'eabihf' if self.hard else 'eabi'}",
                      f"-march={dict(armv7a='armv7-a', armv7r='armv7-r', armv7m='armv7e-m').get(self.model, self.model)}",
                      *([f"-mfpu={'vfpv2' if self.model.startswith('armv6') else 'fpv5-d16' if self.model == 'armv7m' else 'vfpv3-d16'}"]),
                      f"-mfloat-abi={'hard' if self.hard else 'softfp'}",
                      *(["-mthumb"] if self.thumb else ["-marm"])]
        self.options = ["-target", base, *(["-mthumb"] if self.thumb else ["-marm"])]
        self.order = ">" if self.big else "<"


def round_single(n):
    """The bits of the single-precision number next to the integer n."""
    size = abs(n).bit_length()
    if size > 24:
        shift = size - 24
        q, r = abs(n) >> shift, abs(n) & ((1 << shift) - 1)
        q += r > 1 << (shift - 1) or (r == 1 << (shift - 1) and q & 1)
        n = (q << shift) * (1 if n > 0 else -1)
    return struct.unpack("<I", struct.pack("<f", float(n)))[0]


class Machine:
    def __init__(self, target, image):
        self.target, self.out, self.status, self.error, self.given = target, [], None, None, []
        self.symbols = symbols = {}
        for line in sh("llvm-nm", "--defined-only", image).decode().splitlines():
            addr, _, name = line.split()
            symbols[name] = int(addr, 16)
        mode = uc.UC_MODE_THUMB if target.thumb else uc.UC_MODE_ARM
        mode |= uc.UC_MODE_ARMBE8 if target.be8 else uc.UC_MODE_BIG_ENDIAN if target.big else 0
        self.uc = m = uc.Uc(uc.UC_ARCH_ARM, mode)
        data, order = image.read_bytes(), target.order
        phoff, = struct.unpack_from(order + "I", data, 28)
        phnum, = struct.unpack_from(order + "H", data, 44)
        loaded, ranges = [], []
        for i in range(phnum):
            kind, off, addr, _, filesz, memsz, _, _ = struct.unpack_from(order + "8I", data, phoff + 32 * i)
            if kind == 1 and memsz:
                loaded.append((addr, memsz, data[off:off + filesz]))
        for lo, hi in sorted((a & ~4095, (a + n + 4095) & ~4095) for a, n, _ in loaded):
            if ranges and lo <= ranges[-1][1]:
                ranges[-1][1] = max(hi, ranges[-1][1])
            else:
                ranges.append([lo, hi])
        for lo, hi in ranges:
            m.mem_map(lo, hi - lo)
        for addr, _, contents in loaded:
            m.mem_write(addr, contents)
        m.mem_map(STACK, STACK_SIZE)
        m.mem_map(STOP, 4096)
        if target.big:
            m.reg_write(arm.UC_ARM_REG_CPSR, m.reg_read(arm.UC_ARM_REG_CPSR) | (1 << 9))
        m.reg_write(arm.UC_ARM_REG_C1_C0_2, m.reg_read(arm.UC_ARM_REG_C1_C0_2) | (15 << 20))
        m.reg_write(arm.UC_ARM_REG_FPEXC, 1 << 30)
        for name in MATH + ["__aeabi_" + n for n in AEABI] + ["printf", "fprintf", "exit", "abort", "write", "getchar"]:
            if name in symbols:
                at = symbols[name] & ~1
                m.hook_add(uc.UC_HOOK_CODE, self.hook(name), begin=at, end=at)

    def reg(self, n):
        return self.uc.reg_read(arm.UC_ARM_REG_R0 + n)

    def words(self):
        """The words of the arguments, in the base calling convention."""
        for n in range(4):
            yield self.reg(n)
        sp = self.uc.reg_read(arm.UC_ARM_REG_SP)
        while True:
            yield struct.unpack(self.target.order + "I", self.uc.mem_read(sp, 4))[0]
            sp += 4

    def string(self, addr):
        s = b""
        while (c := bytes(self.uc.mem_read(addr, 1))) != b"\0":
            s, addr = s + c, addr + 1
        return s

    def format(self, position):
        words, count = self.words(), 0

        def word():
            nonlocal count
            count += 1
            return next(words)

        def pair():
            if count % 2:
                word()
            a, b = word(), word()
            return (a << 32 | b) if self.target.big else (b << 32 | a)

        for _ in range(position):
            word()
        fmt = self.string(word())

        def signed(v, bits):
            v &= (1 << bits) - 1
            return v - (1 << bits) if v >> (bits - 1) else v

        def one(m):
            flags, width, size, conv = m.groups()
            if conv == b"%":
                return b"%"
            if width and b"*" in width:
                width = re.sub(rb"\*", lambda _: b"%d" % signed(word(), 32), width)
            spec, c = (b"%" + flags + (width or b"")).decode(), conv.decode()
            if c in "fFeEgG":
                return ((spec + c) % struct.unpack("<d", struct.pack("<Q", pair()))[0]).encode()
            long = size in (b"ll", b"j")
            v, bits = (pair(), 64) if long else (word(), 32)
            if c in "di":
                return ((spec + "d") % signed(v, bits)).encode()
            if c in "uxXo":
                if v == 0 and c in "xX":
                    spec = spec.replace("#", "")  # C writes zero without 0x, Python with it
                return ((spec + ("d" if c == "u" else c)) % v).encode()
            if c == "c":
                return bytes([v & 255])
            if c == "s":
                return ((spec + "s") % self.string(v).decode("latin1")).encode("latin1")
            if c == "p":
                return hex(v).encode() if v else b"(nil)"
            raise RuntimeError(f"printf conversion {c}")

        return re.sub(rb"%([-+ #0]*)((?:\d+|\*)?(?:\.(?:\d+|\*)?)?)(hh|h|ll|l|z|j|t)?(.)", one, fmt, flags=re.S)

    def fp(self, n):
        if self.target.hard:
            v = self.uc.reg_read(arm.UC_ARM_REG_D0 + n)
        else:
            a, b = self.reg(2 * n), self.reg(2 * n + 1)
            v = a << 32 | b if self.target.big else b << 32 | a
        return struct.unpack("<d", struct.pack("<Q", v))[0]

    def aeabi(self, name):
        """A function of the run-time ABI: integer registers in and out."""
        big, order = self.target.big, self.target.order
        a, b, c, d = (self.reg(n) for n in range(4))
        x, y = ((a << 32 | b, c << 32 | d) if big else (b << 32 | a, d << 32 | c))
        single = struct.unpack("<f", struct.pack("<I", a))[0]
        double = struct.unpack("<d", struct.pack("<Q", x))[0]

        def signed(v, n):
            return v - (1 << n) if v >> (n - 1) else v

        def split(v):
            v &= (1 << 64) - 1
            return list(struct.unpack(order + "2I", struct.pack(order + "Q", v)))

        def divide(m, n):  # C rounds to zero
            q = abs(m) // abs(n) * (1 if (m < 0) == (n < 0) else -1) if n else 0
            return q, m - q * n

        if name in ("idiv", "uidiv", "idivmod", "uidivmod"):
            q, r = divide(a, b) if name[0] == "u" else divide(signed(a, 32), signed(b, 32))
            out = [q & 0xFFFFFFFF] + ([r & 0xFFFFFFFF] if name.endswith("mod") else [])
        elif name.endswith("ldivmod"):
            q, r = divide(x, y) if name[0] == "u" else divide(signed(x, 64), signed(y, 64))
            out = split(q) + split(r)
        elif name.endswith("l2d"):
            v = float(x if name[0] == "u" else signed(x, 64))
            out = split(struct.unpack("<Q", struct.pack("<d", v))[0])
        elif name.endswith("l2f"):
            out = [round_single(x if name[0] == "u" else signed(x, 64))]
        else:
            v = double if name[0] == "d" else single
            lo, hi = (0, (1 << 64) - 1) if "u" in name else (-(1 << 63), (1 << 63) - 1)
            out = split(0 if v != v else lo if v < lo else hi if v > hi else int(v))
        for n, v in enumerate(out + [0xBAD0BAD0] * (4 - len(out))):
            self.uc.reg_write(arm.UC_ARM_REG_R0 + n, v)
        self.uc.reg_write(arm.UC_ARM_REG_R12, 0xBAD0BAD0)

    def hook(self, name):
        def run(m, addr, size, data):
            try:
                result = None
                if name.startswith("__aeabi_"):
                    return self.aeabi(name[8:])
                if name == "printf":
                    text = self.format(0)
                    self.out.append(text)
                    result = len(text)
                elif name == "fprintf":
                    result = len(self.format(1))
                elif name == "write":
                    if self.reg(0) == 1:
                        self.out.append(bytes(m.mem_read(self.reg(1), self.reg(2))))
                    result = self.reg(2)
                elif name == "getchar":
                    result = self.given.pop(0) if self.given else 0xFFFFFFFF
                elif name in ("exit", "abort"):
                    self.status = self.reg(0) & 255 if name == "exit" else 134
                    m.emu_stop()
                else:
                    f = getattr(math, name)
                    v = f(self.fp(0), self.fp(1)) if name in ("atan2", "pow", "fmod") else f(self.fp(0))
                    v, = struct.unpack("<Q", struct.pack("<d", v))
                    if self.target.hard:
                        m.reg_write(arm.UC_ARM_REG_D0, v)
                    else:
                        lo, hi = v & 0xFFFFFFFF, v >> 32
                        m.reg_write(arm.UC_ARM_REG_R0, hi if self.target.big else lo)
                        m.reg_write(arm.UC_ARM_REG_R1, lo if self.target.big else hi)
                # The library may clobber every caller-saved register.
                if result is not None:
                    m.reg_write(arm.UC_ARM_REG_R0, result)
                    m.reg_write(arm.UC_ARM_REG_R1, 0xBAD0BAD0)
                for r in (arm.UC_ARM_REG_R2, arm.UC_ARM_REG_R3, arm.UC_ARM_REG_R12):
                    m.reg_write(r, 0xBAD0BAD0)
                for n in range(0 if result is not None or not self.target.hard else 1, 8):
                    m.reg_write(arm.UC_ARM_REG_D0 + n, 0x7FF80BAD0BAD0BAD)
            except Exception as e:  # reported by run()
                self.error = e
                m.emu_stop()
        return run

    def run(self, limit):
        top, m = STACK + STACK_SIZE - 4096, self.uc
        m.reg_write(arm.UC_ARM_REG_SP, top)
        m.reg_write(arm.UC_ARM_REG_LR, STOP | int(self.target.thumb))
        saved = {arm.UC_ARM_REG_R4 + n: 0x1111 * (n + 1) for n in range(8)}
        saved |= {arm.UC_ARM_REG_D8 + n: 0x40000000 + n for n in range(8)}
        for r, v in saved.items():
            m.reg_write(r, v)
        entry = self.symbols["main"]
        m.emu_start(entry | int(self.target.thumb), STOP, timeout=limit * 1000000)
        if self.error:
            raise self.error
        if self.status is None:
            if m.reg_read(arm.UC_ARM_REG_PC) & ~1 != STOP:
                raise RuntimeError("time limit")
            if m.reg_read(arm.UC_ARM_REG_SP) != top:
                raise RuntimeError("stack pointer not restored")
            for r, v in saved.items():
                if m.reg_read(r) != v:
                    raise RuntimeError(f"callee-saved register {r} not preserved")
            self.status = self.reg(0) & 255
        return b"".join(self.out), self.status


def library(target, work):
    lib = work / f"lib-{target.name}"
    lib.mkdir()
    objects = [lib / "libc.o"]
    sh(*target.clang, "-O1", "-w", "-ffreestanding", "-fno-builtin", "-c", "-o", objects[0], HERE / "libc.c")
    model = ["-DMODEL_" + target.model, "-DABI_" + ("hardfloat" if target.hard else "eabi"),
             "-DENDIANNESS_" + ("big" if target.big else "little"), "-DSYS_linux"]
    for name in ["i64_" + r for r in RUNTIME] + ["vararg"]:
        objects.append(lib / f"{name}.o")
        # GNU as accepts the second definition of a label at the same address.
        source = (COMPCERT / f"runtime/arm/{name}.S").read_text()
        (lib / f"{name}.S").write_text(re.sub(r"(FUNCTION\((\w+)\)\n)\2:\n", r"\1", source))
        sh(*target.clang, *model, "-I", COMPCERT / "runtime/arm", "-c", "-o", objects[-1], lib / f"{name}.S")
    return objects


def link(target, objects, image):
    sh(LLD, "-static", "-e", "main", "--allow-multiple-definition", *(["--be8"] if target.be8 else []),
       "-Ttext=0x10000", "-o", image, *objects)


def flags_of(source):
    m = re.search(r"^// FLAGS: (.*)", source.read_text(errors="replace"), re.M)
    return ["-DWAVE_LEVEL=2"] + (m.group(1).split() if m else [])


def headers(flags):
    return ["-nostdinc", "-I", HERE / "include", "-I", COMPCERT / "runtime/include",
            *(f for f in flags if f.startswith("-D"))]


def preprocess(source, target, flags, include, out):
    standard = next((f for f in flags if f.startswith("-std=")), "-std=c99")
    sh(*target.clang, "-E", standard, "-U__GNUC__", "-U__clang__", "-U__SIZEOF_INT128__", "-D__COMPCERT__",
       "-D__COMPCERT_WCHAR_TYPE__=unsigned int", "-U__STDC_IEC_559_COMPLEX__", "-D__STDC_NO_ATOMICS__",
       "-D__STDC_NO_COMPLEX__", "-D__STDC_NO_THREADS__", "-D__STDC_NO_VLA__", *include, "-w", "-o", out, source)


def lcc(target, options, source, out):
    """Compile with lcc-arm. The result tells whether the expansion is verified."""
    r = subprocess.run([str(a) for a in [LCC, *target.options, "-fallback", *options, source, "-o", out]],
                       capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("lcc-arm: " + r.stderr)
    return "expansion is not verified" not in r.stderr


def ccomp(target, options, source, out):
    """Compile with upstream CompCert, whose configuration file names the target."""
    text = (UPSTREAM / "compcert.ini").read_text()
    for key, value in dict(model=target.model, abi="hardfloat" if target.hard else "eabi",
                           endianness="big" if target.big else "little").items():
        text, n = re.subn(rf"^{key}=.*$", f"{key}={value}", text, flags=re.M)
        assert n == 1, key
    ini = out.with_suffix(".ini")
    ini.write_text(text)
    mode = [] if target.model == "armv6" else ["-mthumb" if target.thumb else "-marm"]
    sh(UPSTREAM / "ccomp", "-conf", ini, *mode, *options, "-S", source, "-o", out)


def one(source, target, libs, work, stack, limit=600):
    if source.stem in UNDEFINED:
        return "undefined", UNDEFINED[source.stem]
    base = work / f"{source.stem}-{target.name}"
    flags = flags_of(source)
    source_i, text, obj, image = (base.with_name(base.name + e) for e in (".i", ".s", ".o", ".elf"))
    preprocess(source, target, flags, headers(flags), source_i)
    options = [f for f in flags if not f.startswith(("-D", "-std="))]
    try:
        verified = lcc(target, [*(["-stack", stack] if stack else []), *options], source_i, text)
    except RuntimeError as e:
        return "rejected", str(e).strip()
    sh(*target.clang, "-c", "-o", obj, text)
    link(target, [obj, *libs], image)
    got = Machine(target, image).run(limit)
    ref, ref_image = base.with_name(base.name + ".ref.o"), base.with_name(base.name + ".ref.elf")
    try:
        sh(*target.clang, "-w", "-O0", "-ffp-contract=off", "-fno-builtin", "-nostdinc", "-I", HERE / "include",
           "-isystem", sh("clang", "-print-resource-dir").decode().strip() + "/include",
           *(f for f in flags if f.startswith(("-D", "-std="))), "-c", "-o", ref, source)
    except RuntimeError as e:
        if not (UPSTREAM / "ccomp").exists():
            return "no reference", str(e).splitlines()[0]
        ccomp(target, options, source_i, base.with_name(base.name + ".ref.s"))
        sh(*target.clang, "-c", "-o", ref, base.with_name(base.name + ".ref.s"))
    link(target, [ref, *libs], ref_image)
    want = Machine(target, ref_image).run(limit)
    if got == want:
        return "pass" if verified else "pass, not verified", ""
    return "FAIL", f"status {got[1]} instead of {want[1]}; output {got[0][-200:]!r} instead of {want[0][-200:]!r}"


def job(args):
    source, target = args[0], args[1]
    try:
        return source.stem, target.name, *one(*args)
    except Exception as e:
        return source.stem, target.name, "FAIL", f"{type(e).__name__}: {e}"


def main(argv):
    jobs, targets, stack = 4, "armv7a-eabihf", None
    while argv and argv[0].startswith("-"):
        option, value, *argv = argv
        if option == "-j":
            jobs = int(value)
        elif option == "-target":
            targets = value
        elif option == "-stack":
            stack = value
        else:
            sys.exit(__doc__)
    counts = {}
    with tempfile.TemporaryDirectory(prefix="arm-run.", dir=ROOT / ".lake") as work:
        work = Path(work)
        targets = [Target(t) for t in targets.split(",")]
        libs = {t.name: library(t, work) for t in targets}
        tasks = [(Path(s), t, libs[t.name], work, stack) for t in targets for s in argv]
        with ProcessPoolExecutor(jobs) as pool:
            for name, target, result, detail in pool.map(job, tasks):
                counts[result] = counts.get(result, 0) + 1
                if not result.startswith("pass"):
                    print(f"{result}: {name} {target}: {' | '.join(detail.splitlines())[:600]}", flush=True)
    print(", ".join(f"{v} {k}" for k, v in sorted(counts.items())))
    return 1 if counts.get("FAIL") else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
