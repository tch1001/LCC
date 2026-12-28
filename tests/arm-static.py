#!/usr/bin/env python3
"""Compile C programs to static Linux executables with `lcc-arm -static` and run them.

usage: arm-static.py [-j N] [-target NAME[,NAME...]] [-stack BYTES] FILE.c|DIRECTORY ...

The files of a directory are one program. They are compiled one by one and
linked by lcc-arm, in both orders.

No assembler, linker or library is involved in the executable. The emulator
does what the kernel does: it reads the program headers, maps the segments with
their rights and a stack, fills the registers with garbage, starts at the entry
point and knows three system calls: exit_group, and write and read of one byte
on standard output and standard input. Output and exit status must agree with
the same source compiled by clang -O0, or by upstream CompCert where clang
refuses it, and linked with the library of tests/arm-run.py. The program under
test gets its library from the headers of tests/arm-static/include: C code over
putchar and getchar, compiled with it. A program that declares write or strlen
itself gets tests/arm-static/libc.c as one more file. A file NAME.in next to
NAME.c is the input. Programs that need more are refused by the compiler and
counted apart, by what they need. If the stack of a program has no static
bound, 1 MiB is assumed. A program that reads or writes a volatile global
variable is compiled with these variables as ordinary memory, and counted apart.
Needs what tests/arm-run.py needs.
"""
from concurrent.futures import ProcessPoolExecutor
import importlib.util
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

import unicorn as uc
from unicorn import arm_const as arm

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("arm_run", ROOT / "tests/arm-run.py")
run = importlib.util.module_from_spec(spec)
sys.modules["arm_run"] = run  # for pickle
spec.loader.exec_module(run)
PAGE, TOP, SPACE = 4096, 0xBEFFF000, 1 << 23
INCLUDE = ROOT / "tests/arm-static/include"
LIBC = ROOT / "tests/arm-static/libc.c"


class Process:
    def __init__(self, target, image, given=b"", seed=1):
        data, chance = image.read_bytes(), random.Random(seed)
        self.out, self.given, self.writable = [], list(given), []
        header = struct.unpack_from("<16sHHIIIIIHHHHHH", data)
        ident, kind, machine, version, entry, phoff, _, flags, _, phentsize, phnum = header[:11]
        if ident[:7] != b"\x7fELF\1\1\1" or (kind, machine, version, phentsize) != (2, 40, 1, 32) or flags >> 24 != 5 or entry % 4:
            raise RuntimeError("the kernel refuses this file")
        self.uc = m = uc.Uc(uc.UC_ARCH_ARM, uc.UC_MODE_ARM)
        self.status = self.error = None
        for i in range(phnum):
            kind, off, addr, _, filesz, memsz, rights, _ = struct.unpack_from("<8I", data, phoff + 32 * i)
            if kind != 1:
                continue
            if addr % PAGE != off % PAGE or rights & 3 == 3:
                raise RuntimeError("the kernel refuses this segment")
            lo, hi = addr // PAGE * PAGE, -(-(addr + memsz) // PAGE) * PAGE
            m.mem_map(lo, hi - lo, sum(u for bit, u in ((4, uc.UC_PROT_READ), (2, uc.UC_PROT_WRITE), (1, uc.UC_PROT_EXEC)) if rights & bit))
            m.mem_write(addr, data[off:off + filesz])
            if rights & 2:
                self.writable.append(range(addr, addr + memsz))
        m.mem_map(TOP - SPACE, SPACE, uc.UC_PROT_READ | uc.UC_PROT_WRITE)
        m.reg_write(arm.UC_ARM_REG_C1_C0_2, m.reg_read(arm.UC_ARM_REG_C1_C0_2) | (15 << 20))
        m.reg_write(arm.UC_ARM_REG_FPEXC, 1 << 30)
        for n in range(16):
            m.reg_write(arm.UC_ARM_REG_D0 + n, chance.getrandbits(64))
        for n in range(13):
            m.reg_write(arm.UC_ARM_REG_R0 + n, chance.getrandbits(32))
        self.sp = TOP - 8 * chance.randrange(64)
        m.mem_write(self.sp, chance.randbytes(TOP - self.sp))
        m.reg_write(arm.UC_ARM_REG_LR, chance.getrandbits(32))
        m.reg_write(arm.UC_ARM_REG_SP, self.sp)
        m.hook_add(uc.UC_HOOK_INTR, self.interrupt)
        self.entry = entry

    def interrupt(self, m, number, _):
        call = m.reg_read(arm.UC_ARM_REG_R7) if number == 2 else None
        file, at, count = (m.reg_read(arm.UC_ARM_REG_R0 + n) for n in range(3))
        if call == 248:
            self.status = file & 255
            if m.reg_read(arm.UC_ARM_REG_SP) != self.sp:
                self.error = "stack pointer not restored"
        elif call == 4 and (file, count) == (1, 1):
            self.out.append(bytes(m.mem_read(at, 1)))
            m.reg_write(arm.UC_ARM_REG_R0, 1)
            return
        elif call == 3 and (file, count) == (0, 1) and any(at in r for r in self.writable):
            if self.given:
                m.mem_write(at, bytes([self.given.pop(0)]))
                m.reg_write(arm.UC_ARM_REG_R0, 1)
            else:
                m.reg_write(arm.UC_ARM_REG_R0, 0)
            return
        else:
            self.error = f"exception {number}" if call is None else f"system call {call}({file}, {at:#x}, {count})"
        m.emu_stop()

    def run(self, limit):
        try:
            self.uc.emu_start(self.entry, 0xFFFFFFF0, timeout=limit * 1000000)
        except uc.UcError as e:
            raise RuntimeError(f"{e} at {self.uc.reg_read(arm.UC_ARM_REG_PC):#x}")
        if self.error or self.status is None:
            raise RuntimeError(self.error or "time limit")
        return b"".join(self.out), self.status


def one(source, target, libs, work, stack, limit=600):
    base = work / f"{source.stem}-{target.name}"
    sources = sorted(source.glob("*.c")) if source.is_dir() else [source]
    flags = [] if source.is_dir() else run.flags_of(source)
    image = base.with_name(base.name + ".elf")
    inputs = [base.with_name(f"{base.name}-{s.stem}.i") for s in sources]
    include = ["-nostdinc", "-I", INCLUDE, "-I", run.COMPCERT / "runtime/include", *(f for f in flags if f.startswith("-D"))]
    for s, i in zip(sources, inputs):
        run.preprocess(s, target, flags, include, i)
    given = source.with_suffix(".in").read_bytes() if source.with_suffix(".in").is_file() else b""
    options = [f for f in flags if not f.startswith(("-D", "-std="))]

    def compile(*bound, order=1):
        r = subprocess.run([str(a) for a in [run.LCC, "-static", *target.options, *bound, *options, *inputs[::order], "-o", image]],
                           capture_output=True, text=True)
        return r.returncode, r.stderr

    verdict = "pass"
    code, message = compile("-stack", stack)
    needs = re.search(r"needs (\w+)", message) if code else None
    if needs and needs.group(1) in ("write", "strlen") and len(inputs) == 1:
        inputs.append(base.with_name(base.name + "-libc.i"))
        run.preprocess(LIBC, target, flags, include, inputs[-1])
        verdict = "pass, with libc.c"
        code, message = compile("-stack", stack)
    if code and "stack" in message and len(inputs) == 1:
        verdict = "pass, stack not checked"
        code, message = compile()
    if code:
        needs = re.search(r"needs (\w+)", message)
        return ("refused: needs " + needs.group(1) if needs else "refused"), message.strip()
    if "volatile global variables are ordinary memory" in message:
        verdict += ", volatile variables as memory"
    got = Process(target, image, given).run(limit)
    if len(inputs) > 1:
        code, message = compile("-stack", stack, order=-1)
        if code or Process(target, image, given).run(limit) != got:
            return "FAIL", "in the other order: " + message.strip()
    refs, ref_image = [base.with_name(f"{base.name}-{s.stem}.ref.o") for s in sources], base.with_name(base.name + ".ref.elf")
    for s, ref in zip(sources, refs):
        try:
            run.sh(*target.clang, "-w", "-O0", "-ffp-contract=off", "-fno-builtin", "-nostdinc", "-I", run.HERE / "include",
                   "-isystem", run.sh("clang", "-print-resource-dir").decode().strip() + "/include",
                   *(f for f in flags if f.startswith(("-D", "-std="))), "-c", "-o", ref, s)
        except RuntimeError as e:
            # As in tests/arm-run.py: where clang refuses the source, the reference is upstream CompCert.
            if not (run.UPSTREAM / "ccomp").exists():
                return "no reference", str(e).splitlines()[0]
            run.preprocess(s, target, flags, run.headers(flags), ref.with_suffix(".i"))
            run.ccomp(target, options, ref.with_suffix(".i"), ref.with_suffix(".s"))
            run.sh(*target.clang, "-c", "-o", ref, ref.with_suffix(".s"))
    run.link(target, [*refs, *libs], ref_image)
    reference = run.Machine(target, ref_image)
    reference.given = list(given)
    want = reference.run(limit)
    if source.stem in run.UNDEFINED and got[1] == want[1]:
        return "undefined", run.UNDEFINED[source.stem]
    if got[1] != want[1]:
        return "FAIL", f"status {got[1]} instead of {want[1]}"
    if got == want:
        return verdict, ""
    at = next((k for k, (a, b) in enumerate(zip(got[0], want[0])) if a != b), min(len(got[0]), len(want[0])))
    return "FAIL", f"output at byte {at}: {got[0][max(at - 60, 0):at + 60]!r} instead of {want[0][max(at - 60, 0):at + 60]!r}"


def job(args):
    try:
        return args[0].stem, args[1].name, *one(*args)
    except Exception as e:
        return args[0].stem, args[1].name, "FAIL", f"{type(e).__name__}: {e}"


def main(argv):
    jobs, targets, stack = 4, "armv7a-eabihf", "65536"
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
    with tempfile.TemporaryDirectory(prefix="arm-static.", dir=ROOT / ".lake") as work:
        work = Path(work)
        targets = [run.Target(t) for t in targets.split(",")]
        libs = {t.name: run.library(t, work) for t in targets}
        tasks = [(Path(s), t, libs[t.name], work, stack) for t in targets for s in argv]
        with ProcessPoolExecutor(jobs) as pool:
            for name, target, result, detail in pool.map(job, tasks):
                counts[result] = counts.get(result, 0) + 1
                if result in ("FAIL", "refused"):
                    print(f"{result}: {name} {target}: {' | '.join(detail.splitlines())[:600]}", flush=True)
    print(", ".join(f"{n} {k}" for k, n in sorted(counts.items(), key=lambda kv: -kv[1])))
    return 1 if counts.get("FAIL") or not counts else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
