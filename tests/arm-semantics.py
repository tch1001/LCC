#!/usr/bin/env python3
"""Execute random ARM instructions in Unicorn and compare with the semantics.

usage: arm-semantics.py [-n COUNT] [-seed SEED] [TARGET ...]

tests/arm/Semantics.lean chooses instructions and states, and computes the
effect with the semantics of expanded assembly that the theorems are about. Here
the text from the printer is assembled by clang and run in the emulator from the
same state. Whatever the semantics defines must agree: core registers, the
halves of D registers, flags and memory. This tests the instructions that
do not jump, their printed form, the numbers of the floating-point model, the
text of block copies and volatile accesses, and CompCert's library for 64-bit
integers, whose meaning is an assumption of the theorems.
"""
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import unicorn as uc
from unicorn import arm_const as arm

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("arm_run", ROOT / "tests/arm-run.py")
arm_run = importlib.util.module_from_spec(spec)
sys.modules["arm_run"] = arm_run
spec.loader.exec_module(arm_run)

TARGETS = ["armv6-eabi", "armebv6-eabi", "armv7a-eabihf", "armebv7a-eabihf", "armv7a-eabihf-thumb", "armv7r-eabi",
           "armv7m-eabihf", "armv7a-eabi", "armv7r-eabihf"]
CODE, DATA = 0x10000, 0x20000000
CORE = [arm.UC_ARM_REG_R0 + n for n in range(13)] + [arm.UC_ARM_REG_SP, arm.UC_ARM_REG_LR]
NAMES = [f"r{n}" for n in range(13)] + ["sp", "lr"] + [f"s{n}" for n in range(32)]


def assemble(target, texts, libs, work):
    """The object code, after leaving out what the assembler refuses."""
    refused = {}
    source, obj, image = work / "t.s", work / "t.o", work / "t.elf"
    head = [".syntax unified", ".text"] + ([".thumb"] if target.thumb else [".arm"])
    while True:
        lines, owner = list(head), {}
        for n, text in enumerate(texts):
            if n in refused:
                continue
            for line in [".balign 4", f"c{n}:", *text.split(";"), f"e{n}:"]:
                lines.append(line)
                owner[len(lines)] = n
        source.write_text("\n".join(lines) + "\n")
        r = subprocess.run([*target.clang, "-c", "-o", obj, source], capture_output=True, text=True)
        if r.returncode == 0:
            break
        errors = re.findall(r":(\d+):\d+: error: (.*)", r.stderr)
        assert errors, r.stderr
        for line, message in errors:
            refused[owner[int(line)]] = message
    arm_run.sh(arm_run.LLD, "-static", "-e", "0", *(["--be8"] if target.be8 else []), "--allow-multiple-definition", f"-Ttext={CODE:#x}", "-o", image, obj, *libs)
    symbols = {name: int(addr, 16) for addr, _, name in
               (l.split() for l in arm_run.sh("llvm-nm", "--defined-only", image).decode().splitlines())}
    raw = work / "t.bin"
    arm_run.sh("llvm-objcopy", "-O", "binary", "-j", ".text", image, raw)
    return raw.read_bytes(), symbols, refused


def machine(target, code):
    mode = uc.UC_MODE_THUMB if target.thumb else uc.UC_MODE_ARM
    mode |= uc.UC_MODE_ARMBE8 if target.be8 else uc.UC_MODE_BIG_ENDIAN if target.big else 0
    m = uc.Uc(uc.UC_ARCH_ARM, mode)
    m.mem_map(CODE, (len(code) + 8191) & ~4095)
    m.mem_write(CODE, code)
    m.mem_map(DATA - 4096, 8192)
    if target.big:
        m.reg_write(arm.UC_ARM_REG_CPSR, m.reg_read(arm.UC_ARM_REG_CPSR) | (1 << 9))
    m.reg_write(arm.UC_ARM_REG_C1_C0_2, m.reg_read(arm.UC_ARM_REG_C1_C0_2) | (15 << 20))
    m.reg_write(arm.UC_ARM_REG_FPEXC, 1 << 30)
    return m


def execute(m, target, begin, end, state):
    *regs, flags, memory = state.split()
    for r, v in zip(CORE, regs):
        m.reg_write(r, int(v, 16))
    lanes = [int(v, 16) for v in regs[15:]]
    for n in range(16):
        m.reg_write(arm.UC_ARM_REG_D0 + n, lanes[2 * n + 1] << 32 | lanes[2 * n])
    cpsr = m.reg_read(arm.UC_ARM_REG_CPSR) & ~(15 << 28)
    m.reg_write(arm.UC_ARM_REG_CPSR, cpsr | int(flags, 2) << 28)
    m.reg_write(arm.UC_ARM_REG_FPSCR, 0)
    m.mem_write(DATA, bytes.fromhex(memory))
    m.emu_start(begin | int(target.thumb), end, count=20000)
    pc = m.reg_read(arm.UC_ARM_REG_PC) & ~1
    if pc != end:
        raise RuntimeError(f"stopped at {pc - begin:+}")
    out = [f"{m.reg_read(r):08x}" for r in CORE]
    for n in range(16):
        v = m.reg_read(arm.UC_ARM_REG_D0 + n)
        out += [f"{v & 0xFFFFFFFF:08x}", f"{v >> 32:08x}"]
    out += [f"{m.reg_read(arm.UC_ARM_REG_CPSR) >> 28:04b}", bytes(m.mem_read(DATA, 64)).hex()]
    return out


def differences(want, got):
    for name, a, b in zip([*NAMES, "NZCV", "memory"], want.split(), got):
        if any(x != y and x != "?" for x, y in zip(a, b)):
            yield f"{name} is {b} instead of {a}"


def check(name, seed, count, work):
    base, _, thumb = name.partition("-thumb")
    target = arm_run.Target(name)
    wrapper = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
    tests = [line.split("|") for line in arm_run.sh(
        *wrapper, "lake", "env", "lean", "--run", ROOT / "tests/arm/Semantics.lean", name, seed, count,
        cwd=ROOT).decode().splitlines()]
    code, symbols, refused = assemble(target, [t[0] for t in tests], arm_run.library(target, work), work)
    m, bad, seen = machine(target, code), 0, set()
    for n, (text, before, after) in enumerate(tests):
        if n in refused:
            continue
        try:
            found = list(differences(after, execute(m, target, symbols[f"c{n}"], symbols[f"e{n}"], before)))
        except (uc.UcError, RuntimeError) as e:
            found, m = [str(e)], machine(target, code)
        words = text.split()
        seen.add(" ".join(words[:2]) if words[0] == "bl" else words[0])
        if found:
            bad += 1
            if bad <= 20:
                print(f"FAIL {name}: {text}: {', '.join(found)}\n  before {before}")
    print(f"{name}: {len(tests) - len(refused)} instructions with {len(seen)} mnemonics, {bad} wrong, "
          f"{len(refused)} refused by the assembler")
    return bad


def main(argv):
    count, seed = 20000, 1
    while argv and argv[0].startswith("-"):
        option, value, *argv = argv
        if option == "-n":
            count = int(value)
        elif option == "-seed":
            seed = int(value)
        else:
            sys.exit(__doc__)
    bad = 0
    with tempfile.TemporaryDirectory(prefix="arm-semantics.", dir=ROOT / ".lake") as work:
        for name in argv or TARGETS:
            bad += check(name, seed, count, Path(work))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
