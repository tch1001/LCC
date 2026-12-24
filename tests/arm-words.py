#!/usr/bin/env python3
"""Execute random A32 instruction words in Unicorn and compare with the machine.

usage: arm-words.py [-n COUNT] [-seed SEED] [TARGET ...]

tests/arm/Words.lean chooses words and states, and computes the next state with
`A32.advance`, the machine that the theorems about memory images and
executables are about. Here the same word runs in the emulator from the same
state, for one instruction. Whatever the machine defines must agree: the core
registers, the program counter, D0 to D15, both sets of flags and every byte of
memory. Where the machine has no step nothing is compared.
"""
import os
from pathlib import Path
import subprocess
import sys

import unicorn as uc
from unicorn import arm_const as arm

ROOT = Path(__file__).resolve().parent.parent
TARGETS = ["armv7a-eabihf", "armv7a-eabi", "armv6-eabi", "armv7r-eabihf"]
PAGE, CODE, DATA, SPAN = 0x10000, 0x10800, 0x20000000, 0x2000
CORE = [arm.UC_ARM_REG_R0 + n for n in range(13)] + [arm.UC_ARM_REG_SP, arm.UC_ARM_REG_LR]
NAMES = [f"r{n}" for n in range(13)] + ["sp", "lr", "pc"] + [f"d{n}" for n in range(16)] + ["NZCV", "fpscr NZCV"]


def pattern(start, size):
    return bytes((a * 167 + a // 256 * 13 + 89) % 256 for a in range(start, start + size))


PAGE_BYTES, DATA_BYTES = pattern(PAGE, 0x1000), pattern(DATA - SPAN, 2 * SPAN)


def machine():
    m = uc.Uc(uc.UC_ARCH_ARM, uc.UC_MODE_ARM)
    m.mem_map(PAGE, 0x1000)
    m.mem_map(DATA - SPAN, 2 * SPAN)
    m.reg_write(arm.UC_ARM_REG_C1_C0_2, m.reg_read(arm.UC_ARM_REG_C1_C0_2) | (15 << 20))
    m.reg_write(arm.UC_ARM_REG_FPEXC, 1 << 30)
    return m


def execute(m, word, state):
    *regs, flags, fflags = state.split()
    for r, v in zip(CORE, regs):
        m.reg_write(r, int(v, 16))
    for n in range(16):
        m.reg_write(arm.UC_ARM_REG_D0 + n, int(regs[16 + n], 16))
    cpsr = m.reg_read(arm.UC_ARM_REG_CPSR) & ~(15 << 28) & ~(1 << 5)
    m.reg_write(arm.UC_ARM_REG_CPSR, cpsr | int(flags, 2) << 28)
    m.reg_write(arm.UC_ARM_REG_FPSCR, int(fflags, 2) << 28)
    m.mem_write(PAGE, PAGE_BYTES)
    m.mem_write(DATA - SPAN, DATA_BYTES)
    m.mem_write(CODE, word.to_bytes(4, "little"))
    m.ctl_remove_cache(PAGE, PAGE + 0x1000)   # the emulator keeps translated code otherwise
    try:
        m.emu_start(CODE, 0, count=1)
    except uc.UcError as e:
        # After a jump out of the mapped memory the instruction is done, and the next one cannot be fetched.
        if e.errno != uc.UC_ERR_FETCH_UNMAPPED or PAGE <= m.reg_read(arm.UC_ARM_REG_PC) < PAGE + 0x1000:
            raise
    pc = m.reg_read(arm.UC_ARM_REG_PC)
    if m.reg_read(arm.UC_ARM_REG_CPSR) & (1 << 5):
        # A jump to an odd address enters Thumb state. The machine keeps the address, and has no step from there.
        pc |= 1
    out = [f"{m.reg_read(r):08x}" for r in CORE] + [f"{pc:08x}"]
    out += [f"{m.reg_read(arm.UC_ARM_REG_D0 + n):016x}" for n in range(16)]
    fpscr = m.reg_read(arm.UC_ARM_REG_FPSCR)
    out += [f"{m.reg_read(arm.UC_ARM_REG_CPSR) >> 28:04b}", f"{fpscr >> 28:04b}"]
    return out, bytes(m.mem_read(PAGE, 0x1000)), bytes(m.mem_read(DATA - SPAN, 2 * SPAN))


def differences(word, want, changes, got):
    out, page, data = got
    for name, a, b in zip(NAMES, want.split(), out):
        if name == "pc" and int(a, 16) % 4 == 2 and int(a, 16) == int(b, 16) + 2:
            continue    # a jump to such an address is unpredictable
        if a != b:
            yield f"{name} is {b} instead of {a}"
    expected_page, expected_data = bytearray(PAGE_BYTES), bytearray(DATA_BYTES)
    expected_page[CODE - PAGE:CODE - PAGE + 4] = word.to_bytes(4, "little")
    for item in filter(None, changes.split(",")):
        address, byte = (int(x, 16) for x in item.split(":"))
        if PAGE <= address < PAGE + 0x1000:
            expected_page[address - PAGE] = byte
        else:
            expected_data[address - DATA + SPAN] = byte
    for name, base, a, b in (("code page", PAGE, expected_page, page), ("data", DATA - SPAN, expected_data, data)):
        if a != b:
            where = next(n for n in range(len(a)) if a[n] != b[n])
            yield f"{name} differs at {base + where:#x}: {b[where]:02x} instead of {a[where]:02x}"


def kind(word):
    """A coarse class of the word, for the summary."""
    cls, op, bit4, bit7 = word >> 25 & 7, word >> 21 & 15, word >> 4 & 1, word >> 7 & 1
    if cls == 0 and bit4 and bit7:
        return "mul" if not word >> 5 & 3 else "half"
    return {0: "data", 1: "data imm", 2: "mem imm", 3: "media" if bit4 else "mem reg", 5: "branch", 6: "vfp mem", 7: "vfp"}[cls]


def check(name, seed, count):
    wrapper = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
    lines = subprocess.run([*wrapper, "lake", "env", "lean", "--run", ROOT / "tests/arm/Words.lean", name, str(seed), str(count)],
                           cwd=ROOT, check=True, capture_output=True, text=True).stdout.splitlines()
    m, bad, agree, undefined, faults, kinds = machine(), 0, 0, 0, 0, {}
    for line in lines:
        text, before, after, changes = line.split("|")
        word = int(text, 16)
        if after in ("none", "undecoded"):
            assert after == "none", line
            undefined += 1
            continue
        try:
            found = list(differences(word, after, changes, execute(m, word, before)))
        except (uc.UcError, RuntimeError) as e:
            # The machine has a step and the emulator has none, or the access leaves the mapped memory.
            store = bool(changes) or "WRITE" in str(e) or "READ" in str(e)
            found, m = ([] if isinstance(e, uc.UcError) and store and e.errno in (uc.UC_ERR_READ_UNMAPPED, uc.UC_ERR_WRITE_UNMAPPED) else [str(e)]), machine()
            if not found:
                faults += 1
                continue
        if found:
            bad += 1
            if bad <= 40:
                print(f"FAIL {name}: {word:08x}: {', '.join(found)}")
                if os.environ.get("VERBOSE"):
                    print(f"  before {before}\n  after  {after}")
        else:
            agree += 1
            kinds[kind(word)] = kinds.get(kind(word), 0) + 1
    print(f"{name}: {len(lines)} words, {agree} agree, {bad} differ, {undefined} without a step in the machine, "
          f"{faults} outside of the emulator's memory")
    print("  " + ", ".join(f"{k} {v}" for k, v in sorted(kinds.items())))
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
    return 1 if sum(check(name, seed, count) for name in argv or TARGETS) else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
