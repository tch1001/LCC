#!/usr/bin/env python3
"""Compare the execution of single A64 instructions in Lean with Unicorn.

usage: aarch64-exec.py WORK_DIR [COUNT] [SEED]

The words come from the *.words files of aarch64-words.py in WORK_DIR and from
random changes to their operand fields. Registers hold random, extreme or
address-like values. An access outside the mapped window is not compared.
"""
import os
from pathlib import Path
import random
import resource
import subprocess
import sys

from unicorn import (Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_MEM_WRITE)
from unicorn.arm64_const import *

HERE = Path(__file__).resolve().parent
CODE, WINDOW, SIZE = 0x10000000, 0x20000000, 1 << 16
MASK = (1 << 64) - 1


def pattern(a):
    return (37 * a + 11 * (a // 256) + 5) & 255


def corpus(work):
    words = set()
    for f in work.glob("*.words"):
        for line in f.read_text().splitlines():
            words.update(int(w) for w in line.split(" ")[2:] if w != "-")
    return sorted(words)


def mutate(rng, w):
    for _ in range(rng.randrange(3)):
        lo, n = rng.choice([(0, 5), (5, 5), (10, 6), (16, 5), (10, 3), (13, 3), (12, 4), (15, 1), (31, 1), (29, 2),
                            (22, 2), (21, 1), (30, 1), (10, 12), (12, 9), (24, 1), (5, 16)])
        mask = (1 << n) - 1 << lo
        w = w & ~mask | rng.getrandbits(n) << lo
    return w


def value(rng):
    k = rng.randrange(8)
    if k < 3:
        return WINDOW + SIZE // 2 + rng.randrange(-1024, 1024)
    if k == 3:
        return rng.randrange(-70, 70) & MASK
    if k == 4:
        return rng.choice([1 << 31, 1 << 63, (1 << 31) - 1, (1 << 63) - 1, 0xFFFFFFFF, 1 << 32, MASK, 0,
                           0xFFFFFFFF80000000])
    if k == 5:
        return rng.getrandbits(32)
    if k == 6:
        return (WINDOW + SIZE // 2 + rng.randrange(-1024, 1024)) & ~15
    return rng.getrandbits(64)


def floating(rng):
    import struct
    k = rng.randrange(10)
    if k == 9:  # near the limits of the integer types
        x = rng.choice([1, -1]) * 2.0 ** rng.choice([0, 31, 32, 63, 64]) + rng.choice([0, 0.5, -0.5, -1, 1])
        return struct.unpack("<Q", struct.pack("<d", x) if rng.randrange(2) else struct.pack("<f", x) * 2)[0]
    if k < 3:
        return struct.unpack("<Q", struct.pack("<d", rng.choice([0.0, -0.0, 1.0, -1.5, 3.25, 1e300, 1e-310, 2.0 ** 53,
                                                                float("inf"), -float("inf"), rng.uniform(-9, 9)])))[0]
    if k < 6:
        return struct.unpack("<I", struct.pack("<f", rng.choice([0.0, -0.0, 1.0, -1.5, 3.25, 1e30, 1e-40, 2.0 ** 24,
                                                                float("inf"), -float("inf"), rng.uniform(-9, 9)])))[0]
    if k == 6:
        return rng.choice([0x7FF8000000000000, 0x7FF0000000000001, 0xFFF8000000000123, 0x7FC00000, 0x7F800001])
    return rng.getrandbits(64)


class Cpu:
    def __init__(self):
        self.uc = uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        uc.mem_map(CODE, 4096)
        uc.mem_map(WINDOW, SIZE)
        self.clean = bytes(pattern(WINDOW + i) for i in range(SIZE))
        uc.mem_write(WINDOW, self.clean)
        uc.reg_write(UC_ARM64_REG_CPACR_EL1, 3 << 20)
        self.writes = []
        uc.hook_add(UC_HOOK_MEM_WRITE, lambda uc, access, addr, size, value, data: self.writes.append((addr, size)))
        self.xs = [UC_ARM64_REG_X0 + i for i in range(29)] + [UC_ARM64_REG_X29, UC_ARM64_REG_X30]
        self.ds = [UC_ARM64_REG_D0 + i for i in range(32)]

    def run(self, word, sp, xs, ds, nzcv):
        """The next state, or None after a fault; and the addresses written."""
        uc, self.writes = self.uc, []
        uc.mem_write(CODE, word.to_bytes(4, "little"))
        uc.ctl_remove_cache(CODE, CODE + 4)
        uc.reg_write(UC_ARM64_REG_SP, sp)
        for r, v in zip(self.xs, xs):
            uc.reg_write(r, v)
        for r, v in zip(self.ds, ds):
            uc.reg_write(r, v)
        uc.reg_write(UC_ARM64_REG_NZCV, nzcv << 28)
        try:
            uc.emu_start(CODE, 0, count=1)
        except UcError as e:
            return None, str(e)
        addresses = sorted({a for a, _ in self.writes})
        state = [uc.reg_read(UC_ARM64_REG_PC), uc.reg_read(UC_ARM64_REG_SP)]
        state += [uc.reg_read(r) for r in self.xs] + [uc.reg_read(r) for r in self.ds]
        state += [uc.reg_read(UC_ARM64_REG_NZCV) >> 28]
        state += [int.from_bytes(uc.mem_read(a, 16), "little") for a in addresses]
        for a in addresses:
            uc.mem_write(a, self.clean[a - WINDOW:a - WINDOW + 16])
        return state, addresses


def main():
    work = Path(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    words, cpu = corpus(work), Cpu()
    cases, results, faults = [], [], {}
    for _ in range(count):
        word = mutate(rng, rng.choice(words))
        xs = [value(rng) for _ in range(31)]
        ds = [floating(rng) for _ in range(32)]
        sp = value(rng) & ~15 if rng.randrange(8) else value(rng)
        nzcv = rng.randrange(16)
        state, addresses = cpu.run(word, sp, xs, ds, nzcv)
        if state is None:
            addresses, results = [], results + [None]
        else:
            results.append(state)
        cases.append(" ".join(map(str, [word, CODE, sp, *xs, *ds, nzcv, *addresses])))
    (work / "exec.in").write_text("\n".join(cases) + "\n")
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    subprocess.run([*os.environ.get("LEAN_JOB", "").split(), "lake", "env", "lean", "--tstack=4000000", "--run",
                    "tests/AArch64Exec.lean", str(work / "exec.in"), str(work / "exec.out")],
                   cwd=HERE.parent, check=True)
    same = different = unknown = undefined = faulted = 0
    for case, mine, theirs in zip(cases, (work / "exec.out").read_text().splitlines(), results):
        word = int(case.split(" ")[0])
        if mine == "unknown":
            unknown += 1
        elif mine == "undefined":
            undefined += 1
            faults[word] = theirs is not None
        elif theirs is None:
            faulted += 1
        elif not mine[0].isdigit() or [int(v) for v in mine.split(" ")] != theirs:
            different += 1
            if different <= 20:
                got = [int(v) for v in mine.split(" ")] if mine[0].isdigit() else []
                names = ["pc", "sp"] + [f"x{i}" for i in range(31)] + [f"d{i}" for i in range(32)] + ["nzcv"]
                diff = [f"{names[i] if i < len(names) else 'memory'}: {a:#x}, Unicorn {b:#x}"
                        for i, (a, b) in enumerate(zip(got, theirs)) if a != b]
                print(f"{word:08x}: {'; '.join(diff) or mine}")
        else:
            same += 1
    print(f"{same} executions agree with Unicorn, {different} differ, {undefined} undefined here, "
          f"{faulted} faulted in Unicorn, {unknown} words not decoded")
    executed = sorted(w for w, ok in faults.items() if ok)
    if executed:
        print(f"{len(executed)} undefined here but executed by Unicorn: {' '.join(f'{w:08x}' for w in executed[:12])}")
    return different != 0


sys.exit(main())
