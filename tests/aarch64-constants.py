"""Assemble LCC integer constants with LLVM for Linux and Darwin and execute in Unicorn.

Run from the repo root after lake build LCC.AArch64.AsmgenOp.
Dependencies are Python 3, Unicorn 2 and llvm-mc.
"""
import random
import re
import subprocess

from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM
from unicorn.arm64_const import UC_ARM64_REG_X0, UC_ARM64_REG_X30, UC_ARM64_REG_PC


def logical_immediates(width):
    """Independent enumeration by run length, rotation and repetition."""
    result = set()
    period = 2
    while period <= width:
        mask = (1 << period) - 1
        repeat = ((1 << width) - 1) // mask
        for ones in range(1, period):
            run = (1 << ones) - 1
            for r in range(period):
                rotated = ((run >> r) | (run << (period - r))) & mask
                result.add(rotated * repeat)
        period *= 2
    return result


def cases():
    rand = random.Random(317)
    for width, count in [(32, 1302), (64, 5334)]:
        masks = logical_immediates(width)
        if len(masks) != count:
            raise ValueError("incomplete mask enumeration")
        mask = (1 << width) - 1
        values = masks | {0, mask, mask ^ 0x1234, 0xabcd0001, 0x1234000056780000 & mask}
        for _ in range(256):
            x = rand.getrandbits(width)
            values.update([x, x | 0xffff0000])
        for x in sorted(values):
            yield width, x, x in masks


def assemble(triple, text):
    result = subprocess.run(
        ["llvm-mc", "-triple=" + triple, "-show-encoding"],
        input=text, capture_output=True, text=True,
    )
    if result.returncode:
        raise RuntimeError(result.stderr[:2048])
    rows = re.findall(r"encoding: \[([^\]]+)\]", result.stdout)
    if len(rows) != len(text.splitlines()):
        raise ValueError("missing instruction encoding")
    return bytes(int(b, 16) for row in rows for b in row.split(","))


def main():
    inputs = list(cases())
    text = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/AArch64Const.lean"],
        input="".join(f"{w} {x}\n" for w, x, _ in inputs),
        stdout=subprocess.PIPE, check=True, text=True,
    ).stdout
    code = assemble("aarch64-linux-gnu", text)
    if assemble("arm64-apple-macos", text) != code:
        raise ValueError("target-dependent constant instructions")
    bodies = text.split("ret\n")
    if len(bodies) != len(inputs) + 1 or bodies[-1]:
        raise ValueError("unexpected number of functions")
    machine = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    pc = 0x10000
    machine.mem_map(pc, (len(code) + 4095) & ~4095)
    machine.mem_write(pc, code)
    for (width, value, logical), body in zip(inputs, bodies[:-1], strict=True):
        if logical != body.startswith("orr "):
            raise ValueError(f"incorrect mask classification for {width}:{value:#x}")
        n = len(body.splitlines())
        if not 1 <= n <= width // 16:
            raise ValueError(f"unexpected length for {width}:{value:#x}")
        stop = pc + 4 * (n + 1)
        machine.reg_write(UC_ARM64_REG_X0, 0xDEADBEEFCAFEBABE)
        machine.reg_write(UC_ARM64_REG_X30, stop)
        machine.emu_start(pc, stop, count=n + 1)
        actual = machine.reg_read(UC_ARM64_REG_X0)
        if machine.reg_read(UC_ARM64_REG_PC) != stop or actual != value:
            raise ValueError(f"{width}:{value:#x} gave {actual:#x}\n{body}")
        pc = stop
    print(f"{len(inputs)} integer constants passed on identical Linux and Darwin encodings")


if __name__ == "__main__":
    main()
