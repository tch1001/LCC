#!/usr/bin/env python3
"""Compare the verified AArch64 encoder with LLVM's assembler and linker.

usage: aarch64-words.py linux|macos WORK_DIR NAME ...

WORK_DIR/NAME.lean.s, written by aarch64-compare.sh, is assembled by clang and
linked by lld. The addresses that the linker chose are given to the Lean encoder,
which starts from WORK_DIR/NAME.dump; its words must be the ones in the image.
"""
import importlib.util
import os
from pathlib import Path
import re
import resource
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("aarch64_run", HERE / "aarch64-run.py")
run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run)

CONSTANT = re.compile(r"^(\.?L\d+):\t\.long\t(0x[0-9a-f]+)(?:, (0x[0-9a-f]+))?$", re.M)


def unrelax(base, words):
    """Undo one linker optimization: NOP and ADR in place of ADRP and ADD for a near address."""
    words = list(words)
    for i in range(len(words) - 1):
        adr = words[i + 1]
        if words[i] == 0xD503201F and adr & 0x9F000000 == 0x10000000:
            offset = (adr >> 5 & 0x7FFFF) << 2 | adr >> 29 & 3
            pc, rd = base + 4 * i, adr & 31
            target = pc + 4 + offset - (offset >> 20 << 21)
            pages = (target >> 12) - (pc >> 12)
            words[i] = 0x90000000 | (pages & 3) << 29 | (pages >> 2 & 0x7FFFF) << 5 | rd
            words[i + 1] = 0x91000000 | (target & 0xFFF) << 10 | rd << 5 | rd
    return words


def main():
    system, work, names = sys.argv[1], Path(sys.argv[2]), sys.argv[3:]
    libs = [work / f"libc-{system}.o", work / f"vararg-{system}.o"]
    args, images = [], {}
    for name in names:
        text = (work / f"{name}.lean.s").read_text()
        constants = {}
        for label, low, high in CONSTANT.findall(text):
            constants[label] = ("double", int(low, 16) | int(high, 16) << 32) if high else ("single", int(low, 16))
        # Local labels do not reach the symbol table.
        text = re.sub(r"(?<!\w)\.?L\d+\b", lambda m: "constant_" + m[0].strip(".") if m[0] in constants else m[0], text)
        base = work / name
        base.with_suffix(".words.s").write_text(text)
        obj, image = base.with_suffix(".words.o"), base.with_suffix(".words.image")
        run.sh("clang", f"--target={run.TARGET[system]}", "-c", "-o", obj, base.with_suffix(".words.s"))
        run.link(system, work, [obj, *libs], image)
        images[name] = list(run.segments(system, image.read_bytes()))
        symbols = {}
        for line in run.sh("llvm-nm", "--no-sort", "--defined-only", image).decode().splitlines():
            address, _, symbol = line.split()
            symbols.setdefault(symbol, int(address, 16))  # the program comes before the library
        lines = [f"symbol {symbol} {address}" for symbol, address in symbols.items()]
        for label, (kind, bits) in constants.items():
            lines.append(f"{kind} {bits} {symbols['constant_' + label.strip('.')]}")
        addresses, words = base.with_suffix(".addresses"), base.with_suffix(".words")
        addresses.write_text("\n".join(lines) + "\n")
        words.unlink(missing_ok=True)
        args += [base.with_suffix(".dump"), addresses, words]
    command = [*os.environ.get("LEAN_JOB", "").split(), "lake", "env", "lean", "--tstack=4000000", "--run",
               "tests/AArch64Compare.lean", "words", system, *map(str, args)]
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    subprocess.run(command, cwd=HERE.parent, check=False)
    same = different = missing = failed = 0
    for name in names:
        try:
            lines = (work / f"{name}.words").read_text().splitlines()
        except FileNotFoundError:
            failed += 1
            continue
        for line in lines:
            symbol, base, *mine = line.split(" ")
            base = int(base)
            data = next(d[base - a:] for a, _, d in images[name] if a <= base < a + len(d))
            linked = unrelax(base, struct.unpack_from(f"<{len(mine)}I", data))
            for i, (word, theirs) in enumerate(zip(mine, linked)):
                if word == "-":
                    missing += 1
                elif int(word) == theirs:
                    same += 1
                else:
                    different += 1
                    if different <= 40:
                        print(f"{name}: {symbol}+{4 * i:#x}: {int(word):08x}, linked image has {theirs:08x}")
    print(f"{system}: {same} words agree with LLVM, {different} differ, {missing} have no encoding, "
          f"{failed} programs failed")
    return different + failed != 0


sys.exit(main())
