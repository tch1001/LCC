#!/usr/bin/env python3
"""Run executable files of `Executable.transf_c_executable` with too little
stack. `Executable.executable_overflow` says that such a process does what the
program does, or the beginning of it and then faults.

usage: aarch64-overflow.py WORK_DIR "BYTES ..." NAME=FILE.c ...

WORK_DIR is that of aarch64-elf.sh. NAME.margin has the bytes below the stack
that must not belong to the file. In the process nothing is mapped there, and
an address there is the only place where it may fault. A program with NAME.heap
may also fault at address 0, where `malloc` writes if it has no memory left:
see `Executable.executable_heap_overflow`.
"""
import importlib.util
import os
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("elf", here / "aarch64-elf.py")
elf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elf)


def main():
    work = Path(sys.argv[1])
    limit = int(os.environ.get("LIMIT", "300"))
    sizes = [int(n) for n in sys.argv[2].split()]
    if any(n % elf.PAGE for n in sizes):
        sys.exit("the sizes have to be multiples of a page")
    same, short, bad = 0, 0, 0
    for item in sys.argv[3:]:
        name = item.split("=", 1)[0]
        heap = (work / f"{name}.heap").exists()
        image = (work / f"{name}.elf").read_bytes()
        margin = int((work / f"{name}.margin").read_text())
        given = work / f"{name}.in"
        data = given.read_bytes() if given.exists() else b""
        try:
            faults = []
            large = elf.process(image, 64 << 20, data, limit, faults)
            for size in sizes:
                faults = []
                out, status = elf.process(image, size, data, limit, faults)
                if status is not None:
                    if (out, status) != large:
                        raise RuntimeError(f"another result with {size} bytes of stack")
                    same += 1
                else:
                    low = elf.TOP - size
                    if not large[0].startswith(out):
                        raise RuntimeError(f"another output before the fault with {size} bytes of stack")
                    if not low - margin <= faults[0] < low and not (heap and faults[0] == 0):
                        raise RuntimeError(f"fault at {faults[0]:#x} with {size} bytes of stack below {elf.TOP:#x}, margin {margin}")
                    short += 1
        except (RuntimeError, elf.UcError) as e:
            bad += 1
            print(f"{name}: {e}")
    print(f"with stacks of {', '.join(map(str, sizes))} bytes: {same} runs with the same result, "
          f"{short} with the beginning of the output and a fault, {bad} programs differ")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
