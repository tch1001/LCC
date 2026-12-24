#!/usr/bin/env python3
"""Run memory images of the verified loader in Unicorn, and compare them with
a reference build.

usage: aarch64-image.py linux|macos WORK_DIR NAME=FILE.c ...

WORK_DIR/NAME.mem and NAME.mem.bin are the first state and the memory that
`Machine.load` computes. They are used as they are: no assembler or linker
sees the program. Library functions are those of tests/aarch64-run.py; a jump
to them is written at each address that the loader gave to a library function.
The program returns to address 0, as the machine model says.
"""
import importlib.util
import os
from pathlib import Path
import struct
import sys

from unicorn import UcError
from unicorn.arm64_const import UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X30

sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("run", Path(__file__).resolve().parent / "aarch64-run.py")
run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run)
LIBRARY_BASE = 0x40000000


class Image(run.Machine):
    """A state of the loader next to a linked library."""

    def __init__(self, system, library, state):
        super().__init__(system, library)
        lines = [line.split() for line in state.read_text().splitlines()]
        first = {line[0]: int(line[1]) for line in lines if line[0] != "call"}
        base, self.entry, self.sp = first["at"], first["pc"], first["sp"]
        low, high = base & ~4095, (self.sp + 4095) & ~4095
        self.uc.mem_map(low, high - low)
        self.uc.mem_map(0, 4096)
        self.uc.mem_write(base, state.with_name(state.name + ".bin").read_bytes())
        for _, address, name in (line for line in lines if line[0] == "call"):
            # ldr x16, .+8; br x16; .quad TARGET. Every program declares all builtins; what
            # the library lacks stays a word of zeros, which is not an instruction.
            if name in self.symbols:
                self.uc.mem_write(int(address), struct.pack("<IIQ", 0x58000050, 0xD61F0200, self.symbols[name]))

    def run(self, limit):
        self.error = None
        self.uc.reg_write(UC_ARM64_REG_SP, self.sp)
        self.uc.reg_write(UC_ARM64_REG_X30, 0)
        saved = {n: 0x1111 * n for n in range(19, 29)}
        for n, v in saved.items():
            self.uc.reg_write(UC_ARM64_REG_X0 + n, v)
        self.uc.emu_start(self.entry, 0, timeout=limit * 1000000)
        if self.error:
            raise self.error
        if self.status is None:
            if self.uc.reg_read(UC_ARM64_REG_PC) != 0:
                raise RuntimeError("time limit")
            if self.uc.reg_read(UC_ARM64_REG_SP) != self.sp:
                raise RuntimeError("stack pointer not restored")
            for n, v in saved.items():
                if self.reg(n) != v:
                    raise RuntimeError(f"x{n} not preserved")
            self.status = self.reg(0) & 255
        return b"".join(self.out), self.status


def library(system, work, base):
    """The library linked alone; `main` is only there for the linker."""
    libs, image = run.library(system, work), work / f"library-{system}.image"
    main = work / f"library-main-{system}.o"
    run.sh("clang", f"--target={run.TARGET[system]}", "-x", "c", "-c", "-o", main, "-", input=b"int main(void){return 0;}")
    run.link(system, work, [main, *libs], image, ("--image-base=" if system == "linux" else "-image_base=") + hex(base))
    return image


def main():
    system, work = sys.argv[1], Path(sys.argv[2])
    limit = int(os.environ.get("LIMIT", "60"))
    lib = library(system, work, LIBRARY_BASE)
    references = run.library("linux", work)
    agree = bad = 0
    for item in sys.argv[3:]:
        name, source = item.split("=", 1)
        try:
            _, expected = run.reference(Path(source), work / name, system, references, limit)
            actual = Image(system, lib, work / (name + ".mem")).run(limit)
            if actual != expected:
                raise RuntimeError(f"expected {expected[1]}, {expected[0][-200:]!r}\n"
                                   f"     got {actual[1]}, {actual[0][-200:]!r}")
            agree += 1
        except (RuntimeError, UcError) as e:
            bad += 1
            print(f"{name}: {e}")
    print(f"{system}: {agree} memory images agree with the reference, {bad} do not")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
