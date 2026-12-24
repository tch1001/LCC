#!/usr/bin/env python3
"""Run the executable files of `Executable.transf_c_executable` in Unicorn and
compare output and exit status with a native build of the same source.

usage: aarch64-elf.py WORK_DIR NAME=FILE.c ...

For each program WORK_DIR has NAME.elf, NAME.stack with the bytes of stack it
was compiled for, perhaps NAME.in with its input, and perhaps NAME.out and
NAME.status with the output and the exit status that are proved for the file.
The process is set up as Linux does it: segments with their permissions,
the stack pointer below the arguments. The other registers contain garbage,
which a program may not notice. Exactly the stated
amount of stack is there. The only system calls are write, read and
exit_group.

If there is a file NAME.heap, the program uses the `malloc` of
`Machine.HeapCode`. Such a process may also do the beginning of what the
program does and then write to address 0, when the arena is full.
"""
import os
from pathlib import Path
import struct
import subprocess
import sys

from unicorn import (UC_ARCH_ARM64, UC_HOOK_INTR, UC_HOOK_MEM_INVALID, UC_MODE_ARM, UC_PROT_EXEC, UC_PROT_READ, UC_PROT_WRITE, Uc, UcError)
from unicorn.arm64_const import (UC_ARM64_REG_CPACR_EL1, UC_ARM64_REG_PC, UC_ARM64_REG_SP, UC_ARM64_REG_X0,
                                 UC_ARM64_REG_X1, UC_ARM64_REG_X2, UC_ARM64_REG_X8, UC_ARM64_REG_X29, UC_ARM64_REG_X30)

PAGE = 4096
TOP = 0x7FF0000000


def process(image, stack, data, limit, faults=None):
    """Output and exit status of the static executable `image`. If the process
    uses memory without the right to do so, this is an error, or `faults` is a
    list and gets the address, and the status is None."""
    ident, kind, machine, _, entry, phoff, _, _, _, size, count = struct.unpack_from("<16sHHIQQQIHHH", image)
    if ident[:7] != b"\x7fELF\x02\x01\x01" or kind != 2 or machine != 183 or size != 56:
        raise RuntimeError("not an executable for AArch64")
    uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    uc.reg_write(UC_ARM64_REG_CPACR_EL1, 3 << 20)
    for k in range(count):
        kind, flags, offset, address, _, stored, total, _ = struct.unpack_from("<IIQQQQQQ", image, phoff + 56 * k)
        if kind != 1:
            continue
        low, high = address & -PAGE, (address + total + PAGE - 1) & -PAGE
        uc.mem_map(low, high - low, (UC_PROT_READ if flags & 4 else 0) | (UC_PROT_WRITE if flags & 2 else 0)
                   | (UC_PROT_EXEC if flags & 1 else 0))
        # Whole pages of the file are mapped; the rest of the last page is cleared.
        start = offset - (address - low)
        uc.mem_write(low, image[start:offset + stored])
    if stack % PAGE:
        stack += PAGE - stack % PAGE
    uc.mem_map(TOP - stack, stack + PAGE, UC_PROT_READ | UC_PROT_WRITE)
    uc.mem_write(TOP, struct.pack("<QQQQQ", 1, TOP + 0x800, 0, 0, 0))
    uc.reg_write(UC_ARM64_REG_SP, TOP)
    for k, r in enumerate([*range(UC_ARM64_REG_X0, UC_ARM64_REG_X0 + 29), UC_ARM64_REG_X29, UC_ARM64_REG_X30]):
        uc.reg_write(r, 0x5ED5C0DE00000001 + 0x1111 * k)
    out, state = bytearray(), {"status": None, "read": 0, "error": None}

    def service(uc, number, _):
        call, fd, address, n = (uc.reg_read(r) for r in (UC_ARM64_REG_X8, UC_ARM64_REG_X0, UC_ARM64_REG_X1, UC_ARM64_REG_X2))
        if number == 2 and call == 94:
            state["status"] = fd & 255
            uc.emu_stop()
        elif number == 2 and call == 64 and fd == 1:
            out.extend(uc.mem_read(address, n))
            uc.reg_write(UC_ARM64_REG_X0, n)
        elif number == 2 and call == 63 and fd == 0:
            piece = data[state["read"]:state["read"] + n]
            state["read"] += len(piece)
            uc.mem_write(address, piece)
            uc.reg_write(UC_ARM64_REG_X0, len(piece))
        else:
            state["error"] = f"exception {number}, system call {call}"
            uc.emu_stop()

    uc.hook_add(UC_HOOK_INTR, service)
    if faults is not None:
        uc.hook_add(UC_HOOK_MEM_INVALID, lambda uc, kind, address, size, value, _: faults.append(address) or False)
    try:
        uc.emu_start(entry, 0, timeout=limit * 1000000)
    except UcError:
        if not faults:
            raise
        return bytes(out), None
    if state["error"]:
        raise RuntimeError(state["error"])
    if state["status"] is None:
        raise RuntimeError(f"stopped at {uc.reg_read(UC_ARM64_REG_PC):#x}")
    return bytes(out), state["status"]


def reference(source, native, data, limit):
    """What the program does when a native compiler accepts it."""
    files = [source]
    if Path(source).is_dir():
        files = sorted(Path(source).glob("*.c"))
    first = Path(files[0]).read_text().split("\n", 1)[0]
    flags = first[len("// FLAGS:"):].split() if first.startswith("// FLAGS:") else []
    runtime = Path(os.environ["RUNTIME"])
    commands = [
            ("gcc", ["gcc", "-w", "-O1", "-ffp-contract=off", "-funsigned-char", "-fno-builtin",
                     *(f for f in flags if not f.startswith("-f"))]),
            ("CompCert", [os.environ["CCOMP"], "-stdlib", runtime, "-I", runtime / "include", *flags])]
    if os.environ.get("REFERENCE") == "CompCert":
        commands.reverse()
    for compiler, command in commands:
        r = subprocess.run([*command, "-o", native, *files, "-lm"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if r.returncode == 0:
            try:
                r = subprocess.run([native], input=data, stdout=subprocess.PIPE, timeout=limit)
            except subprocess.TimeoutExpired:
                continue
            return compiler, (r.stdout, r.returncode if r.returncode >= 0 else 128 - r.returncode)
    raise RuntimeError("no native compiler accepts it")


def main():
    work = Path(sys.argv[1])
    limit = int(os.environ.get("LIMIT", "300"))
    agree, full, bad = {"gcc": 0, "CompCert": 0}, [], 0
    for item in sys.argv[2:]:
        name, source = item.split("=", 1)
        given = work / f"{name}.in"
        data = given.read_bytes() if given.exists() else b""
        try:
            compiler, expected = reference(source, work / f"{name}.native", data, limit)
            faults = [] if (work / f"{name}.heap").exists() else None
            actual = process((work / f"{name}.elf").read_bytes(), int((work / f"{name}.stack").read_text()), data, limit, faults)
            if faults and faults[0] == 0 and actual[1] is None and expected[0].startswith(actual[0]):
                full.append(name)
                continue
            if actual != expected:
                n = next((k for k, (a, b) in enumerate(zip(*(x[0] for x in (expected, actual)))) if a != b), 0)
                raise RuntimeError(f"expected {expected[1]}, {expected[0][max(n - 40, 0):n + 80]!r}\n"
                                   f"     got {actual[1]}, {actual[0][max(n - 40, 0):n + 80]!r}")
            proved = work / f"{name}.status"
            if proved.exists() and actual != ((work / f"{name}.out").read_bytes(), int(proved.read_text())):
                raise RuntimeError("the theorem gives another result")
            agree[compiler] += 1
        except (RuntimeError, UcError, subprocess.SubprocessError) as e:
            bad += 1
            print(f"{name}: {e}")
    print(f"{agree['gcc']} executable files agree with gcc, {agree['CompCert']} with x86-64 CompCert, {bad} do not")
    if full:
        print(f"{len(full)} do the beginning of it, until malloc has no memory: {' '.join(full)}")
    return bad != 0


if __name__ == "__main__":
    sys.exit(main())
