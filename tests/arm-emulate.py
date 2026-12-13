"""Run the generated ELF functions directly, without an OS or C runtime."""

import struct
import sys
from pathlib import Path

from elftools.elf.elffile import ELFFile
import unicorn as uc
from unicorn import arm_const as arm


def bits(fmt, number):
    return int.from_bytes(struct.pack("<" + fmt, number), "little")


def check(path):
    arch, model, mode, abi = path.stem.split("_")
    big = arch == "armeb"
    thumb = mode == "thumb"
    hard = abi == "hf"
    be8 = big and model != "armv6"
    machine = uc.Uc(uc.UC_ARCH_ARM, (uc.UC_MODE_THUMB if thumb else uc.UC_MODE_ARM)
                    | (uc.UC_MODE_ARMBE8 if be8 else uc.UC_MODE_BIG_ENDIAN if big else uc.UC_MODE_LITTLE_ENDIAN))
    with path.open("rb") as stream:
        elf = ELFFile(stream)
        assert elf.elfclass == 32 and elf["e_machine"] == "EM_ARM"
        assert elf.little_endian != big and (elf["e_entry"] & 1) == thumb
        assert elf["e_flags"] & 0x600 == (0x400 if hard else 0x200)
        assert bool(elf["e_flags"] & 0x800000) == be8
        syms = {s.name: s["st_value"] for s in elf.get_section_by_name(".symtab").iter_symbols()}
        machine.mem_map(0x10000, 0x40000)
        for segment in elf.iter_segments():
            if segment["p_type"] == "PT_LOAD":
                machine.mem_write(segment["p_vaddr"], segment.data())
    machine.mem_map(0x80000, 0x20000)
    end = 0x80000
    sp = 0xA0000
    dest, src = 0x81000, 0x82000
    get, put = machine.reg_read, machine.reg_write
    if big:
        put(arm.UC_ARM_REG_CPSR, get(arm.UC_ARM_REG_CPSR) | (1 << 9))
    # Enable coprocessors 10/11 and VFP in Unicorn's application CPU.
    put(arm.UC_ARM_REG_C1_C0_2, get(arm.UC_ARM_REG_C1_C0_2) | (15 << 20))
    put(arm.UC_ARM_REG_FPEXC, 1 << 30)
    r0, r1 = arm.UC_ARM_REG_R0, arm.UC_ARM_REG_R1
    d0, s1 = arm.UC_ARM_REG_D0, arm.UC_ARM_REG_S1

    def call(name, a=0, b=0):
        entry = syms[name]
        assert entry & 1 == thumb, name
        put(r0, a)
        put(r1, b)
        put(arm.UC_ARM_REG_SP, sp)
        put(arm.UC_ARM_REG_LR, end | int(thumb))
        machine.emu_start(entry, end, count=1024)
        assert get(arm.UC_ARM_REG_PC) == end and get(arm.UC_ARM_REG_SP) == sp, name
        return get(r0)

    assert call("main") == (0x12345678 * (0xFEDCBA98 + 1)) & 0xFFFFFFFF
    assert call("getword") == (0x9ABCDEF0 if big else 0x12345678)
    assert call("choose", 2) == 33
    assert call("choose", 3) == 44
    assert call("first_vararg", dest, 0x3D420B9A) == 0x3D420B9A
    machine.mem_write(src, bytes(range(64)))
    call("copybytes", dest, src)
    assert machine.mem_read(dest, 64) == bytes(range(64))

    def double_result():
        if hard:
            return get(d0)
        hi, lo = (get(r0), get(r1)) if big else (get(r1), get(r0))
        return hi << 32 | lo

    put(d0, 0)
    value = bits("f", 1.5)
    if hard:
        put(s1, value)
    call("mixed", 0, 0 if hard else value)
    assert double_result() == bits("d", 4.75), hex(double_result())
    payload = 0x7FF8000012345678
    first, second = payload >> 32, payload & 0xFFFFFFFF
    put(d0, payload if hard else 0)
    call("caller", first if big else second, second if big else first)
    assert double_result() == payload
    put(arm.UC_ARM_REG_R4, 0x815A3319)
    put(arm.UC_ARM_REG_D8, 0x40321234567890AB)
    assert call("spills", 37) == 42
    assert get(arm.UC_ARM_REG_R4) == 0x815A3319
    assert get(arm.UC_ARM_REG_D8) == 0x40321234567890AB


if __name__ == "__main__":
    files = sorted(Path(sys.argv[1]).glob("*.elf"))
    assert len(files) == 32, len(files)
    for path in files:
        try:
            check(path)
        except Exception as e:
            raise RuntimeError(f"ARM check failed for {path.name}") from e
    print("ARM passed 9 function calls on each of 32 linked targets")
