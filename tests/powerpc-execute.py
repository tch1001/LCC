"""Run the Lean-produced regression vectors on Unicorn's PowerPC emulators."""
import sys

import unicorn
from unicorn import ppc_const as ppc


def execute(mode, model, image, regs_in):
    cpu = unicorn.Uc(unicorn.UC_ARCH_PPC, mode | unicorn.UC_MODE_BIG_ENDIAN)
    if model is not None:
        cpu.ctl_set_cpu_model(model)
    start = 0x10000
    stop = 0x10FF0
    cpu.mem_map(start, 0x1000)
    cpu.mem_write(start, image)
    cpu.reg_write(ppc.UC_PPC_REG_LR, stop)
    reg_ids = [getattr(ppc, f"UC_PPC_REG_{i}") for i in range(32)]
    for r, value in zip(reg_ids, regs_in, strict=True):
        cpu.reg_write(r, value)
    cpu.emu_start(start, stop, count=len(image) // 4)
    if cpu.reg_read(ppc.UC_PPC_REG_PC) != stop:
        raise RuntimeError(f"mode {mode} model {model}, pc={cpu.reg_read(ppc.UC_PPC_REG_PC):x}, lr={cpu.reg_read(ppc.UC_PPC_REG_LR):x}, code={image.hex()}")
    return [cpu.reg_read(r) & 0xFFFFFFFF for r in reg_ids]


def check():
    cpus = [
        ("ppc32", unicorn.UC_MODE_PPC32, None),
        ("ppc64-970", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_970_V2_2),
        ("e5500", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_E5500),
    ]
    vectors = 0
    for line in sys.stdin:
        if not line.startswith("ppc-check "):
            continue
        _, name, body, init, expected = line.split()
        image = bytes(map(int, body.split(",")))
        regs_in = list(map(int, init.split(",")))
        want = list(map(int, expected.split(",")))
        for arch, mode, model in cpus:
            got = execute(mode, model, image, regs_in)
            if got != want:
                raise RuntimeError(f"{name} on {arch} expected {want}, received {got}")
        vectors += 1
    if vectors != 224:
        raise RuntimeError(f"incomplete regression stream ({vectors} vectors)")
    print(f"{vectors} vectors passed on PPC32, PPC64 970 and e5500 ({3 * vectors} runs)")


if __name__ == "__main__":
    check()
