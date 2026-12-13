"""Check Lean-produced PowerPC vectors with LLVM, Unicorn and QEMU."""
from functools import cache
import operator
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import unicorn
from unicorn import ppc_const as ppc


def execute(mode, model, image, regs_in, dirty_high=False):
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
        cpu.reg_write(r, value | (0xD234567800000000 if dirty_high else 0))
    cpu.emu_start(start, stop, count=len(image) // 4)
    if cpu.reg_read(ppc.UC_PPC_REG_PC) != stop:
        raise RuntimeError(f"mode {mode} model {model} did not return to LR, code={image.hex()}")
    return [cpu.reg_read(r) & 0xFFFFFFFF for r in reg_ids]


@cache
def assemble(assembly):
    result = subprocess.run(
        ["llvm-mc", "-triple=powerpc-unknown-linux-gnu", "-mcpu=e5500", "-show-encoding"],
        input=assembly, text=True, capture_output=True, check=True
    )
    return bytes(int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", result.stdout))


def check_long(arch, name, image, regs_in, want):
    op = name.rsplit(".", 1)[-1]
    operation, native, split = {
        "Oaddl": (operator.add, "add 4,4,6", "addc 4,4,6\nadde 3,3,5"),
        "Osubl": (operator.sub, "subfc 4,6,4", "subfc 4,6,4\nsubfe 3,5,3"),
        "Omull": (operator.mul, "mulld 4,4,6", "mulhwu 7,4,6\nmullw 5,4,5\n"
                  "mullw 3,3,6\nadd 7,7,5\nadd 3,7,3\nmullw 4,4,6"),
        "Oandl": (operator.and_, "and. 4,4,6", "and. 3,3,5\nand. 4,4,6"),
        "Oorl": (operator.or_, "or 4,4,6", "or 3,3,5\nor 4,4,6"),
        "Oxorl": (operator.xor, "xor 4,4,6", "xor 3,3,5\nxor 4,4,6"),
    }[op]
    x = (regs_in[3] << 32) | regs_in[4]
    y = (regs_in[5] << 32) | regs_in[6]
    if operation(x, y) % (1 << 64) != (want[3] << 32) | want[4]:
        raise RuntimeError(f"incorrect {op} result for {arch}")
    if arch == "ppc32":
        assembly = split
    else:
        assembly = f"rldimi 4,3,32,0\nrldimi 6,5,32,0\n{native}\nrldicl 3,4,32,32"
    if assemble(assembly + "\nblr\n") != image:
        raise RuntimeError(f"LLVM disagrees on {op} encoding for {arch}")


def load_word(register, value):
    hi = value >> 16
    if hi >= 32768:
        hi -= 65536
    return [f"lis {register},{hi}", f"ori {register},{register},{value & 65535}"]


def qemu_batch(arch, vectors):
    """Run the LLVM-checked instruction bytes in an uninstrumented leaf.

    The ELF harness supplies LR and exits via the Linux syscall ABI. ELF64 is
    used solely to request models with 64-bit instructions from qemu-ppc64.
    Parameters and results inside the tested leaves use the 32-bit EABI.
    """
    wide = arch != "ppc32"
    lines = [".abiversion 2"] if wide else []
    lines.extend([".text", ".globl _start", "_start:"])
    bodies = []
    for idx, (image, inputs, expected) in enumerate(vectors):
        for r in range(3, 8):
            lines.extend(load_word(r, inputs[r]))
            if wide:
                lines.extend(["li 8,-1", f"rldimi {r},8,32,0"])
        lines.extend([f"bl vector_{idx}", f"li 9,{idx + 1}"])
        for r in range(3, 8):
            lines.extend(load_word(0, expected[r]))
            lines.extend([f"cmpw {r},0", "bne fail"])
        bodies.extend([f"vector_{idx}:", ".byte " + ",".join(map(str, image))])
    lines.extend(["li 3,0", "b done", "fail:", "mr 3,9", "done:", "li 0,1", "sc"])
    qemu_run(arch, lines + bodies, vectors)


def qemu_run(arch, lines, vectors):
    wide = arch != "ppc32"
    source = "\n".join(lines) + "\n"
    triple = "powerpc64" if wide else "powerpc"
    machine = "elf64ppc" if wide else "elf32ppc"
    runner = ["qemu-ppc64", "-cpu", "970" if arch == "ppc64-970" else arch] if wide else ["qemu-ppc"]
    with tempfile.TemporaryDirectory(dir=".lake/build") as directory:
        obj = Path(directory) / "vectors.o"
        exe = Path(directory) / "vectors"
        subprocess.run(["llvm-mc", f"-triple={triple}-unknown-linux-gnu", "-filetype=obj",
                        "-o", obj], input=source, text=True, check=True)
        subprocess.run(["ld.lld", "-m", machine, "-e", "_start", obj, "-o", exe], check=True)
        result = subprocess.run(runner + [exe], timeout=15)
        if result.returncode:
            raise RuntimeError(f"QEMU {arch} failed at vector {result.returncode}")
    print(f"QEMU {arch} executed {len(vectors)} vectors")


def float_words(single, bits):
    if single:
        yield 0, bits
    else:
        yield 0, bits >> 32
        yield 4, bits & 0xffffffff


def qemu_float(arch, vectors):
    # Load the argument bit patterns via the Linux process stack. The leaf
    # sees only F1/F2 and LR. Check the raw result after stfs or stfd.
    lines = [".abiversion 2"] if arch != "ppc32" else []
    lines.extend([".text", ".globl _start", "_start:", "addi 1,1,-64"])
    bodies = []
    for idx, (image, name, x, y, want) in enumerate(vectors):
        single = name.endswith("s")
        precision = "s" if single else "d"
        for freg, bits in [(1, x), (2, y)]:
            for offset, word in float_words(single, bits):
                lines.extend(load_word(3, word))
                lines.append(f"stw 3,{offset}(1)")
            lines.append(f"lf{precision} {freg},0(1)")
        lines.extend([f"bl vector_{idx}", f"li 9,{idx + 1}", f"stf{precision} 1,0(1)"])
        for offset, word in float_words(single, want):
            lines.extend(load_word(3, word))
            lines.extend([f"lwz 4,{offset}(1)", "cmpw 3,4", "bne fail"])
        bodies.extend([f"vector_{idx}:", ".byte " + ",".join(map(str, image))])
    lines.extend(["li 3,0", "b done", "fail:", "mr 3,9", "done:", "li 0,1", "sc"])
    qemu_run(arch, lines + bodies, vectors)


def check_float():
    names = {"Oaddf": "fadd", "Osubf": "fsub", "Omulf": "fmul", "Odivf": "fdiv",
             "Oaddfs": "fadds", "Osubfs": "fsubs", "Omulfs": "fmuls", "Odivfs": "fdivs"}
    batches = {arch: [] for arch in ("ppc32", "ppc64-970", "e5500")}
    for line in sys.stdin:
        if not line.startswith("ppc-float "):
            continue
        _, arch, src, body, x, y, want = line.split()
        image = bytes(map(int, body.split(",")))
        name = names[src.rsplit(".", 1)[-1]]
        if image != assemble(f"{name} 1,1,2\nblr\n"):
            raise RuntimeError(f"LLVM disagrees on {name} encoding for {arch}")
        batches[arch].append((image, name, int(x), int(y), int(want)))
    for arch, batch in batches.items():
        if any(sum(vector[1] == name for vector in batch) != 15 for name in names.values()):
            raise RuntimeError(f"incomplete floating regression stream for {arch}")
        if "--qemu" in sys.argv:
            qemu_float(arch, batch)
    print("360 floating vectors matched LLVM encodings")


def qemu_load(arch, vectors):
    # Keep the whole displacement range mapped around a low 32-bit address.
    lines = [".abiversion 2"] if arch != "ppc32" else []
    lines.extend([".bss", ".balign 16", ".space 32768", "base:", ".space 32768",
                  ".text", ".globl _start", "_start:"])
    bodies = []
    for idx, (image, kind, d, word, want, store) in enumerate(vectors):
        lines.extend(["lis 3,base@ha", "addi 3,3,base@l"])
        aligned = d - d % 4
        lines.extend(load_word(4, 0x5a6b7c8d if store else word))
        lines.append(f"stw 4,{aligned}(3)")
        if store:
            lines.extend(load_word(4, word))
            lines.append("mr 5,3")
        lines.extend([f"bl vector_{idx}", f"li 9,{idx + 1}"])
        if store:
            lines.extend(load_word(4, word))
            lines.extend(["cmpw 3,4", "bne fail", f"lwz 3,{aligned}(5)"])
        lines.extend(load_word(4, want))
        lines.extend(["cmpw 3,4", "bne fail"])
        bodies.extend([f"vector_{idx}:", ".byte " + ",".join(map(str, image))])
    lines.extend(["li 3,0", "b done", "fail:", "mr 3,9", "done:", "li 0,1", "sc"])
    qemu_run(arch, lines + bodies, vectors)


def check_load():
    forms = {"s8": ("lbz", 1, True), "u8": ("lbz", 1, False),
             "s16": ("lha", 2, True), "u16": ("lhz", 2, False), "word": ("lwz", 4, False)}
    batches = {arch: [] for arch in ("ppc32", "ppc64-970", "e5500")}
    for line in sys.stdin:
        if not line.startswith(("ppc-load ", "ppc-store ")):
            continue
        tag, arch, src, body, d, word, want = line.split()
        store = tag == "ppc-store"
        d, word, want = map(int, (d, word, want))
        image = bytes(map(int, body.split(",")))
        kind = src.rsplit(".", 1)[-1]
        name, size, signed = forms[kind]
        if store:
            mnemonic = {1: "stb", 2: "sth", 4: "stw"}[size]
            assembly = f"{mnemonic} 4,{d}(3)\nmr 3,4\nblr\n"
            data = bytearray.fromhex("5a6b7c8d")
            data[d % 4:d % 4 + size] = word.to_bytes(4, "big")[-size:]
            result = int.from_bytes(data, "big")
        else:
            suffix = "extsb 3,3\n" if kind == "s8" else ""
            assembly = f"{name} 3,{d}(3)\n{suffix}blr\n"
            data = word.to_bytes(4, "big")[d % 4:d % 4 + size]
            result = int.from_bytes(data, "big", signed=signed) & 0xffffffff
        if image != assemble(assembly):
            raise RuntimeError(f"LLVM disagrees on {kind} {tag} for {arch}")
        if result != want:
            raise RuntimeError(f"incorrect {kind} {tag} at {d} for {arch}")
        batches[arch].append((image, kind, d, word, want, store))
    for arch, batch in batches.items():
        if any(sum(v[1] == kind and v[5] == store for v in batch) != 8
               for kind in forms for store in (False, True)):
            raise RuntimeError(f"incomplete memory regression stream for {arch}")
        if "--qemu" in sys.argv:
            qemu_load(arch, batch)
    print("120 loads and 120 stores matched LLVM and independent big-endian accesses")


def qemu_section(arch, image, offsets, typed):
    """Call each function by its Lean-computed byte offset."""
    lines = [".abiversion 2"] if arch != "ppc32" else []
    lines.extend([".data", ".balign 8", "first:", ".double 1.5", "second:", ".double 2.0",
                  "data:", ".long 0x89abcdef", ".text", ".globl _start", "_start:",
                  "addi 1,1,-64"])

    def call(index):
        lines.extend([f"bl packed+{offsets[index]}", f"li 9,{index + 1}"])

    def check_word(reg, bits):
        lines.extend(load_word(0, bits))
        lines.extend([f"cmpw {reg},0", "bne fail"])

    lines.extend(["li 3,7", "li 4,9"])
    call(0)
    check_word(3, 16)
    lines.extend(["li 3,1", "li 4,2", "li 5,3", "li 6,4"])
    call(1)
    check_word(3, 10)
    check_word(4, 8)
    if not typed:
        lines.extend(["li 3,1", "li 4,37", "li 5,12"])
        call(2)
        check_word(3, 37)
    load_pair = ["lis 3,first@ha", "lfd 1,first@l(3)", "lis 3,second@ha", "lfd 2,second@l(3)"]
    lines.extend(load_pair)
    call(2 if typed else 3)
    lines.extend(["stfd 1,0(1)", "lwz 3,0(1)", "lwz 4,4(1)"])
    check_word(3, 0x3fe80000)
    check_word(4, 0)
    if typed:
        lines.extend(load_pair)
        call(3)
        lines.extend(["stfs 1,0(1)", "lwz 3,0(1)"])
        check_word(3, 0x40400000)
    else:
        lines.extend(["lis 3,data@ha", "addi 3,3,data@l"])
        call(4)
        check_word(3, 0xffff89ab)
        lines.extend(["lis 3,data@ha", "addi 3,3,data@l", "mr 5,3"])
        lines.extend(load_word(4, 0x12345678))
        call(5)
        check_word(3, 0x12345678)
        lines.append("lwz 3,0(5)")
        check_word(3, 0x78abcdef)
    call(len(offsets) - 1)
    check_word(3, 42)
    lines.extend(["li 3,0", "b done", "fail:", "mr 3,9", "done:", "li 0,1", "sc",
                  "packed:", ".byte " + ",".join(map(str, image))])
    qemu_run(arch, lines, offsets)


def check_sections(lines, typed=False):
    pending = {"ppc32", "ppc64-970", "e5500"}
    count = 5 if typed else 7
    for line in lines:
        if not line.startswith("ppc-typed " if typed else "ppc-section "):
            continue
        _, arch, body, starts = line.split()
        pending.remove(arch)
        image = bytes(map(int, body.split(",")))
        offsets = list(map(int, starts.split(",")))
        if len(offsets) != count or offsets[0] != 0 or offsets != sorted(set(offsets)):
            raise RuntimeError(f"malformed symbol offsets for {arch}")
        for begin, end in zip(offsets, offsets[1:] + [len(image)], strict=True):
            if begin % 4 or end - begin < 4 or image[end - 4:end] != assemble("blr\n"):
                raise RuntimeError(f"invalid text range {begin}:{end} for {arch}")
        if "--qemu" in sys.argv:
            qemu_section(arch, image, offsets, typed)
    if pending:
        raise RuntimeError(f"missing text sections for {pending}")
    print(f"{3 * count} symbol ranges checked across three packed sections")


def check():
    cpus = [
        ("ppc32", unicorn.UC_MODE_PPC32, None),
        ("ppc64-970", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_970_V2_2),
        ("e5500", unicorn.UC_MODE_PPC64, ppc.UC_CPU_PPC64_E5500),
    ]
    vectors = 0
    batches = {arch: [] for arch, _, _ in cpus}
    select_vectors = 0
    long_vectors = 0
    long_runs = 0
    sections = []
    for line in sys.stdin:
        if line.startswith("ppc-typed "):
            sections.append(line)
            continue
        if line.startswith("ppc-check "):
            arch_filter = None
            _, name, body, init, expected = line.split()
            vectors += 1
        elif line.startswith("ppc-select "):
            _, arch_filter, name, body, init, expected = line.split()
            select_vectors += 1
        elif line.startswith("ppc-long "):
            _, arch_filter, name, body, init, expected = line.split()
            long_vectors += 1
        else:
            continue
        image = bytes(map(int, body.split(",")))
        regs_in = list(map(int, init.split(",")))
        want = list(map(int, expected.split(",")))
        if name == "select":
            assembly = ("cmpwi 3,0\nisel 3,5,4,2" if arch_filter == "e5500" else
                        "subfic 0,3,0\nand. 3,4,0\nandc 0,5,0\nor 3,3,0")
            if image != assemble(assembly + "\nblr\n"):
                raise RuntimeError(f"incorrect conditional move encoding for {arch_filter}")
            if want[3] != regs_in[4 if regs_in[3] else 5]:
                raise RuntimeError(f"incorrect conditional move result for {arch_filter}")
            batches[arch_filter].append((image, regs_in, want))
            continue
        if arch_filter is not None:
            check_long(arch_filter, name, image, regs_in, want)
            batches[arch_filter].append((image, regs_in, want))
            # Unicorn 2.1.2 raises UC_ERR_EXCEPTION at rldimi with its PPC64
            # CPU models. Keep those execution tests separately selectable.
            if arch_filter != "ppc32" and "--native-unicorn" not in sys.argv:
                continue
            long_runs += 1
        for arch, mode, model in cpus:
            if arch_filter and arch_filter != arch:
                continue
            dirty = arch_filter is not None and mode == unicorn.UC_MODE_PPC64
            try:
                got = execute(mode, model, image, regs_in, dirty)
            except unicorn.UcError as error:
                raise RuntimeError(f"{name} on {arch}, {image.hex()}") from error
            if got != want:
                raise RuntimeError(f"{name} on {arch} expected {want}, received {got}")
    check_sections(sections, typed=True)
    if select_vectors != 6:
        raise RuntimeError("incomplete conditional move regression stream")
    print("6 conditional move vectors matched LLVM and independent selection")
    if long_vectors != 126:
        raise RuntimeError(f"incomplete long regression stream ({long_vectors} vectors)")
    print(f"{long_vectors} EABI long vectors matched LLVM and independent arithmetic")
    print(f"{long_runs} long vectors executed in Unicorn ({long_vectors - long_runs} unexecuted)")
    if "--qemu" in sys.argv:
        for arch, batch in batches.items():
            qemu_batch(arch, batch)
    if vectors != 224:
        raise RuntimeError(f"incomplete regression stream ({vectors} vectors)")
    print(f"{vectors} vectors passed on PPC32, PPC64 970 and e5500 ({3 * vectors} runs)")


if __name__ == "__main__":
    if "--section" in sys.argv:
        check_sections(sys.stdin)
    elif "--load" in sys.argv:
        check_load()
    elif "--float" in sys.argv:
        check_float()
    else:
        check()
