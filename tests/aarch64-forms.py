#!/usr/bin/env python3
"""Check the A64 instruction model form by form against independent tools.

usage: aarch64-forms.py WORK_DIR [COUNT] [SEED] [STATES]

tests/AArch64Forms.lean writes COUNT instructions for every form of
`Machine.Inst` (a constructor with a choice of its operations and flags). For
each of them:

* this script writes the instruction as assembly text, from its own reading of
  the Arm reference manual, and GNU as with ld and LLVM's assembler with lld
  must produce the word of the Lean encoder;
* GNU objdump, llvm-objdump and Capstone say whether the word is an
  instruction at all, which must agree with `exec` being defined;
* Unicorn executes the word from STATES random states, and the registers,
  flags and memory afterwards must be those of `exec`.

Unicorn is QEMU's translator. It does not check that SP is 16-aligned at an
access, and it executes some encodings that the manual calls unpredictable;
`exec` is undefined there, and such cases are counted apart, with the reason.

The GNU tools are looked for in $AARCH64_BINUTILS or .lake/tools (see
tests/aarch64-tools.sh); without them only LLVM is used.
"""
import collections
import os
from pathlib import Path
import random
import re
import resource
import struct
import subprocess
import sys

import capstone
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_MEM_WRITE
from unicorn import unicorn_const as uc_const
from unicorn.arm64_const import *

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
GNU = Path(os.environ.get("AARCH64_BINUTILS", ROOT / ".lake/tools/x/binutils-aarch64-linux-gnu/usr"))
CODE, WINDOW, SIZE = 0x10000000, 0x20000000, 1 << 17
MIDDLE = WINDOW + SIZE // 4
BASE = 1 << 38
MASK = (1 << 64) - 1

FIELDS = {
    "adr": "page imm d", "addImm": "sf sub flags shift imm n d", "logicImm": "sf op N immr imms n d",
    "moveWide": "sf op hw imm d", "bitfield": "sf op N immr imms n d", "branchCond": "cond imm",
    "branch": "link imm", "compareBranch": "sf nonzero imm t", "testBranch": "nonzero bit imm t",
    "jump": "op n", "nop": "", "pair": "idx load imm t2 n t", "memImm": "a imm n t", "memIdx": "a idx imm n t",
    "memReg": "a m ext scaled n t", "logicReg": "sf op shift invert m amount n d",
    "addReg": "sf sub flags shift m amount n d", "addExt": "sf sub flags m ext amount n d",
    "select": "sf inc m cond n d", "alu2": "sf op m n d", "alu1": "sf op n d", "mul": "op m a n d",
    "float1": "op n d", "float2": "dbl op m n d", "float3": "dbl negate sub m a n d", "floatCmp": "dbl m n",
    "floatCmpZero": "dbl n", "floatImm": "dbl imm d", "floatSelect": "dbl m cond n d",
    "floatOfInt": "sf dbl unsigned n d", "intOfFloat": "sf dbl unsigned n d", "floatOfBits": "dbl n d",
    "bitsOfFloat": "dbl n d"}
# Fields that choose the operation, although they are numbers.
CHOICE = {"branchCond": ["cond"], "memReg": ["ext"], "logicReg": ["shift"], "addReg": ["shift"], "addExt": ["ext"],
          "select": ["cond"], "floatSelect": ["cond"]}
MEMORY = {"pair", "memImm", "memIdx", "memReg"}
CONDS = "eq ne cs cc mi pl vs vc hi ls ge lt gt le al nv".split()
# mnemonic, register letter, log2 of the size
ACCESS = {"strb": ("strb", "w", 0), "ldrb": ("ldrb", "w", 0), "ldrsbx": ("ldrsb", "x", 0), "ldrsbw": ("ldrsb", "w", 0),
          "strh": ("strh", "w", 1), "ldrh": ("ldrh", "w", 1), "ldrshx": ("ldrsh", "x", 1), "ldrshw": ("ldrsh", "w", 1),
          "strw": ("str", "w", 2), "ldrw": ("ldr", "w", 2), "ldrsw": ("ldrsw", "x", 2),
          "strx": ("str", "x", 3), "ldrx": ("ldr", "x", 3),
          "strs": ("str", "s", 2), "ldrs": ("ldr", "s", 2), "strd": ("str", "d", 3), "ldrd": ("ldr", "d", 3)}
UNSCALED = {"str": "stur", "ldr": "ldur", "strb": "sturb", "ldrb": "ldurb", "ldrsb": "ldursb", "strh": "sturh",
            "ldrh": "ldurh", "ldrsh": "ldursh", "ldrsw": "ldursw"}


# ---------------------------------------------------------------------------
# Reading what Lean printed

def parse(text):
    """`Inst.pair (Index.off) false 0x5c#7 ...` as a constructor name and its fields."""
    tokens = re.findall(r"\(|\)|[^\s()]+", text)

    def atom(tok):
        if tok in ("true", "false"):
            return tok == "true"
        if "#" in tok:
            return int(tok.split("#")[0], 0)
        return tok.rsplit(".", 1)[-1]

    def term(i):
        if tokens[i] == "(":
            items, i = [], i + 1
            while tokens[i] != ")":
                item, i = term(i)
                items.append(item)
            return (items[0] if len(items) == 1 else tuple(items)), i + 1
        return atom(tokens[i]), i + 1

    items, i = [], 0
    while i < len(tokens):
        item, i = term(i)
        items.append(item)
    name = items[0]
    names = FIELDS[name].split()
    assert len(names) == len(items) - 1, text
    return name, dict(zip(names, items[1:]))


def form(name, f):
    parts = [name]
    for k, v in f.items():
        if isinstance(v, bool):
            parts.append(f"{k}={int(v)}")
        elif isinstance(v, str):
            parts.append(v)
        elif isinstance(v, tuple):
            parts.append("-".join(str(int(x)) if isinstance(x, bool) else x for x in v))
        elif k in CHOICE.get(name, ()):
            parts.append(f"{k}={v}")
    return " ".join(parts)


# ---------------------------------------------------------------------------
# Assembly text, from the reference manual

def signed(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v


def ror(v, r, size):
    r %= size
    return (v >> r | v << (size - r)) & ((1 << size) - 1)


def bit_mask(sf, N, immr, imms):
    """DecodeBitMasks(), or None for a reserved value."""
    if not sf and N:
        return None
    v = N << 6 | (~imms & 63)
    length = v.bit_length() - 1
    if length < 1:
        return None
    size = 1 << length
    s, r = imms & (size - 1), immr & (size - 1)
    if s == size - 1:
        return None
    element = ror((1 << (s + 1)) - 1, r, size)
    width = 64 if sf else 32
    out = 0
    for k in range(0, width, size):
        out |= element << k
    return out, immr == r


def expand_imm(dbl, imm):
    """VFPExpandImm() as a number."""
    sign, b, rest = imm >> 7, imm >> 6 & 1, imm & 63
    if dbl:
        bits = sign << 63 | (b ^ 1) << 62 | (0xFF if b else 0) << 54 | rest << 48
        return struct.unpack("<d", struct.pack("<Q", bits))[0]
    bits = sign << 31 | (b ^ 1) << 30 | (0x1F if b else 0) << 25 | rest << 19
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def render(name, f, index):
    """(text or None, status, symbol definitions). The status is `ok`, or says
    why no text has this word: `reserved` (undefined in the manual),
    `unpredictable`, or `other encoding` (an assembler writes the same
    instruction with other bits)."""
    sf = f.get("sf", True)

    def zr(r, wide=sf):
        return ("x" if wide else "w") + ("zr" if r == 31 else str(r))

    def sp(r, wide=sf):
        return ("sp" if wide else "wsp") if r == 31 else ("x" if wide else "w") + str(r)

    def fr(r, dbl):
        return ("d" if dbl else "s") + str(r)

    symbol = f"t{index}"
    pc = BASE + 4 * index
    if name == "adr":
        if f["page"]:
            target = (pc & ~0xFFF) + (signed(f["imm"], 21) << 12) + 0x123
            return f"adrp {zr(f['d'], True)}, {symbol}", "ok", [(symbol, target)]
        return f"adr {zr(f['d'], True)}, {symbol}", "ok", [(symbol, pc + signed(f["imm"], 21))]
    if name == "addImm":
        op = ("sub" if f["sub"] else "add") + ("s" if f["flags"] else "")
        d = zr(f["d"]) if f["flags"] else sp(f["d"])
        return f"{op} {d}, {sp(f['n'])}, #{f['imm']}" + (", lsl #12" if f["shift"] else ""), "ok", []
    if name == "logicImm":
        m = bit_mask(sf, f["N"], f["immr"], f["imms"])
        if m is None:
            return None, "reserved: no such mask", []
        op = {"and": "and", "orr": "orr", "eor": "eor", "ands": "ands"}[f["op"]]
        d = zr(f["d"]) if f["op"] == "ands" else sp(f["d"])
        return f"{op} {d}, {zr(f['n'])}, #{m[0]:#x}", "ok" if m[1] else "other encoding: rotation above the element", []
    if name == "moveWide":
        if not sf and f["hw"] >= 2:
            return None, "reserved: shift beyond 32 bits", []
        return f"{f['op']} {zr(f['d'])}, #{f['imm']:#x}, lsl #{16 * f['hw']}", "ok", []
    if name == "bitfield":
        if (sf and not f["N"]) or (not sf and (f["N"] or f["immr"] >= 32 or f["imms"] >= 32)):
            return None, "reserved: bit numbers beyond the size", []
        return f"{f['op']} {zr(f['d'])}, {zr(f['n'])}, #{f['immr']}, #{f['imms']}", "ok", []
    if name == "branchCond":
        return f"b.{CONDS[f['cond']]} {symbol}", "ok", [(symbol, pc + 4 * signed(f["imm"], 19))]
    if name == "branch":
        return f"{'bl' if f['link'] else 'b'} {symbol}", "ok", [(symbol, pc + 4 * signed(f["imm"], 26))]
    if name == "compareBranch":
        return (f"{'cbnz' if f['nonzero'] else 'cbz'} {zr(f['t'])}, {symbol}", "ok",
                [(symbol, pc + 4 * signed(f["imm"], 19))])
    if name == "testBranch":
        return (f"{'tbnz' if f['nonzero'] else 'tbz'} {zr(f['t'], f['bit'] >= 32)}, #{f['bit']}, {symbol}", "ok",
                [(symbol, pc + 4 * signed(f["imm"], 14))])
    if name == "jump":
        return f"{f['op']} {zr(f['n'], True)}", "ok", []
    if name == "nop":
        return "nop", "ok", []
    if name == "pair":
        op = "ldp" if f["load"] else "stp"
        offset = 8 * signed(f["imm"], 7)
        base = sp(f["n"], True)
        address = {"off": f"[{base}, #{offset}]", "post": f"[{base}], #{offset}", "pre": f"[{base}, #{offset}]!"}[f["idx"]]
        text = f"{op} {zr(f['t'], True)}, {zr(f['t2'], True)}, {address}"
        if f["load"] and f["t"] == f["t2"]:
            return text, "unpredictable: one register loaded twice", []
        if f["idx"] != "off" and f["n"] != 31 and f["n"] in (f["t"], f["t2"]):
            return text, "unpredictable: base register transferred and updated", []
        return text, "ok", []
    if name in ("memImm", "memIdx", "memReg"):
        op, letter, scale = ACCESS[f["a"]]
        vector = letter in "sd"
        t = (letter + str(f["t"])) if vector else zr(f["t"], letter == "x")
        base = sp(f["n"], True)
        if name == "memImm":
            return f"{op} {t}, [{base}, #{f['imm'] << scale}]", "ok", []
        if name == "memIdx":
            offset = signed(f["imm"], 9)
            if f["idx"] == "off":
                text = f"{UNSCALED[op]} {t}, [{base}, #{offset}]"
            elif f["idx"] == "post":
                text = f"{op} {t}, [{base}], #{offset}"
            else:
                text = f"{op} {t}, [{base}, #{offset}]!"
            if f["idx"] != "off" and not vector and f["n"] != 31 and f["n"] == f["t"]:
                return text, "unpredictable: base register transferred and updated", []
            return text, "ok", []
        if not f["ext"] & 2:
            return None, "reserved: no such extension of the index", []
        extend = {2: "uxtw", 3: "lsl", 6: "sxtw", 7: "sxtx"}[f["ext"]]
        m = zr(f["m"], bool(f["ext"] & 1))
        if f["scaled"]:
            index_text = f"{m}, {extend} #{scale}"
        else:
            index_text = m if extend == "lsl" else f"{m}, {extend}"
        return f"{op} {t}, [{base}, {index_text}]", "ok", []
    shift_names = ["lsl", "lsr", "asr", "ror"]
    if name == "logicReg":
        if not sf and f["amount"] >= 32:
            return None, "reserved: shift beyond 32 bits", []
        op = {("and", False): "and", ("and", True): "bic", ("orr", False): "orr", ("orr", True): "orn",
              ("eor", False): "eor", ("eor", True): "eon", ("ands", False): "ands", ("ands", True): "bics"}[
                  (f["op"], f["invert"])]
        return (f"{op} {zr(f['d'])}, {zr(f['n'])}, {zr(f['m'])}, {shift_names[f['shift']]} #{f['amount']}", "ok", [])
    if name == "addReg":
        if f["shift"] == 3:
            return None, "reserved: no rotation in sums", []
        if not sf and f["amount"] >= 32:
            return None, "reserved: shift beyond 32 bits", []
        op = ("sub" if f["sub"] else "add") + ("s" if f["flags"] else "")
        return (f"{op} {zr(f['d'])}, {zr(f['n'])}, {zr(f['m'])}, {shift_names[f['shift']]} #{f['amount']}", "ok", [])
    if name == "addExt":
        if f["amount"] > 4:
            return None, "reserved: shift above 4", []
        op = ("sub" if f["sub"] else "add") + ("s" if f["flags"] else "")
        d = zr(f["d"]) if f["flags"] else sp(f["d"])
        extend = ["uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx"][f["ext"]]
        m = zr(f["m"], sf and f["ext"] & 3 == 3)
        return f"{op} {d}, {sp(f['n'])}, {m}, {extend} #{f['amount']}", "ok", []
    if name == "select":
        op = "csinc" if f["inc"] else "csel"
        return f"{op} {zr(f['d'])}, {zr(f['n'])}, {zr(f['m'])}, {CONDS[f['cond']]}", "ok", []
    if name == "alu2":
        return f"{f['op']} {zr(f['d'])}, {zr(f['n'])}, {zr(f['m'])}", "ok", []
    if name == "alu1":
        return f"{f['op']} {zr(f['d'])}, {zr(f['n'])}", "ok", []
    if name == "mul":
        op = f["op"]
        if isinstance(op, tuple):
            wide = op[1]
            return (f"{op[0]} {zr(f['d'], wide)}, {zr(f['n'], wide)}, {zr(f['m'], wide)}, {zr(f['a'], wide)}", "ok", [])
        text = f"{op} {zr(f['d'], True)}, {zr(f['n'], True)}, {zr(f['m'], True)}"
        return text, "ok" if f["a"] == 31 else "unpredictable: bits that should be one", []
    if name == "float1":
        op = f["op"]
        if op == "toSingle":
            return f"fcvt s{f['d']}, d{f['n']}", "ok", []
        if op == "toDouble":
            return f"fcvt d{f['d']}, s{f['n']}", "ok", []
        mnemonic = {"mov": "fmov", "abs": "fabs", "neg": "fneg", "sqrt": "fsqrt"}[op[0]]
        return f"{mnemonic} {fr(f['d'], op[1])}, {fr(f['n'], op[1])}", "ok", []
    dbl = f.get("dbl", True)
    if name == "float2":
        return f"f{f['op']} {fr(f['d'], dbl)}, {fr(f['n'], dbl)}, {fr(f['m'], dbl)}", "ok", []
    if name == "float3":
        op = {(False, False): "fmadd", (False, True): "fmsub", (True, False): "fnmadd", (True, True): "fnmsub"}[
            (f["negate"], f["sub"])]
        return f"{op} {fr(f['d'], dbl)}, {fr(f['n'], dbl)}, {fr(f['m'], dbl)}, {fr(f['a'], dbl)}", "ok", []
    if name == "floatCmp":
        return f"fcmp {fr(f['n'], dbl)}, {fr(f['m'], dbl)}", "ok", []
    if name == "floatCmpZero":
        return f"fcmp {fr(f['n'], dbl)}, #0.0", "ok", []
    if name == "floatImm":
        return f"fmov {fr(f['d'], dbl)}, #{expand_imm(dbl, f['imm'])!r}", "ok", []
    if name == "floatSelect":
        return f"fcsel {fr(f['d'], dbl)}, {fr(f['n'], dbl)}, {fr(f['m'], dbl)}, {CONDS[f['cond']]}", "ok", []
    if name == "floatOfInt":
        return f"{'ucvtf' if f['unsigned'] else 'scvtf'} {fr(f['d'], dbl)}, {zr(f['n'])}", "ok", []
    if name == "intOfFloat":
        return f"{'fcvtzu' if f['unsigned'] else 'fcvtzs'} {zr(f['d'])}, {fr(f['n'], dbl)}", "ok", []
    if name == "floatOfBits":
        return f"fmov {fr(f['d'], dbl)}, {zr(f['n'], dbl)}", "ok", []
    if name == "bitsOfFloat":
        return f"fmov {zr(f['d'], dbl)}, {fr(f['n'], dbl)}", "ok", []
    raise ValueError(name)


# ---------------------------------------------------------------------------
# Assemblers, linkers and disassemblers

def gnu(tool):
    return str(GNU / "bin" / f"aarch64-linux-gnu-{tool}")


def environment():
    env = dict(os.environ)
    env["LD_LIBRARY_PATH"] = f"{GNU / 'lib/x86_64-linux-gnu'}:{env.get('LD_LIBRARY_PATH', '')}"
    return env


def llvm(tool):
    for name in (f"{tool}-20", f"{tool}-19", tool):
        for d in os.environ["PATH"].split(":"):
            if (Path(d) / name).exists():
                return str(Path(d) / name)
    raise FileNotFoundError(tool)


ASSEMBLERS = {
    "GNU as and ld 2.38": {
        "as": lambda s, o: [gnu("as"), "-o", o, s],
        "ld": lambda o, e, d: [gnu("ld"), "-Ttext", hex(BASE), "-e", hex(BASE), "-o", e, o, d],
        "copy": lambda e, b: [gnu("objcopy"), "-O", "binary", "-j", ".text", e, b],
        "error": re.compile(r":(\d+): Error:"),
    },
    "LLVM mc and lld": {
        "as": lambda s, o: [llvm("llvm-mc"), "-triple=aarch64-linux-gnu", "-filetype=obj", "-o", o, s],
        "ld": lambda o, e, d: [llvm("ld.lld"), "-Ttext", hex(BASE), "-e", hex(BASE), "-o", e, o, d],
        "copy": lambda e, b: [llvm("llvm-objcopy"), "-O", "binary", "-j", ".text", e, b],
        "error": re.compile(r":(\d+):\d+: error:"),
    },
}


def assemble(tool, work, lines, symbols):
    """The word of each line, or None for a line that the assembler refuses."""
    spec = ASSEMBLERS[tool]
    tag = re.sub(r"\W+", "-", tool)
    source, obj, image, binary, defs = (work / f"forms-{tag}{ext}" for ext in (".s", ".o", ".elf", ".bin", ".ld"))
    # The targets of branches are absolute addresses, which the linker knows.
    defs.write_text("".join(f"{s} = {v:#x};\n" for s, v in symbols))
    refused = set()
    while True:
        body = [(".inst 0xd503201f" if k in refused or text is None else text) for k, text in enumerate(lines)]
        # Line k + 2 of the file is instruction k.
        source.write_text(".text\n" + "\n".join(body) + "\n")
        r = subprocess.run(spec["as"](str(source), str(obj)), capture_output=True, text=True, env=environment())
        errors = {int(n) - 2 for n in spec["error"].findall(r.stderr)}
        errors = {k for k in errors if 0 <= k < len(lines)}
        if r.returncode == 0:
            break
        if not errors - refused:
            raise RuntimeError(f"{tool}: {r.stderr[:2000]}")
        refused |= errors
    r = subprocess.run(spec["ld"](str(obj), str(image), str(defs)), env=environment(), capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"{tool}: {r.stderr[:2000]}")
    subprocess.run(spec["copy"](str(image), str(binary)), check=True, env=environment())
    data = binary.read_bytes()
    assert len(data) == 4 * len(lines), (tool, len(data), len(lines))
    words = list(struct.unpack(f"<{len(lines)}I", data))
    return [None if k in refused or lines[k] is None else w for k, w in enumerate(words)]


def disassemblers(work, words):
    """For each tool, the set of indices whose word it does not know."""
    source, obj = work / "forms-words.s", work / "forms-words.o"
    source.write_text(".text\n" + "".join(f".inst {w:#010x}\n" for w in words))
    out = {}
    if GNU.exists():
        subprocess.run([gnu("as"), "-o", str(obj), str(source)], check=True, env=environment())
        text = subprocess.run([gnu("objdump"), "-d", str(obj)], check=True, env=environment(), capture_output=True,
                              text=True).stdout
        unknown = set()
        for line in text.splitlines():
            m = re.match(r"\s*([0-9a-f]+):\t([0-9a-f]{8}) \t(.*)", line)
            if m and (".inst" in m[3] or "undefined" in m[3]):
                unknown.add(int(m[1], 16) // 4)
        out["GNU objdump 2.38"] = unknown
    else:
        subprocess.run([llvm("llvm-mc"), "-triple=aarch64-linux-gnu", "-filetype=obj", "-o", str(obj), str(source)],
                       check=True)
    text = subprocess.run([llvm("llvm-objdump"), "-d", "--mattr=+v8a,+fp-armv8", str(obj)], check=True,
                          capture_output=True, text=True).stdout
    unknown = set()
    for line in text.splitlines():
        m = re.match(r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} ){4}|[0-9a-f]{8})\s+(.*)", line)
        if m and "<unknown>" in m[3]:
            unknown.add(int(m[1], 16) // 4)
    out["llvm-objdump"] = unknown
    try:
        md = capstone.Cs(capstone.CS_ARCH_AARCH64, capstone.CS_MODE_ARM)
    except AttributeError:
        md = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_ARM)
    out[f"Capstone {capstone.__version__}"] = {k for k, w in enumerate(words)
                                              if not list(md.disasm(w.to_bytes(4, "little"), 0))}
    return out


# ---------------------------------------------------------------------------
# States and the emulator

def pattern(a):
    return (37 * a + 11 * (a // 256) + 5) & 255


def value(rng):
    k = rng.randrange(8)
    if k < 3:
        return MIDDLE + rng.randrange(-1024, 1024)
    if k == 3:
        return rng.randrange(-70, 70) & MASK
    if k == 4:
        return rng.choice([1 << 31, 1 << 63, (1 << 31) - 1, (1 << 63) - 1, 0xFFFFFFFF, 1 << 32, MASK, 0,
                           0xFFFFFFFF80000000])
    if k == 5:
        return rng.getrandbits(32)
    if k == 6:
        return (MIDDLE + rng.randrange(-1024, 1024)) & ~15
    return rng.getrandbits(64)


def registers(rng, name, f):
    """X0 to X30 and SP. For most loads and stores the address is in the test memory."""
    xs = [value(rng) for _ in range(31)]
    sp = value(rng) & ~15 if rng.randrange(8) else value(rng)
    if name in MEMORY and rng.randrange(8):
        base = MIDDLE + rng.randrange(-1024, 1024)
        if rng.randrange(4):
            base &= ~15
        if f["n"] == 31:
            sp = base
        else:
            xs[f["n"]] = base
        if name == "memReg" and f["m"] not in (31, f["n"]):
            index = rng.choice([0, 1, 5, 8, 100, 1000, -1, -8, -100, 1 << 32 | 3, 0xFFFFFFFF, 0x7FFFFFFF00000005])
            xs[f["m"]] = index & MASK
    return xs, sp


def floating(rng):
    k = rng.randrange(12)
    if k == 9:  # near the limits of the integer types
        x = rng.choice([1, -1]) * 2.0 ** rng.choice([0, 31, 32, 63, 64]) + rng.choice([0, 0.5, -0.5, -1, 1])
        return struct.unpack("<Q", struct.pack("<d", x) if rng.randrange(2) else struct.pack("<f", x) * 2)[0]
    if k < 3:
        return struct.unpack("<Q", struct.pack("<d", rng.choice([0.0, -0.0, 1.0, -1.5, 3.25, 1e300, 1e-310, 2.0 ** 53,
                                                                float("inf"), -float("inf"), rng.uniform(-9, 9),
                                                                1.7976931348623157e308, 5e-324, 2.2250738585072014e-308])))[0]
    if k < 6:
        return struct.unpack("<I", struct.pack("<f", rng.choice([0.0, -0.0, 1.0, -1.5, 3.25, 1e30, 1e-40, 2.0 ** 24,
                                                                float("inf"), -float("inf"), rng.uniform(-9, 9),
                                                                3.4028234663852886e38, 1e-45])))[0]
    if k == 6:  # quiet and signalling NaNs, with payloads and signs
        return rng.choice([0x7FF8000000000000, 0x7FF0000000000001, 0xFFF8000000000123, 0x7FC00000, 0x7F800001,
                           0xFFF0000000000001, 0xFFC00001, 0xFF800123, 0x7FF4000000000000, 0x7FA00000,
                           0x7FF8000000000000 | rng.getrandbits(51), 0x7FC00000 | rng.getrandbits(22),
                           0x7FF0000000000000 | rng.getrandbits(51) | 1, 0x7F800000 | rng.getrandbits(22) | 1])
    if k == 10:  # doubles that round to single precision in interesting ways
        x = struct.unpack("<f", struct.pack("<I", rng.getrandbits(32) & 0x7F7FFFFF))[0]
        return struct.unpack("<Q", struct.pack("<d", x * (1 + rng.choice([0, 2.0 ** -24, 2.0 ** -25, -2.0 ** -25]))))[0]
    if k == 11:  # subnormal numbers
        return rng.choice([rng.getrandbits(52), rng.getrandbits(23), 1 << 63 | rng.getrandbits(52)])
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
        """(state, addresses written), or (None, kind of the fault)."""
        uc, self.writes = self.uc, []
        uc.mem_write(CODE, word.to_bytes(4, "little"))
        uc.ctl_remove_cache(CODE, CODE + 4)
        uc.reg_write(UC_ARM64_REG_SP, sp)
        for r, v in zip(self.xs, xs):
            uc.reg_write(r, v)
        for r, v in zip(self.ds, ds):
            uc.reg_write(r, v)
        uc.reg_write(UC_ARM64_REG_NZCV, nzcv << 28)
        uc.reg_write(UC_ARM64_REG_FPCR, 0)
        try:
            uc.emu_start(CODE, 0, count=1)
        except UcError as e:
            self.restore()
            if e.errno != uc_const.UC_ERR_FETCH_UNMAPPED:
                memory = e.errno in (uc_const.UC_ERR_READ_UNMAPPED, uc_const.UC_ERR_WRITE_UNMAPPED,
                                     uc_const.UC_ERR_READ_PROT, uc_const.UC_ERR_WRITE_PROT)
                return None, "memory" if memory else "exception"
            # The instruction was a jump, and there is nothing at its target.
        addresses = sorted({a for a, _ in self.writes})
        state = [uc.reg_read(UC_ARM64_REG_PC), uc.reg_read(UC_ARM64_REG_SP)]
        state += [uc.reg_read(r) for r in self.xs] + [uc.reg_read(r) for r in self.ds]
        state += [uc.reg_read(UC_ARM64_REG_NZCV) >> 28]
        state += [int.from_bytes(uc.mem_read(a, 16), "little") for a in addresses]
        self.restore()
        return state, addresses

    def restore(self):
        for a, n in self.writes:
            lo, hi = max(a, WINDOW), min(a + n, WINDOW + SIZE)
            if lo < hi:
                self.uc.mem_write(lo, self.clean[lo - WINDOW:hi - WINDOW])


def lean(*args):
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    subprocess.run([*os.environ.get("LEAN_JOB", "").split(), "lake", "env", "lean", "--tstack=4000000", "--run",
                    "tests/AArch64Forms.lean", *map(str, args)], cwd=ROOT, check=True)


# ---------------------------------------------------------------------------

def main():
    work = Path(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    states = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    rng = random.Random(seed)
    work.mkdir(parents=True, exist_ok=True)
    lean("gen", seed, count, work / "forms.txt")
    cases = []
    for line in (work / "forms.txt").read_text().splitlines():
        word, text = line.split("\t")
        name, f = parse(text)
        cases.append((int(word), name, f))
    print(f"{len(cases)} instructions of {len({form(n, f) for _, n, f in cases})} forms, "
          f"{len({w for w, _, _ in cases})} different words")
    problems = []

    # 1. The words, against two assemblers and linkers.
    lines, status, symbols = [], [], []
    for k, (_, name, f) in enumerate(cases):
        text, st, syms = render(name, f, k)
        lines.append(text)
        status.append(st)
        symbols += syms
    tools = [t for t in ASSEMBLERS if GNU.exists() or not t.startswith("GNU")]
    per_form = collections.defaultdict(lambda: collections.Counter())
    for tool in tools:
        words = assemble(tool, work, [t if s == "ok" else None for t, s in zip(lines, status)], symbols)
        same = other = refused = 0
        for k, ((word, name, f), mine) in enumerate(zip(cases, words)):
            if status[k] != "ok":
                continue
            if mine is None:
                refused += 1
                per_form[form(name, f)][f"refused by {tool}"] += 1
                problems.append(f"{tool} refuses `{lines[k]}` for {word:08x} ({form(name, f)})")
            elif mine == word:
                same += 1
                per_form[form(name, f)][f"word of {tool}"] += 1
            else:
                other += 1
                problems.append(f"{tool} gives {mine:08x} for `{lines[k]}`, Lean {word:08x} ({form(name, f)})")
        print(f"{tool}: {same} words are those of the Lean encoder, {other} differ, {refused} texts refused")
    reasons = collections.Counter(s for s in status if s != "ok")
    for reason, n in sorted(reasons.items()):
        print(f"  no text for {n} instructions: {reason}")

    # 2. Which words are instructions at all.
    unknown = disassemblers(work, [w for w, _, _ in cases])
    for tool, bad in unknown.items():
        wrong = [k for k in range(len(cases)) if (k in bad) != status[k].startswith("reserved")]
        print(f"{tool}: {len(cases) - len(bad)} words are instructions, {len(bad)} are not; "
              f"{len(wrong)} against the expectation")
        for k in wrong[:10]:
            problems.append(f"{tool} {'does not know' if k in bad else 'knows'} {cases[k][0]:08x}, "
                            f"expected: {status[k]} ({form(cases[k][1], cases[k][2])}; `{lines[k]}`)")

    # 3. Execution.
    cpu = Cpu()
    inputs, expected = [], []
    for k, (word, name, f) in enumerate(cases):
        for _ in range(states):
            xs, sp = registers(rng, name, f)
            ds = [floating(rng) for _ in range(32)]
            nzcv = rng.randrange(16)
            state, extra = cpu.run(word, sp, xs, ds, nzcv)
            addresses = extra if state is not None else []
            inputs.append(" ".join(map(str, [word, CODE, sp, *xs, *ds, nzcv, *addresses])))
            expected.append((k, sp, state, extra))
    (work / "forms.in").write_text("\n".join(inputs) + "\n")
    lean("exec", work / "forms.in", work / "forms.out")
    tally = collections.Counter()
    strict = collections.Counter()
    for line, (k, sp, theirs, extra) in zip((work / "forms.out").read_text().splitlines(), expected):
        word, name, f = cases[k]
        key = form(name, f)
        if line in ("unknown", "wrong encoding"):
            problems.append(f"{word:08x} ({key}): Lean says {line}")
            continue
        if line == "undefined":
            if name in MEMORY and f["n"] == 31 and sp % 16:
                why = "SP is not 16-aligned at an access"
            elif name == "bitfield" and f["op"] == "bfm" and status[k] == "ok":
                why = "BFM, which the model leaves undefined"
            elif status[k] != "ok" and not status[k].startswith("other"):
                why = status[k]
            else:
                why = None
            if why is None:
                problems.append(f"{word:08x} ({key}; `{lines[k]}`): undefined in Lean without a reason, "
                                f"Unicorn {'executes it' if theirs else 'has a fault: ' + extra}")
                tally["different"] += 1
            elif theirs is None and extra == "exception":
                tally["undefined in both"] += 1
                per_form[key]["undefined in both"] += 1
            else:
                tally["undefined here only"] += 1
                strict[why] += 1
                per_form[key]["undefined here only"] += 1
            continue
        if status[k].startswith(("reserved", "unpredictable")) or (name == "bitfield" and f["op"] == "bfm"):
            problems.append(f"{word:08x} ({key}): defined in Lean, but {status[k]}")
        mine, touched = line.split(" | ") if " | " in line else (line.rstrip(" |"), "")
        t = touched.split()
        touched = [(int(t[i + 1]), int(t[i + 2])) for i in range(0, len(t), 3)]
        outside = any(not (WINDOW <= a and a + n <= WINDOW + SIZE) for a, n in touched)
        if theirs is None:
            if extra == "memory" and outside:
                tally["access outside the test memory"] += 1
            else:
                tally["different"] += 1
                problems.append(f"{word:08x} ({key}; `{lines[k]}`): Lean executes it, Unicorn has a fault: {extra}")
            continue
        if outside:
            tally["access outside the test memory"] += 1
            continue
        if [int(v) for v in mine.split()] == theirs:
            tally["same"] += 1
            per_form[key]["executions agree"] += 1
        else:
            tally["different"] += 1
            got = [int(v) for v in mine.split()]
            names = ["pc", "sp"] + [f"x{i}" for i in range(31)] + [f"d{i}" for i in range(32)] + ["nzcv"]
            diff = [f"{names[i] if i < len(names) else 'memory'}: {a:#x}, Unicorn {b:#x}"
                    for i, (a, b) in enumerate(zip(got, theirs)) if a != b]
            problems.append(f"{word:08x} ({key}; `{lines[k]}`): {'; '.join(diff) or 'another number of values'}")
    print(f"Unicorn {__import__('unicorn').__version__}: {tally['same']} executions give the same state, "
          f"{tally['different']} differ, {tally['undefined in both']} are undefined in both, "
          f"{tally['undefined here only']} are undefined only in Lean, "
          f"{tally['access outside the test memory']} leave the test memory and are not compared")
    for why, n in sorted(strict.items()):
        print(f"  undefined only in Lean, {n}: {why}")

    # Forms without a single comparison of each kind.
    keys = sorted({form(n, f) for _, n, f in cases})
    reserved = {form(n, f) for _, n, f in cases} - {form(n, f) for k, (_, n, f) in enumerate(cases)
                                                    if not status[k].startswith("reserved")}
    print(f"{len(reserved)} of the {len(keys)} forms are reserved in the manual for every choice of the operands; "
          f"{sum(1 for k in reserved if set(per_form[k]) - {'undefined in both'})} of them have another result "
          f"than undefined in both")
    keys = [k for k in keys if k not in reserved]
    no_word = [k for k in keys if not any(c.startswith("word of") for c in per_form[k])]
    no_run = [k for k in keys if not per_form[k]["executions agree"]]
    print(f"{len(keys) - len(no_word)} of {len(keys)} forms have a word that an assembler confirms, "
          f"{len(keys) - len(no_run)} an execution that Unicorn confirms")
    for k in no_word:
        print(f"  no word compared: {k}")
    for k in no_run:
        print(f"  no execution compared: {k} ({dict(per_form[k])})")
    with (work / "forms.tsv").open("w") as out:
        for k in keys:
            out.write(k + "\t" + "\t".join(f"{a}={b}" for a, b in sorted(per_form[k].items())) + "\n")
    problems = list(dict.fromkeys(problems))
    print(f"{len(problems)} problems")
    kinds = collections.Counter(re.sub(r"^[0-9a-f]{8} ", "", re.sub(r"`[^`]*`", "", p)).split(": ", 1)[-1][:60]
                                for p in problems)
    for kind, n in kinds.most_common(20):
        print(f"  {n} of the kind: {kind}")
    for p in problems[:60]:
        print("  " + p)
    return 1 if problems else 0


sys.exit(main())
