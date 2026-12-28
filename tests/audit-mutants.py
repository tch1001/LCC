#!/usr/bin/env python3
"""Changed copies of a linked x86-64 image, for tests/audit-mutants.sh.

usage: audit-mutants.py make IMAGE OBJECT OUT RANDOM SEED
       audit-mutants.py table OUT RESULTS NATIVE

`make` writes the copies into OUT and a list of them, OUT/list, one line each:
file, class, file offset, section, symbol, and whether the symbol is one that
OBJECT (the program before linking) defines.

Classes with a name change one chosen place: a byte in the middle of `main`
and of other functions of the program, the first byte of its variables, a
byte of `_start`, the entry address, a byte of the first linkage stub, the
symbols of two relocations of imported functions (exchanged), a letter in the
name of an imported function, and the rights of the writable segment.
`random` changes one bit in a header or a section, RANDOM times, and `random
in the program` one bit in a function or variable of the program, as often.

`table` reads the verdicts of the checker (RESULTS, lines `FILE verdict`) and
the outcome of the native runs (NATIVE, lines `FILE same|other`) and prints
how many copies of each kind were refused, and where the accepted ones were
changed.
"""
import collections
import os
import random
import struct
import sys


class Elf:
    def __init__(self, data):
        self.data = data
        if data[:6] != b"\x7fELF\x02\x01":
            raise SystemExit("not a little-endian ELF64 file")
        (self.entry, self.phoff, self.shoff) = struct.unpack_from("<QQQ", data, 0x18)
        (self.phentsize, self.phnum, self.shentsize, self.shnum, self.shstrndx) = struct.unpack_from("<HHHHH", data, 0x36)
        self.sections = []
        for i in range(self.shnum):
            f = struct.unpack_from("<IIQQQQIIQQ", data, self.shoff + i * self.shentsize)
            self.sections.append(dict(zip("name type flags addr offset size link info align entsize".split(), f), index=i))
        names = self.sections[self.shstrndx]
        for s in self.sections:
            s["name"] = self.string(names, s["name"])
        self.segments = []
        for i in range(self.phnum):
            f = struct.unpack_from("<IIQQQQQQ", data, self.phoff + i * self.phentsize)
            self.segments.append(dict(zip("type flags offset vaddr paddr filesz memsz align".split(), f), index=i))
        self.symbols = self.table(".symtab")

    def string(self, section, offset):
        start = section["offset"] + offset
        return self.data[start:self.data.index(b"\0", start)].decode("latin-1")

    def section(self, name):
        return next((s for s in self.sections if s["name"] == name), None)

    def table(self, name):
        s = self.section(name)
        if s is None:
            return []
        strings = self.sections[s["link"]]
        out = []
        for i in range(s["size"] // 24):
            n, info, other, shndx, value, size = struct.unpack_from("<IBBHQQ", self.data, s["offset"] + 24 * i)
            out.append(dict(name=self.string(strings, n), type=info & 15, shndx=shndx, value=value, size=size,
                            index=i, at=s["offset"] + 24 * i, nameat=strings["offset"] + n))
        return out

    def offset(self, sym, delta=0):
        """File offset of a byte of a symbol, or None without contents."""
        s = self.sections[sym["shndx"]] if 0 < sym["shndx"] < self.shnum else None
        if s is None or s["type"] == 8:
            return None
        return s["offset"] + sym["value"] - s["addr"] + delta

    def where(self, o):
        """Section and symbol of a file offset."""
        if o < 64:
            return "ELF header", ""
        if self.phoff <= o < self.phoff + self.phnum * self.phentsize:
            return "program headers", ""
        if self.shoff <= o < self.shoff + self.shnum * self.shentsize:
            return "section headers", ""
        for s in self.sections:
            if s["type"] not in (0, 8) and s["offset"] <= o < s["offset"] + s["size"]:
                addr = s["addr"] + o - s["offset"]
                for y in self.symbols:
                    if y["shndx"] == s["index"] and y["type"] in (1, 2) and y["value"] <= addr < y["value"] + max(y["size"], 1):
                        return s["name"], y["name"]
                return s["name"], ""
        return "between sections", ""


def make(image, obj, out, count, seed):
    data = open(image, "rb").read()
    e = Elf(data)
    own = {y["name"] for y in Elf(open(obj, "rb").read()).symbols if y["shndx"] != 0 and y["type"] in (1, 2)}
    os.makedirs(out, exist_ok=True)
    lines = []

    def emit(kind, changes):
        """changes: (offset, new bytes) pairs."""
        b = bytearray(data)
        for o, new in changes:
            b[o:o + len(new)] = new
        if bytes(b) == data:
            return
        name = "%s-%03d" % (kind.split(":")[0].replace(" ", "-"), len(lines))
        with open(os.path.join(out, name), "wb") as f:
            f.write(b)
        os.chmod(os.path.join(out, name), 0o755)
        o = changes[0][0]
        section, symbol = e.where(o)
        lines.append("\t".join([name, kind, str(o), section, symbol or "-", "program" if symbol in own else "other"]))

    def flip(kind, o, bit=0):
        if o is not None:
            emit(kind, [(o, bytes([data[o] ^ (1 << bit)]))])

    functions = [y for y in e.symbols if y["type"] == 2 and y["name"] in own and y["size"] > 0]
    variables = [y for y in e.symbols if y["type"] == 1 and y["name"] in own and y["size"] > 0]
    main = next((y for y in functions if y["name"] == "main"), None)
    if main:
        flip("main", e.offset(main, main["size"] // 2))
        emit("entry", [(0x18, struct.pack("<Q", main["value"]))])
    for y in [y for y in functions if y["name"] != "main"][:4]:
        flip("function:" + y["name"], e.offset(y, y["size"] // 2))
    for y in variables[:6]:
        flip("variable:" + y["name"], e.offset(y))
    start = next((y for y in e.symbols if y["name"] == "_start" and y["type"] == 2), None)
    if start:
        flip("start", e.offset(start, max(start["size"], 16) // 2))
    for name in (".plt.sec", ".plt"):
        s = e.section(name)
        if s and s["size"] >= 16:
            flip("stub:" + name, s["offset"] + s["size"] - 16 + 1)
            break
    # Imported functions: the symbols of two relocations exchanged, and a name changed.
    dynsym = e.table(".dynsym")
    imports = []
    for name in (".rela.plt", ".rela.dyn"):
        s = e.section(name)
        if s is None:
            continue
        for i in range(s["size"] // 24):
            at = s["offset"] + 24 * i
            _, info, _ = struct.unpack_from("<QQq", data, at)
            if info & 0xffffffff in (6, 7) and info >> 32 < len(dynsym) and dynsym[info >> 32]["type"] == 2:
                imports.append((at + 8, info, dynsym[info >> 32]))
    for i in range(len(imports) - 1):
        (a, ia, ya), (b, ib, yb) = imports[i], imports[i + 1]
        if ya["name"].startswith("__") or yb["name"].startswith("__"):
            continue
        emit("exchange:%s,%s" % (ya["name"], yb["name"]), [(a, struct.pack("<Q", ib)), (b, struct.pack("<Q", ia))])
        break
    for _, _, y in imports:
        if not y["name"].startswith("__") and len(y["name"]) > 3:
            emit("rename:" + y["name"], [(y["nameat"] + 1, bytes([data[y["nameat"] + 1] ^ 1]))])
            break
    for g in e.segments:
        if g["type"] == 1 and g["flags"] == 6:
            emit("rights", [(e.phoff + g["index"] * e.phentsize + 4, struct.pack("<I", 4))])
            break
    # One bit anywhere in a header or a section, and one bit in a function or
    # variable of the program.
    chance = random.Random(seed)
    used = [o for o in range(len(data)) if e.where(o)[0] != "between sections"]
    mine = [o for y in functions + variables if e.offset(y) is not None for o in range(e.offset(y), e.offset(y) + y["size"])]
    for _ in range(count):
        flip("random", chance.choice(used), chance.randrange(8))
    for _ in range(count if mine else 0):
        flip("random in the program", chance.choice(mine), chance.randrange(8))
    with open(os.path.join(out, "list"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print("%d copies of %s" % (len(lines), image))


def table(out, results, native):
    verdict, ran = {}, {}
    for line in open(results):
        name, _, rest = line.rstrip("\n").partition(" ")
        verdict[os.path.basename(name)] = rest
    for line in open(native):
        name, _, rest = line.rstrip("\n").partition(" ")
        ran[os.path.basename(name)] = rest
    counts = collections.Counter()
    accepted = []
    for line in open(os.path.join(out, "list")):
        name, kind, offset, section, symbol, owner = line.rstrip("\n").split("\t")
        group = kind.split(":")[0]
        if verdict.get(name, "").startswith("accepted"):
            counts[group, "accepted, runs as before" if ran.get(name) == "same" else "accepted, runs differently"] += 1
            accepted.append((group, kind, section, symbol, owner, ran.get(name, "?")))
        else:
            counts[group, "refused"] += 1
    groups = sorted({g for g, _ in counts}, key=lambda g: (g.startswith("random"), g))
    columns = ["refused", "accepted, runs as before", "accepted, runs differently"]
    print("| change | " + " | ".join(columns) + " |\n| --- | --- | --- | --- |")
    for g in groups:
        print("| %s | %s |" % (g, " | ".join(str(counts[g, c]) for c in columns)))
    places = collections.Counter((section, owner if symbol != "-" else "no symbol", ran) for _, _, section, symbol, owner, ran in accepted)
    if places:
        print("\n| place of an accepted change | symbol | run | copies |\n| --- | --- | --- | --- |")
        for (section, owner, how), n in sorted(places.items()):
            print("| %s | %s | %s | %d |" % (section, owner, how, n))
    bad = [a for a in accepted if a[4] == "program" and a[5] != "same"]
    for a in accepted:
        if not a[0].startswith("random"):
            print("accepted: %s in %s %s (%s), run %s" % (a[1], a[2], a[3], a[4], a[5]))
    print("accepted copies changed in a function or variable of the program that run differently: %d" % len(bad))
    for a in bad:
        print("  %s in %s %s" % (a[1], a[2], a[3]))
    return 1 if bad else 0


if __name__ == "__main__":
    if len(sys.argv) == 7 and sys.argv[1] == "make":
        make(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]))
    elif len(sys.argv) == 5 and sys.argv[1] == "table":
        sys.exit(table(sys.argv[2], sys.argv[3], sys.argv[4]))
    else:
        sys.exit(__doc__)
