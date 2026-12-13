#!/usr/bin/env python3
"""Use Callgrind and objdump on the actual timed binaries. Run after runtime.py."""

import argparse
from collections import Counter
import csv
import json
import os
from pathlib import Path
import re
import subprocess

from runtime import CASES, PAIR, execute, sha, tsv


def counts(lines, binary):
    """Exclusive instruction references. Ignore cost records attached to call edges."""
    own, edge, total, expected = False, False, 0, None
    hits = Counter()
    for line in lines:
        if line.startswith("ob="):
            own = line[3:].strip() == str(binary)
        elif line.startswith("calls="):
            edge = True
        elif line.startswith("0x"):
            address, _, cost = line.split()
            if not edge:
                total += int(cost)
                if own:
                    hits[int(address, 16)] += int(cost)
            edge = False
        elif line.startswith("totals:"):
            expected = int(line.split()[1])
    if not hits or total != expected:
        raise ValueError(f"unexpected Callgrind profile for {binary}: {total} vs {expected}")
    return hits, total


def annotate(binary, hits):
    asm = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", binary],
                                  text=True, timeout=20)
    result = []
    function = "?"
    for line in asm.splitlines():
        sym = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if sym:
            function = sym[1]
        ins = re.match(r"^\s*([0-9a-f]+):\s+(\S+)(.*)", line)
        if ins:
            pc = int(ins[1], 16)
            if pc in hits:
                result.append([function, hex(pc), hits[pc], ins[2], ins[3].strip()])
    if sum(row[2] for row in result) != sum(hits.values()):
        raise ValueError(f"unmapped instructions for {binary}")
    return result


def profile(work, name, variant):
    binary = work / f"{name}.{variant}"
    raw = binary.with_suffix(binary.suffix + ".callgrind")
    raw.unlink(missing_ok=True)
    prefix = ["valgrind", "--tool=callgrind", "--dump-instr=yes", "--skip-plt=no", "--compress-pos=no",
              "--compress-strings=no", "--callgrind-out-file=" + str(raw),
              "--log-file=" + str(raw) + ".log"]
    execute(work, name, variant, prefix)
    with raw.open() as stream:
        hits, total = counts(stream, binary)
    listing = annotate(binary, hits)
    tsv(work / (binary.name + ".hot.tsv"), "symbol pc count mnemonic operands", listing)
    functions, calls, mnemonics = Counter(), Counter(), Counter()
    stack = 0
    for function, _, cost, mnemonic, operands in listing:
        functions[function] += cost
        mnemonics[mnemonic] += cost
        if mnemonic == "call":
            calls[operands] += cost
        if "(%rsp" in operands and mnemonic != "lea":
            stack += cost
    return [name, variant, total, sum(hits.values()), stack, sum(calls.values()),
            mnemonics["divsd"], *functions.most_common(1)[0], *calls.most_common(1)[0]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("cases", nargs="+", choices=CASES)
    args = parser.parse_args()
    work = args.run.resolve() / "work"
    meta = json.loads((args.run / "run.json").read_text())
    os.environ.update(LC_ALL="C", TMPDIR=str(work))
    with (args.run / "build.tsv").open() as stream:
        builds = {(row["program"], row["variant"]): row["sha256"]
                  for row in csv.DictReader(stream, delimiter="\t")}
    rows = []
    for name in args.cases:
        for variant in PAIR:
            if name not in meta["programs"] or sha(work / f"{name}.{variant}") != builds[name, variant]:
                raise ValueError(f"missing or changed binary {name}.{variant}")
            row = profile(work, name, variant)
            rows.append(row)
            print(*row, flush=True)
    tsv(args.run / "hotspots.tsv",
        "program variant process_Ir image_Ir rsp_mem call divsd top_symbol top_Ir top_call calls_to_top",
        rows)


if __name__ == "__main__":
    main()
