#!/usr/bin/env python3
"""Run the executable files of `Executable.transf_c_executable` on Linux itself,
and compare what the kernel does with what the theorems assume of it.

usage: aarch64-linux.py WORK_DIR NAME=FILE.c ...

WORK_DIR is that of aarch64-elf.sh, with NAME.elf, NAME.stack and NAME.margin.
Each kernel in $KERNELS (default: those under .lake/tools, see
tests/aarch64-tools.sh) is booted in qemu-system-aarch64 with a file system
that has only the programs and tests/aarch64-linux/init.c as its first
process. That process starts each program under ptrace and prints the state in
which the kernel hands it over. Checked for every program and kernel:

* `Elf.Started`: the program counter is the entry point, SP is a multiple of
  16, the bytes of every segment are those of the file and zeros after them,
  and the segments are below the stack;
* `Elf.pages`: every page that has a byte of a segment has exactly the rights
  of the segment, and no page has address 0;
* `Rights`: with a stack of N bytes, nothing is mapped in the margin of the
  program below these N bytes, and the kernel leaves its own gap there, so the
  stack can grow to the limit and no further;
* system calls: the process makes no other call than write, read and
  exit_group, and after a call SP, the program counter (at the instruction
  after svc), the flags N, Z, C and V and the registers X1 to X30 are as
  before it; X7 cannot be seen by a tracer, and other bits of PSTATE that
  change are printed;
* FPCR is 0 and the process is in user mode with 64 bits, little-endian;
* the process writes what the same file writes in the model of the tests
  (aarch64-elf.py) and ends with the same status, with the usual stack limit
  and with a limit of the bytes in NAME.stack and 64 KiB; with the smaller
  stack limits of $STACKS it does the same, or the beginning of it and is
  killed by SIGSEGV, and then the address of the fault is one of the bytes of
  the margin below the stack, or 0 (`Overflows`, `HeapFull`);
* with $MODEL=1, for the stack limits of $STACKS: the Lean model of the
  process theorems (.lake/build/bin/aarch64-process, tests/AArch64Process.lean)
  runs the same file with the number of bytes that the kernel leaves below
  the first SP: down to the end of [stack] less the limit, or to the start
  of [stack] in the first state if that is lower. It must write exactly
  the bytes that the process wrote on Linux and end in the same way: with the
  same status, or with a fault at the instruction where Linux sent SIGSEGV.
  The model stops
  after $MODEL_LIMIT steps (default 3,000,000), or after $MODEL_EARLY steps
  (default 50,000,000) for a process that a signal ended; then its output
  must be the beginning of that on Linux.

With $REPLAY=1 the kernels are not booted again: the checks run on the output
of the last boot, which is in WORK_DIR.

QEMU does not check the alignment of SP at an access either.
"""
from concurrent.futures import ThreadPoolExecutor
import gzip
import importlib.util
import os
from pathlib import Path
import select
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TOOLS = ROOT / ".lake/tools/x"
spec = importlib.util.spec_from_file_location("elf", HERE / "aarch64-elf.py")
elf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elf)

DEFAULT_STACK = 8 << 20


def cpio(entries):
    """An archive in the `newc` format. An entry is (name, mode, data, device)."""
    out = bytearray()
    for ino, (name, mode, data, device) in enumerate([*entries, ("TRAILER!!!", 0, b"", (0, 0))], 1):
        name = name.encode() + b"\0"
        fields = [ino, mode, 0, 0, 1, 0, len(data), 0, 0, device[0], device[1], len(name), 0]
        out += b"070701" + b"".join(b"%08x" % v for v in fields) + name
        out += b"\0" * (-len(out) % 4)
        out += data
        out += b"\0" * (-len(out) % 4)
    return bytes(out)


def segments(image):
    entry, phoff = struct.unpack_from("<QQ", image, 24)
    count, = struct.unpack_from("<H", image, 56)
    out = []
    for k in range(count):
        kind, flags, offset, address, _, stored, total, _ = struct.unpack_from("<IIQQQQQQ", image, phoff + 56 * k)
        if kind == 1:
            out.append((address, total, flags))
    return entry, out


def unpacked(kernel, work):
    """QEMU before 8.0 does not start a kernel in the EFI zboot format: the
    kernel image inside it, or the file itself if it has another format."""
    data = Path(kernel).read_bytes()
    if data[:8] != b"MZ\0\0zimg":
        return Path(kernel), False
    offset, size = struct.unpack_from("<II", data, 8)
    kind = data[24:32].rstrip(b"\0").decode()
    payload = data[offset:offset + size]
    if kind == "gzip":
        raw = gzip.decompress(payload)
    elif kind == "zstd":
        raw = subprocess.run(["zstd", "-dc"], input=payload, capture_output=True, check=True).stdout
    else:
        sys.exit(f"{kernel}: compressed with {kind}")
    out = work / f"linux-Image-{Path(kernel).name}"
    out.write_bytes(raw)
    return out, True


def boot(kernel, initrd, cpu, timeout):
    """What the machine prints. It is stopped if the first process does not
    begin within four minutes, or after `timeout` seconds."""
    qemu = os.environ.get("QEMU", str(TOOLS / "qemu-system-arm/usr/bin/qemu-system-aarch64"))
    machine = subprocess.Popen([qemu, "-M", "virt", "-cpu", cpu, "-m", "3G", "-display", "none", "-serial", "stdio",
                                "-monitor", "none", "-no-reboot", "-kernel", str(kernel), "-initrd", str(initrd),
                                "-append", "console=ttyAMA0 quiet panic=-1 rdinit=/init"],
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    start, out = time.time(), bytearray()
    while True:
        late = time.time() - start > (timeout if b"@@page" in out else 240)
        if late or not select.select([machine.stdout], [], [], 5)[0]:
            if late:
                machine.kill()
                break
            continue
        data = os.read(machine.stdout.fileno(), 65536)
        if not data:
            break
        out += data
    machine.wait()
    return out.decode(errors="replace").replace("\r", "")


def runs(text):
    """The records of the runner: (name, stack) -> what it printed."""
    out, current, info = {}, None, {}
    for line in text.splitlines():
        at = line.find("@@")
        if at < 0:
            continue
        word, _, rest = line[at + 2:].partition(" ")
        if word in ("page", "kernel"):
            info[word] = rest
        elif word == "done":
            info["done"] = True
        elif word == "begin":
            name, stack = rest.rsplit(" ", 1)
            current = out[(name, int(stack))] = {"out": bytearray(), "maps": []}
        elif current is None:
            continue
        elif word == "regs":
            current["regs"] = [int(v, 16) for v in rest.split()]
        elif word == "fp":
            current["fpsr"], current["fpcr"] = (int(v, 16) for v in rest.split())
        elif word == "refused":
            current["refused"] = rest
        elif word == "calls":
            current["calls"] = rest.split()
        elif word == "map":
            parts = rest.split(None, 5)
            low, high = (int(v, 16) for v in parts[0].split("-"))
            current["maps"].append((low, high, parts[1], parts[5] if len(parts) > 5 else ""))
        elif word == "mem":
            current["mem"] = rest
        elif word == "out":
            current["out"] += bytes.fromhex(rest)
        elif word == "signal":
            current["signal"] = [int(v, 16) if k else int(v) for k, v in enumerate(rest.split())]
        elif word == "timeout":
            current["timeout"] = True
        elif word == "end":
            current["status"] = int(rest.rsplit("status=", 1)[1], 16)
            current = None
    return info, out


def check_start(image, record, page, limit, margin, problems, facts):
    """The assumptions about the first state of the process."""
    entry, segs = segments(image)
    regs, maps = record.get("regs"), record["maps"]
    if regs is None:
        problems.append("the kernel did not start the file")
        return None
    sp, pc = regs[31], regs[32]
    if pc != entry:
        problems.append(f"pc is {pc:#x}, the entry point {entry:#x}")
    if sp % 16:
        problems.append(f"SP is {sp:#x}, not a multiple of 16")
    if regs[33] & 0x1F or regs[33] & 0x200:
        problems.append(f"PSTATE is {regs[33]:#x}: not user mode with 64 bits and little-endian data")
    if record.get("fpcr") != 0:
        problems.append(f"FPCR is {record.get('fpcr')}, the model rounds to nearest without traps (0)")
    if not record.get("mem", "").startswith("same"):
        problems.append(f"memory of the segments: {record.get('mem')}")
    stack = [m for m in maps if m[3] == "[stack]"]
    if len(stack) != 1 or not stack[0][0] <= sp < stack[0][1]:
        problems.append(f"SP {sp:#x} is not in one mapping called [stack]")
        return None
    # Each page of a segment has the rights of the segment, and only those.
    owned = []
    for address, size, flags in segs:
        low, high = address // page * page, -(-(address + size) // page) * page
        owned.append((low, high))
        want = ("r" if flags & 4 else "-") + ("w" if flags & 2 else "-") + ("x" if flags & 1 else "-")
        at = low
        for a, b, perms, _ in sorted(maps):
            if b <= at or a >= high:
                continue
            if a > at:
                break
            if perms[:3] != want:
                problems.append(f"pages {a:#x}-{b:#x} have the rights {perms[:3]}, the segment at {address:#x} {want}")
            at = b
        if at < high:
            problems.append(f"page {at:#x} of the segment at {address:#x} is not mapped")
    others = []
    for a, b, perms, name in maps:
        if name == "[stack]" or any(low <= a and b <= high for low, high in owned):
            continue
        if any(a < high and low < b for low, high in owned):
            problems.append(f"mapping {a:#x}-{b:#x} {perms} {name} reaches beyond the pages of a segment")
        others.append((a, b, perms, name))
        if a == 0:
            problems.append(f"address 0 is mapped: {perms} {name}")
    # The stack: N bytes below SP, and nothing in the margin below them.
    # The kernel lets the stack grow while it is not larger than the limit. What
    # it mapped at the start stays, also if that is more (pages of 64 KiB).
    top = stack[0][1]
    lowest = min(stack[0][0], top - limit)
    n = (sp - lowest) // 16 * 16
    room = min((lowest - b for a, b, _, _ in others if b <= lowest), default=lowest)
    room = min(room, min(lowest - (address + size) for address, size, _ in segs))
    inside = [m for m in others if m[0] < top and lowest - margin < m[1] and m[1] <= top and m[3] != "[stack]"]
    if inside or room < margin + page:
        problems.append(f"only {room} bytes are free below the stack of {n} bytes, the margin is {margin}: {inside}")
    facts.append((n, room, margin, sorted({m[3] for m in others})))
    return n


def model(work, runs):
    """The Lean model of the process with the stack that Linux gave. `runs` has
    (name, bytes of stack, output on Linux, wait status on Linux, program
    counter at the signal if there was one)."""
    run = os.environ.get("RUN", str(ROOT / ".lake/build/bin/aarch64-process"))
    steps = os.environ.get("MODEL_LIMIT", "3000000")
    early = os.environ.get("MODEL_EARLY", "50000000")

    def one(item):
        name, n, _, status, _ = item
        given = work / f"{name}.in"
        r = subprocess.run([run, str(work / f"{name}.elf"), str(n), str(given if given.exists() else "/dev/null"),
                            early if status & 0x7F else steps], capture_output=True)
        return r.stdout, (r.stderr.decode(errors="replace").strip().splitlines() or ["no verdict"])[-1]

    with ThreadPoolExecutor(int(os.environ.get("JOBS", "8"))) as pool:
        results = list(pool.map(one, runs))
    same = faults = begun = 0
    differ = []
    for (name, n, out, status, pc), (written, verdict) in zip(runs, results):
        words = verdict.split()
        if verdict.startswith("exit ") and status & 0x7F == 0 and (written, int(words[1]) & 0xFF) == (out, status >> 8):
            same += 1
        elif (verdict.startswith("fault ") and status & 0x7F == 11 and written == out
              and (pc is None or int(words[2].rstrip(":")) == pc)):
            # The same bytes, and the same instruction if the runner said where the signal came.
            faults += 1
        elif verdict.startswith("limit ") and out.startswith(written):
            begun += 1
        else:
            k = next((i for i, (a, b) in enumerate(zip(out, written)) if a != b), min(len(out), len(written)))
            differ.append(f"{name} with {n} bytes of stack: the model: {verdict}, {len(written)} bytes, "
                          f"{written[max(k - 30, 0):k + 40]!r}; Linux: status {status:#x}"
                          f"{'' if pc is None else f' at pc {pc}'}, {len(out)} bytes, {out[max(k - 30, 0):k + 40]!r}")
    return same, faults, begun, differ


def main():
    work = Path(sys.argv[1])
    items = [item.split("=", 1) for item in sys.argv[2:]]
    limit = int(os.environ.get("LIMIT", "300"))
    sizes = [int(n) for n in os.environ.get("STACKS", "").split()]
    kernels = os.environ.get("KERNELS", "").split() or sorted(map(str, TOOLS.glob("linux-image-*/boot/vmlinuz-*")))
    cpus = os.environ.get("CPUS", "cortex-a72").split()
    if not kernels:
        sys.exit("no kernels; run tests/aarch64-tools.sh")
    init = work / "linux-init"
    subprocess.run(["clang", "--target=aarch64-linux-gnu", "-nostdlib", "-static", "-ffreestanding", "-fno-builtin",
                    "-fno-stack-protector", "-fuse-ld=lld", "-O1", "-o", str(init), str(HERE / "aarch64-linux/init.c")],
                   check=True)
    entries = [("dev", 0o40755, b"", (0, 0)), ("dev/console", 0o20600, b"", (5, 1)), ("proc", 0o40755, b"", (0, 0)),
               ("t", 0o40755, b"", (0, 0)), ("init", 0o100755, init.read_bytes(), (0, 0)), ("empty", 0o100644, b"", (0, 0))]
    listing, expected, images, plan = [], {}, {}, []
    for name, _ in items:
        image = (work / f"{name}.elf").read_bytes()
        images[name] = image
        given = work / f"{name}.in"
        data = given.read_bytes() if given.exists() else b""
        heap = (work / f"{name}.heap").exists()
        need = int((work / f"{name}.stack").read_text())
        margin = int((work / f"{name}.margin").read_text())
        try:
            faults = [] if heap else None
            expected[name] = elf.process(image, 64 << 20, data, limit, faults)
        except (RuntimeError, elf.UcError) as e:
            print(f"{name}: no result in the model of the tests: {e}")
            continue
        entries.append((f"t/{name}", 0o100755, image, (0, 0)))
        if data:
            entries.append((f"t/{name}.in", 0o100644, data, (0, 0)))
        # A program that needs more than the usual limit gets what it needs.
        first = 0 if need + margin + (1 << 20) <= DEFAULT_STACK else -(-(need + margin + (2 << 20)) // 65536) * 65536
        # With the bytes of NAME.stack below SP the result is that of the model:
        # the limit is this number and a page for what the kernel puts above SP,
        # in pages of the largest size.
        tight = -(-(need + 65536) // 65536) * 65536
        for stack in dict.fromkeys([first, tight, *sizes]):
            listing.append(f"{name} {stack} {limit}\n")
            plan.append((name, stack, margin, stack == 0 or stack >= tight))
    entries.append(("list", 0o100644, "".join(listing).encode(), (0, 0)))
    initrd = work / "linux-initrd.gz"
    initrd.write_bytes(gzip.compress(cpio(entries), 1))
    bad = 0
    for kernel in kernels:
        for cpu in cpus:
            log = work / f"linux-{Path(kernel).name}-{cpu}.log"
            if os.environ.get("REPLAY") and log.exists():
                # Check the output of an earlier boot again.
                text = log.read_text()
            else:
                file, temporary = unpacked(kernel, work)
                text = boot(file, initrd, cpu, 600 + limit * len(plan))
                if temporary:
                    file.unlink()
                log.write_text(text)
            info, records = runs(text)
            page = int(info.get("page", "4096"))
            same = short = wrong = calls = hidden = refused = where = 0
            facts, small = [], []
            for name, stack, margin, enough in plan:
                record, problems = records.get((name, stack)), []
                if record is None or "status" not in record:
                    problems.append("no record of the run")
                elif "refused" in record and not enough:
                    # The kernel needs more than this limit to make the process.
                    refused += 1
                else:
                    n = check_start(images[name], record, page, stack or DEFAULT_STACK, margin, problems, facts)
                    hit = record.get("signal")
                    if n is not None and not enough and not record.get("timeout"):
                        small.append((name, n, bytes(record["out"]), record["status"], hit[1] if hit else None))
                    if n is not None and hit and record["status"] & 0x7F == 11:
                        # The theorems say where a process without memory stops: at an access to one
                        # of the `margin` bytes below its stack, or at address 0 in `malloc`.
                        lowest = record["regs"][31] - n
                        if hit[0] != 11 or not (hit[2] == 0 or lowest - margin <= hit[2] < lowest):
                            problems.append(f"signal {hit[0]} at pc {hit[1]:#x} for the address {hit[2]:#x}, which is not in "
                                            f"the {margin} bytes below the stack (they end at {lowest:#x}) and not 0")
                        else:
                            where += 1
                    # System calls: only the three of the model, and only X0 changes.
                    count, other, changed, *first = record.get("calls", ["0", "1", "0", "0", "0", "0", "0", "0"])
                    calls += int(count)
                    hidden |= int(first.pop(), 16)
                    if int(other):
                        problems.append(f"{other} system calls that the model does not have")
                    if int(changed):
                        number, k, before, after = (int(v, 16) for v in first)
                        which = [f"x{i}" for i in range(31)] + ["sp", "pc", "pstate"]
                        problems.append(f"system call {number} changed {which[k]} from {before:#x} to {after:#x}, "
                                        f"and {int(changed) - 1} more")
                    out, status = bytes(record["out"]), record["status"]
                    want_out, want_status = expected[name]
                    if record.get("timeout"):
                        problems.append("no end within the time limit")
                    elif want_status is not None and (out, status) == (want_out, want_status << 8):
                        same += 1
                    elif status & 0x7F == 11 and want_out.startswith(out) and (not enough or want_status is None):
                        # Killed by SIGSEGV after the beginning of the output.
                        short += 1
                    else:
                        n = next((k for k, (a, b) in enumerate(zip(want_out, out)) if a != b), min(len(out), len(want_out)))
                        problems.append(f"status {status:#x}, output {out[max(n - 30, 0):n + 60]!r}; in the model "
                                        f"{want_status}, {want_out[max(n - 30, 0):n + 60]!r}")
                if problems:
                    wrong += 1
                    for p in problems[:6]:
                        print(f"{name} with stack {stack or 'default'} on {info.get('kernel', kernel)}: {p}")
            bad += wrong
            names = sorted({n for f in facts for n in f[3]})
            closest = min(facts, key=lambda f: f[1] - f[2], default=None)
            print(f"Linux {info.get('kernel', Path(kernel).name)}, pages of {page} bytes, {cpu}: {len(plan)} runs, "
                  f"{same} with the result of the model, {short} with the beginning of the output and SIGSEGV, "
                  f"{refused} not started by the kernel since the stack limit is too small for it, "
                  f"{wrong} with a problem{'' if info.get('done') else '; THE RUNNER DID NOT FINISH'}")
            if closest:
                print(f"  first state as assumed in {len(facts)} processes; other mappings: {', '.join(names) or 'none'}; "
                      f"least room below a stack: {closest[1]} bytes for a margin of {closest[2]}")
            print(f"  {calls} system calls, all of them write, read or exit_group; after each of them the flags and all "
                  f"registers but X0 are as before (X7 is not visible)" if not wrong else f"  {calls} system calls")
            if hidden:
                print(f"  bits of PSTATE that system calls changed and the model does not have: {hidden:#x}")
            if where:
                print(f"  {where} processes that SIGSEGV ended: each fault is an access to one of the bytes of the margin "
                      f"below the stack, or to address 0")
            if small and os.environ.get("MODEL"):
                equal, faults, begun, differ = model(work, small)
                for line in differ:
                    print(line)
                print(f"  the Lean model with the bytes of stack that the kernel gave, {len(small)} runs with a small limit: "
                      f"{equal} write the same bytes and end with the same status, {faults} write the same bytes and then "
                      f"fault where Linux sent SIGSEGV, {begun} write the beginning up to the limit of steps, "
                      f"{len(differ)} differ")
                bad += len(differ)
            bad += 0 if info.get("done") else 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
