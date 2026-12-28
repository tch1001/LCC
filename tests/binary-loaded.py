# The premise `Loaded` of LCC/X86/Binary/Calls/Loader.lean against a real
# process: run an image to the first instruction of main under gdb, with a
# random load bias, and compare the memory of its PT_LOAD segments with what
# the definition says. The expected bytes come from the Lean definition
# itself: the program named by the environment variable EXPECTED is
# tests/BinaryLoaded.lean, which prints `Loaded.expected`. This program
# computes them a second time by hand, and the two have to agree. Which
# addresses are settled is decided here, and more are checked than the
# definition claims: every byte of the segments that are not writable, and
# in the writable ones every object symbol of the symbol table, not only the
# variables of the program. Places under a relocation other than
# R_X86_64_RELATIVE are free, as in the definition. It also checks the
# premises on registers at that point: RSP is 8 modulo 16, there are 8 MiB
# between the stack pointer and the segments, the direction flag is clear and
# MXCSR is 0x1f80. And it reads the start-up code off the file: the entry
# point has the instructions of glibc's _start, which pass the address of the
# symbol main to __libc_start_main.
# With --all every byte of every segment is compared, which is not what the
# definition says and fails: the dynamic loader changes the dynamic section
# and the table at DT_PLTGOT. This is the control that the comparison can fail.
# usage: python3 -I binary-loaded.py [--all] IMAGE...
import os, subprocess, sys, tempfile

everything = sys.argv[1:2] == ['--all']
images = sys.argv[2:] if everything else sys.argv[1:]

def check(exe):
    b = open(exe, 'rb').read()
    def w(o, n): return int.from_bytes(b[o:o+n], 'little')
    phoff, phnum = w(32, 8), w(56, 2)
    segs, dyn = [], None
    for i in range(phnum):
        p = phoff + 56*i
        kind, flags, off, addr, filed, size = w(p, 4), w(p+4, 4), w(p+8, 8), w(p+16, 8), w(p+32, 8), w(p+40, 8)
        if kind == 1: segs.append((flags, off, addr, filed, size))
        if kind == 2: dyn = (off, filed)
    def fbyte(a):
        for flags, off, addr, filed, size in segs:
            if addr <= a < addr + size:
                return b[off + a - addr] if a < addr + filed else 0
        return 0
    def lword(a): return int.from_bytes(bytes(fbyte(a+i) for i in range(8)), 'little')
    tags = {}
    if dyn:
        for i in range(dyn[1]//16):
            t, v = w(dyn[0]+16*i, 8), w(dyn[0]+16*i+8, 8)
            if t == 0: break
            tags.setdefault(t, v)
    cover = {}
    for ta, tn in ((7, 8), (23, 2)):                       # DT_RELA, DT_JMPREL
        if ta in tags and tn in tags:
            for i in range(tags[tn]//24):
                a = tags[ta] + 24*i
                r = (lword(a+8) % 2**32, lword(a), lword(a+16), lword(a+8) >> 32)
                for k in range(8): cover.setdefault(r[1]+k, r)
    # the symbol table: main, and the object symbols
    shoff, shentsize, shnum = w(40, 8), w(58, 2), w(60, 2)
    secs = [(w(shoff+shentsize*i+4, 4), w(shoff+shentsize*i+24, 8), w(shoff+shentsize*i+32, 8), w(shoff+shentsize*i+40, 4))
            for i in range(shnum)]
    main, objects = None, []
    for typ, off, size, link in secs:
        if typ != 2: continue
        strtab = secs[link][1]
        for j in range(size//24):
            e = off + 24*j
            name = b[strtab+w(e, 4):b.index(b'\0', strtab+w(e, 4))].decode()
            if name == 'main': main = w(e+8, 8)
            if w(e+4, 1) % 16 == 1 and w(e+6, 2) != 0 and w(e+16, 8) != 0: objects.append((w(e+8, 8), w(e+16, 8)))
    if main is None: return 'no symbol main'
    # The start-up code, read off the file: at the entry point are the
    # instructions of glibc's _start, which put the address of main into RDI
    # and call __libc_start_main through a word that the loader fills.
    entry = w(24, 8)
    code = bytes(fbyte(entry+i) for i in range(38))
    if code[:24] != bytes.fromhex('f30f1efa31ed4989d15e4889e24883e4f050544531c031c9'):
        return 'the code at the entry point is not the known _start'
    if code[24:27] == bytes.fromhex('488d3d'):             # lea rel32(%rip), %rdi
        passed = entry + 31 + int.from_bytes(code[27:31], 'little', signed=True)
    elif code[24:27] == bytes.fromhex('48c7c7'):           # mov $imm32, %rdi
        passed = int.from_bytes(code[27:31], 'little')
    else:
        return '_start does not load RDI as expected'
    if passed != main: return '_start passes 0x%x, main is at 0x%x' % (passed, main)
    if code[31:33] != b'\xff\x15' or code[37] != 0xf4: return '_start does not call through a word'
    slot = cover.get(entry + 37 + int.from_bytes(code[33:37], 'little', signed=True))
    if slot is None or slot[0] != 6 or 5 not in tags or 6 not in tags: return 'the word that _start calls through has no GLOB_DAT relocation'
    at = tags[5] + lword(tags[6] + 24*slot[3]) % 2**32
    called = b''
    while fbyte(at) != 0:
        called += bytes([fbyte(at)]); at += 1
    if called != b'__libc_start_main': return '_start calls %r' % called
    work = tempfile.mkdtemp()
    script = os.path.join(work, 'dump.py')
    with open(script, 'w') as f:
        f.write('import gdb\n'
                'bias = int(gdb.parse_and_eval("$pc")) - %d\n'
                'state = [bias] + [int(gdb.parse_and_eval(r)) for r in ("(unsigned long)$rsp", "$eflags", "$mxcsr")]\n'
                'open(%r, "w").write(" ".join(map(str, state)))\n' % (main, os.path.join(work, 'bias')))
        for k, (flags, off, addr, filed, size) in enumerate(segs):
            f.write('open(%r, "wb").write(bytes(gdb.selected_inferior().read_memory(bias + %d, %d)))\n'
                    % (os.path.join(work, 'seg%d' % k), addr, size))
    # `break main` may stop behind the first instructions, so the process is
    # stopped at its first instruction, where the file is mapped, and the
    # breakpoint is set at the address of main itself.
    cmds = ['set pagination off', 'set confirm off', 'set disable-randomization off',
            'starti', 'break *main', 'continue', 'source ' + script]
    gdb = ['gdb', '-q', '-nx', '-batch']
    for c in cmds: gdb += ['-ex', c]
    subprocess.run(gdb + [exe], capture_output=True, stdin=subprocess.DEVNULL)
    try:
        bias, rsp, eflags, mxcsr = map(int, open(os.path.join(work, 'bias')).read().split())
    except OSError:
        return 'gdb did not reach main'
    if w(16, 2) == 2 and bias != 0: return 'ET_EXEC at bias %d' % bias
    if bias % 4096 != 0: return 'not stopped at main: bias 0x%x' % bias
    # The other premises about the first state: the stack pointer is 8 modulo
    # 16 and above all segments with 8 MiB between, the direction flag is
    # clear, and MXCSR has its default value.
    if rsp % 16 != 8: return 'RSP is %d modulo 16' % (rsp % 16)
    if any(rsp - 8388600 < bias + addr + size for flags, off, addr, filed, size in segs): return 'a segment near the stack'
    if eflags // 1024 % 2 != 0: return 'direction flag set'
    if mxcsr != 0x1f80: return 'MXCSR is 0x%x' % mxcsr
    lean = None
    if os.environ.get('EXPECTED'):
        out = subprocess.run([os.environ['EXPECTED'], exe, str(bias)], capture_output=True, text=True).stdout.split('\n')
        lean = [(tuple(map(int, out[2*k].split()[1:])), out[2*k+1]) for k in range(len(out)//2)]
        if [x[0] for x in lean] != [(addr, size, flags) for flags, off, addr, filed, size in segs]:
            return 'the segments of the Lean definition are others'
    settled = free = bad = 0
    first = ''
    for k, (flags, off, addr, filed, size) in enumerate(segs):
        m = open(os.path.join(work, 'seg%d' % k), 'rb').read()
        if len(m) != size: return 'segment %d not readable' % k
        if lean:
            for a in range(addr, addr+size):
                r = cover.get(a)
                mine = '%02x' % fbyte(a) if r is None else '%02x' % (((bias + r[2]) >> (8*(a - r[1]))) & 255) if r[0] == 8 else '--'
                if lean[k][1][2*(a-addr):2*(a-addr)+2] != mine:
                    return 'the Lean definition says %s at 0x%x, this program %s' % (lean[k][1][2*(a-addr):2*(a-addr)+2], a, mine)
        for a in range(addr, addr+size):
            if not everything and flags // 2 % 2 != 0 and not any(s <= a < s + n for s, n in objects): continue
            r = cover.get(a)
            if r is None: want = fbyte(a)
            elif r[0] == 8: want = ((bias + r[2]) >> (8*(a - r[1]))) & 255
            else:
                free += 1
                continue
            settled += 1
            if m[a-addr] != want:
                bad += 1
                first = first or ' first at 0x%x: memory %02x, file %02x' % (a, m[a-addr], want)
    for f in os.listdir(work): os.remove(os.path.join(work, f))
    os.rmdir(work)
    return '%s bias 0x%x: %d bytes as the file says, %d under other relocations, %d different%s' % (
        'ET_EXEC' if w(16, 2) == 2 else 'PIE', bias, settled - bad, free, bad, first), bad

status = 0
for exe in images:
    r = check(exe)
    if isinstance(r, str):
        print('%s: %s' % (os.path.basename(exe), r)); status = 1
    else:
        print('%s: %s' % (os.path.basename(exe), r[0]))
        if r[1]: status = 1
sys.exit(status)
