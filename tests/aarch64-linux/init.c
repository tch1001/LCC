/* The first process of a Linux system that only runs test programs, for
   tests/aarch64-linux.py. It needs no C library: clang compiles it for AArch64
   and lld links it.

   /list has one line for each run: the name of a program in /t, the number of
   bytes of its stack limit (0: leave it), and the seconds it may take. Each
   program is started under ptrace, so that it stops when the kernel has made
   its process and before its first instruction. At this point the runner prints
   the registers and the memory map, and compares the memory of the segments
   with the file. Then the program runs from one system call to the next, and
   the runner compares the registers before and after each call. The output
   of the program comes through a pipe and is printed in hexadecimal, and its
   wait status follows.

   Every line that the runner prints starts with "@@". */

typedef unsigned long u64;
typedef long i64;
typedef unsigned char u8;
typedef unsigned int u32;

static i64 sys(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f)
{
  register i64 x8 __asm__("x8") = n;
  register i64 x0 __asm__("x0") = a;
  register i64 x1 __asm__("x1") = b;
  register i64 x2 __asm__("x2") = c;
  register i64 x3 __asm__("x3") = d;
  register i64 x4 __asm__("x4") = e;
  register i64 x5 __asm__("x5") = f;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory", "cc");
  return x0;
}

enum { DUP3 = 24, MKDIRAT = 34, MOUNT = 40, OPENAT = 56, CLOSE = 57, FCNTL = 25, PIPE2 = 59, READ = 63, WRITE = 64, PREAD = 67,
       EXIT = 93, NANOSLEEP = 101, PTRACE = 117, KILL = 129, REBOOT = 142, SETRLIMIT = 164,
       CLONE = 220, EXECVE = 221, WAIT4 = 260 };

static char line[512];
static int used;

static void flush(void) { if (used) sys(WRITE, 1, (i64)line, used, 0, 0, 0); used = 0; }
static void put(char c) { if (used == sizeof line) flush(); line[used++] = c; }
static void text(const char *s) { while (*s) put(*s++); }
static void hex(u64 v, int digits)
{
  for (int k = digits - 1; k >= 0; k--) put("0123456789abcdef"[v >> (4 * k) & 15]);
}
static void number(u64 v)
{
  char b[24]; int n = 0;
  do b[n++] = '0' + v % 10; while (v /= 10);
  while (n) put(b[--n]);
}
static void end(void) { put('\n'); flush(); }

static int length(const char *s) { int n = 0; while (s[n]) n++; return n; }
static void join(char *out, const char *a, const char *b)
{
  while (*a) *out++ = *a++;
  while (*b) *out++ = *b++;
  *out = 0;
}

static i64 open(const char *path) { return sys(OPENAT, -100, (i64)path, 0, 0, 0, 0); }

static u8 file[1 << 16], memory[1 << 16];

/* Compare what the kernel loaded with the file: the bytes of each segment,
   and zeros after them. Large segments are sampled. */
static void compare(const char *path, i64 pid)
{
  char name[64];
  static u8 head[4096];
  i64 f = open(path);
  join(name, "/proc/", "");
  int n = length(name);
  { char b[24]; int k = 0; u64 v = pid; do b[k++] = '0' + v % 10; while (v /= 10); while (k) name[n++] = b[--k]; }
  join(name + n, "/mem", "");
  i64 m = open(name);
  if (f < 0 || m < 0 || sys(PREAD, f, (i64)head, sizeof head, 0, 0, 0) < 64) { text("@@mem unreadable"); end(); return; }
  u64 phoff = *(u64 *)(head + 32), count = *(unsigned short *)(head + 56), total = 0;
  for (u64 k = 0; k < count; k++) {
    u8 *h = head + phoff + 56 * k;
    if (*(unsigned *)h != 1) continue;
    u64 offset = *(u64 *)(h + 8), address = *(u64 *)(h + 16), stored = *(u64 *)(h + 32), size = *(u64 *)(h + 40);
    for (u64 at = 0; at < size; ) {
      u64 piece = size - at < sizeof memory ? size - at : sizeof memory;
      if (sys(PREAD, m, (i64)memory, piece, address + at, 0, 0) != (i64)piece) {
        text("@@mem differ: cannot read "); hex(address + at, 16); end(); goto out;
      }
      u64 have = at < stored ? (stored - at < piece ? stored - at : piece) : 0;
      if (have && sys(PREAD, f, (i64)file, have, offset + at, 0, 0) != (i64)have) { text("@@mem unreadable"); end(); goto out; }
      for (u64 i = 0; i < piece; i++)
        if (memory[i] != (i < have ? file[i] : 0)) {
          text("@@mem differ at "); hex(address + at + i, 16); text(" memory "); hex(memory[i], 2);
          text(" file "); hex(i < have ? file[i] : 0, 2); end(); goto out;
        }
      total += piece;
      at += piece;
      /* Of a large segment the first megabytes, the last one, and a piece of every 16 MB. */
      if (size > (32 << 20) && at >= (2 << 20) && at < size - (1 << 20)) {
        at = (at + (16 << 20)) & ~((16ul << 20) - 1);
        if (at > size - (1 << 20)) at = size - (1 << 20);
      }
    }
  }
  text("@@mem same "); number(total); end();
out:
  sys(CLOSE, f, 0, 0, 0, 0, 0);
  sys(CLOSE, m, 0, 0, 0, 0, 0);
}

static void maps(i64 pid)
{
  char name[64];
  static char buffer[1 << 15];
  join(name, "/proc/", "");
  int n = length(name);
  { char b[24]; int k = 0; u64 v = pid; do b[k++] = '0' + v % 10; while (v /= 10); while (k) name[n++] = b[--k]; }
  join(name + n, "/maps", "");
  i64 f = open(name);
  i64 got, size = 0;
  while (f >= 0 && size < (i64)sizeof buffer && (got = sys(READ, f, (i64)(buffer + size), sizeof buffer - size, 0, 0, 0)) > 0)
    size += got;
  sys(CLOSE, f, 0, 0, 0, 0, 0);
  for (i64 i = 0; i < size; ) {
    text("@@map ");
    while (i < size && buffer[i] != '\n') put(buffer[i++]);
    i++;
    end();
  }
}

/* What the program has written since the last time. */
static void relay(int from)
{
  static u8 buffer[4096];
  i64 got;
  while ((got = sys(READ, from, (i64)buffer, sizeof buffer, 0, 0, 0)) > 0)
    for (i64 i = 0; i < got; i += 64) {
      text("@@out ");
      for (i64 j = i; j < got && j < i + 64; j++) hex(buffer[j], 2);
      end();
    }
}

static void run(const char *name, u64 stack, i64 limit)
{
  char path[128], input[128];
  int pipe[2];
  i64 status = 0;
  join(path, "/t/", name);
  join(input, path, ".in");
  text("@@begin "); text(name); put(' '); number(stack); end();
  sys(PIPE2, (i64)pipe, 0, 0, 0, 0, 0);
  i64 pid = sys(CLONE, 17, 0, 0, 0, 0, 0);
  if (pid == 0) {
    char *argv[] = { path, 0 }, *envp[] = { 0 };
    u64 rlimit[2] = { stack, stack };
    i64 in = open(input);
    if (in < 0) in = open("/empty");
    sys(DUP3, in, 0, 0, 0, 0, 0);
    sys(DUP3, pipe[1], 1, 0, 0, 0, 0);
    sys(CLOSE, pipe[0], 0, 0, 0, 0, 0);
    sys(CLOSE, pipe[1], 0, 0, 0, 0, 0);
    sys(CLOSE, in, 0, 0, 0, 0, 0);
    if (stack) sys(SETRLIMIT, 3, (i64)rlimit, 0, 0, 0, 0);
    sys(PTRACE, 0, 0, 0, 0, 0, 0);
    sys(EXECVE, (i64)path, (i64)argv, (i64)envp, 0, 0, 0);
    sys(EXIT, 126, 0, 0, 0, 0, 0);
  }
  sys(CLOSE, pipe[1], 0, 0, 0, 0, 0);
  sys(WAIT4, pid, (i64)&status, 0, 0, 0, 0);
  if ((status & 0xff) == 0x7f && (status >> 8 & 0xff) != 5) {
    /* Another signal than the one after execve: the kernel could not make
       the process, for example since the stack limit is below what it needs
       itself. */
    text("@@refused "); number(status >> 8 & 0xff); end();
    sys(KILL, pid, 9, 0, 0, 0, 0);
    sys(WAIT4, pid, (i64)&status, 0, 0, 0, 0);
  } else if ((status & 0xff) == 0x7f) {
    /* Stopped after execve: the process is as the kernel made it. */
    u64 regs[34];
    struct { void *base; u64 size; } io = { regs, sizeof regs };
    sys(PTRACE, 0x4204, pid, 1, (i64)&io, 0, 0);
    text("@@regs");
    for (int k = 0; k < 34; k++) { put(' '); hex(regs[k], 16); }
    end();
    /* The floating-point registers: 32 of 128 bits, then FPSR and FPCR. */
    static u32 fp[132];
    struct { void *base; u64 size; } fpio = { fp, sizeof fp };
    if (sys(PTRACE, 0x4204, pid, 2, (i64)&fpio, 0, 0) == 0) {
      text("@@fp ");
      hex(fp[128], 8); put(' '); hex(fp[129], 8);
      end();
    }
    maps(pid);
    compare(path, pid);
    /* A second process ends the program when its time is over. */
    i64 timer = sys(CLONE, 17, 0, 0, 0, 0, 0);
    if (timer == 0) {
      i64 wait[2] = { limit, 0 };
      sys(NANOSLEEP, (i64)wait, 0, 0, 0, 0, 0);
      sys(KILL, pid, 9, 0, 0, 0, 0);
      sys(EXIT, 0, 0, 0, 0, 0, 0);
    }
    /* The program runs from one system call to the next. At the entry and at
       the exit of each call the registers are compared: the kernel may change
       X0, and the tracer cannot see X7. */
    u64 calls = 0, other = 0, changed = 0, hidden = 0, first[4] = { 0, 0, 0, 0 };
    int inside = 0;
    i64 signal = 0;
    sys(FCNTL, pipe[0], 4, 0x800, 0, 0, 0);
    sys(PTRACE, 0x4200, pid, 0, 1, 0, 0);
    for (;;) {
      sys(PTRACE, 24, pid, 0, signal, 0, 0);
      sys(WAIT4, pid, (i64)&status, 0, 0, 0, 0);
      relay(pipe[0]);
      if ((status & 0xff) != 0x7f) break;
      signal = status >> 8 & 0xff;
      if (signal != 0x85) {
        /* A signal for the program: where it is, and the address of the fault. */
        u64 at[34], info[16];
        struct { void *base; u64 size; } io3 = { at, sizeof at };
        for (int k = 0; k < 16; k++) info[k] = 0;
        sys(PTRACE, 0x4204, pid, 1, (i64)&io3, 0, 0);
        sys(PTRACE, 0x4202, pid, 0, (i64)info, 0, 0);
        text("@@signal "); number(signal); put(' '); hex(at[32], 16); put(' '); hex(info[2], 16); put(' '); hex(at[31], 16);
        end();
        continue;
      }
      signal = 0;
      u64 now[34];
      struct { void *base; u64 size; } io2 = { now, sizeof now };
      sys(PTRACE, 0x4204, pid, 1, (i64)&io2, 0, 0);
      if (!inside) {
        calls++;
        if (now[8] != 63 && now[8] != 64 && now[8] != 94) other++;
        for (int k = 0; k < 34; k++) regs[k] = now[k];
      } else {
        /* Of PSTATE the model has the four flags. The other bits are
           collected: a program cannot see them without other instructions. */
        hidden |= (now[33] ^ regs[33]) & 0x0fffffff;
        now[33] &= 0xf0000000; regs[33] &= 0xf0000000;
        for (int k = 1; k < 34; k++)
          if (k != 7 && now[k] != regs[k] && !changed++) {
            first[0] = regs[8]; first[1] = k; first[2] = regs[k]; first[3] = now[k];
          }
      }
      inside = !inside;
    }
    sys(KILL, timer, 9, 0, 0, 0, 0);
    sys(WAIT4, timer, 0, 0, 0, 0, 0);
    if ((status & 0x7f) == 9) { text("@@timeout"); end(); }
    text("@@calls "); number(calls); put(' '); number(other); put(' '); number(changed);
    for (int k = 0; k < 4; k++) { put(' '); hex(first[k], 16); }
    put(' '); hex(hidden, 8);
    end();
  }
  sys(CLOSE, pipe[0], 0, 0, 0, 0, 0);
  text("@@end "); text(name); put(' '); number(stack); text(" status="); hex(status, 8); end();
}

static u64 decimal(char **p)
{
  u64 v = 0;
  while (**p == ' ') ++*p;
  while (**p >= '0' && **p <= '9') v = 10 * v + (*(*p)++ - '0');
  return v;
}

void _start(void)
{
  static char list[1 << 16];
  static u64 auxv[64];
  sys(MKDIRAT, -100, (i64)"/proc", 0755, 0, 0, 0);
  sys(MOUNT, (i64)"proc", (i64)"/proc", (i64)"proc", 0, 0, 0);
  i64 f = open("/proc/self/auxv");
  i64 n = sys(READ, f, (i64)auxv, sizeof auxv, 0, 0, 0);
  sys(CLOSE, f, 0, 0, 0, 0, 0);
  for (i64 k = 0; k + 1 < n / 8; k += 2)
    if (auxv[k] == 6) { text("@@page "); number(auxv[k + 1]); end(); }
  f = open("/proc/sys/kernel/osrelease");
  n = sys(READ, f, (i64)list, 100, 0, 0, 0);
  sys(CLOSE, f, 0, 0, 0, 0, 0);
  text("@@kernel ");
  for (i64 k = 0; k < n && list[k] != '\n'; k++) put(list[k]);
  end();
  f = open("/list");
  n = sys(READ, f, (i64)list, sizeof list - 1, 0, 0, 0);
  sys(CLOSE, f, 0, 0, 0, 0, 0);
  list[n < 0 ? 0 : n] = 0;
  for (char *p = list; *p; ) {
    char name[100];
    int k = 0;
    while (*p && *p != ' ' && *p != '\n') name[k++] = *p++;
    name[k] = 0;
    u64 stack = decimal(&p), limit = decimal(&p);
    while (*p && *p != '\n') p++;
    if (*p) p++;
    if (k) run(name, stack, limit);
  }
  text("@@done"); end();
  sys(REBOOT, 0xfee1dead, 672274793, 0x4321fedc, 0, 0, 0);
  for (;;) ;
}
