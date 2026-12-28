/- Run with lake env lean tests/ARMHosted.lean -/
import LCC.ARM.Machine.HostedExecutable

namespace LCC.ARM.HostedTests

open Smallstep A32

/-! ## The code of `putchar` and `getchar`, as LLVM writes it -/

def words (l : List Item) : List Word := l.map Item.word

#guard words (routine 4 1 0x12345678) ==
  [0xe59f1030,   -- ldr r1, [pc, #48]
   0xe5d13000,   -- ldrb r3, [r1]
   0xe5c10000,   -- strb r0, [r1]
   0xe1a0c007,   -- mov r12, r7
   0xe3a07004,   -- mov r7, #4
   0xe3a00001,   -- mov r0, #1
   0xe3a02001,   -- mov r2, #1
   0xef000000,   -- svc #0
   0xe3500001,   -- cmp r0, #1
   0x05d10000,   -- ldrbeq r0, [r1]
   0x13e00000,   -- mvnne r0, #0
   0xe5c13000,   -- strb r3, [r1]
   0xe1a0700c,   -- mov r7, r12
   0xe12fff1e,   -- bx lr
   0x12345678]
#guard ((words (routine 3 0 0)).drop 4).take 2 == [0xe3a07003, 0xe3a00000]   -- mov r7, #3; mov r0, #0
/- `putchar` and `getchar` with their types, and nothing else. -/
#guard request "putchar" Service.putchar.sg == some (4, 1)
#guard request "getchar" Service.getchar.sg == some (3, 0)
#guard request "putchar" Service.getchar.sg == none
#guard request "puts" Service.putchar.sg == none

/-! ## Processes -/

def configs : List Config :=
  [⟨.armv7a, false, .hardfloat, false, by decide⟩, ⟨.armv7a, false, .eabi, false, by decide⟩,
   ⟨.armv6, false, .hardfloat, false, by decide⟩, ⟨.armv6, false, .eabi, false, by decide⟩]

def source (o : Pipeline.Options) (text : String) : Except String (Pipeline.Source o.cfg) :=
  match Pipeline.parse o "test.i" text with
  | .error lines => .error ("\n".intercalate lines)
  | .ok (unit,_) => .ok unit

/-- The first state that Linux makes for a file, with garbage in the registers. -/
def boot (f : ByteArray) : Option MState :=
  (Elf.parse f).map fun e =>
    let mem : A32.Table := e.segments.foldl (init := ∅) fun t g => g.size.fold (init := t) fun k _ t =>
      t.insert (BitVec.ofNat 32 (g.address + k)) ((g.byte f (g.address + k)).getD 0)
    { x := upd (fun r => 0xdead0000 + r.setWidth 32) 13 0xbefff000, pc := BitVec.ofNat 32 e.entry, d := fun _ => 0x7ff8dead00000000
      flags := ⟨true, true, true, true⟩, fflags := ⟨true, true, true, true⟩, mem := look mem }

/-- Run a process to its end. The kernel writes every byte, and reads the bytes
    `given` and then the end of the input. Any other request ends the run. -/
def converse (t : Target) : Nat → MState → List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8) × Int32)
  | 0, _, _, _ => none
  | n + 1, s, given, out =>
    if fetch s = svc then
      if s.x 7 = 248 then some (out.reverse, lowByte (s.x 0))
      else if s.x 7 = 4 ∧ s.x 0 = 1 ∧ s.x 2 = 1 then converse t n (s.setR 0 1).next given (s.mem (s.x 1) :: out)
      else if s.x 7 = 3 ∧ s.x 0 = 0 ∧ s.x 2 = 1 then
        match given with
        | b :: rest => converse t n ({ s with x := upd s.x 0 1, mem := upd s.mem (s.x 1) b } : MState).next rest out
        | [] => converse t n (s.setR 0 0).next [] out
      else none
    else (advance t s).bind fun s => converse t n s given out

def bytes (text : String) : List (BitVec 8) := text.toUTF8.toList.map (·.toBitVec)

def talk (cfg : Config) (text given : String) (size : Nat := 4096) (check := true) : Except String (Option (List (BitVec 8) × Int32)) := do
  let o : Pipeline.Options := { cfg }
  let f ← Pipeline.hostedExecutable o size check (← source o text)
  return (boot f).bind fun s => converse cfg.target 20000 s (bytes given) []

def prints (text given said : String) (status : Int32) (check := true) : Bool :=
  configs.all fun cfg => (talk cfg text given 4096 check).toOption == some (some (bytes said, status))

/- Programs that ask nothing are as before. -/
#guard prints "int main(void) { return 42; }" "" "" 42
/- The input in capitals, and its length. -/
def capitals := "
int putchar(int); int getchar(void);
int main(void) {
  int c, n = 0;
  while ((c = getchar()) >= 0) { putchar(c >= 'a' && c <= 'z' ? c - 32 : c); n++; }
  putchar('0' + n);
  return n;
}"
#guard prints capitals "ab c" "AB C4" 4
#guard prints capitals "" "0" 0
/- `putchar` writes one byte and returns it; at the end of the input `getchar` is -1. -/
#guard prints "int putchar(int); int getchar(void); int main(void) { return putchar(300) + (getchar() == -1); }" "" "," 45
/- The registers that a call must keep, and a number through the cell that both functions use. -/
#guard prints "
int putchar(int); int getchar(void);
static int digits(unsigned n, int a, int b, int c, int d, int e) {
  int k = 0;
  char text[10];
  do { text[k++] = '0' + n % 10; n /= 10; } while (n);
  while (k) putchar(text[--k]);
  putchar(a + b + c + d + e);
  return a * b + c * d + e;
}
int main(void) { int c = getchar(); return digits(4000000000u + c, 10, 4, 3, 8, 7) + getchar(); }" "AB" "4000000065 " 137
/- Recursion needs the unchecked form. -/
#guard prints "
int putchar(int);
static void number(unsigned n) { if (n >= 10) number(n / 10); putchar('0' + n % 10); }
int main(void) { number(1234567); return 0; }" "" "1234567" 0 false
/- Other types are other functions, which are not there. -/
#guard configs.all fun cfg => !(talk cfg "void putchar(int); int main(void) { putchar(1); return 0; }" "").isOk
#guard configs.all fun cfg => !(talk cfg "extern int puts(const char *); int main(void) { return puts(\"x\"); }" "").isOk
/- Without the two functions a file has no code that asks. -/
#guard configs.all fun cfg => !(Pipeline.executable { cfg } 4096 true =<< source { cfg } capitals).isOk

/- Several files. -/
def link (cfg : Config) (texts : List String) (given : String) : Except String (Option (List (BitVec 8) × Int32)) := do
  let o : Pipeline.Options := { cfg }
  match Pipeline.Units.parseAll o {} (texts.map ("test.i", ·)) with
  | .ok (s :: l, _) => return (boot (← Pipeline.Units.hostedExecutable o 4096 (.add s l))).bind fun s => converse cfg.target 20000 s (bytes given) []
  | _ => throw "front end"
def units : List String :=
  ["int putchar(int); void say(const char *s) { while (*s) putchar(*s++); }",
   "int getchar(void); void say(const char *); int main(void) { say(\"in: \"); return getchar(); }"]
#guard configs.all fun cfg => units.permutations.all fun l => (link cfg l "x").toOption == some (some (bytes "in: ", 120))

/- Linux can start the files: their segments are apart and end below the stack, whose top is 2^32 - 8, so a first state exists. -/
#guard configs.all fun cfg => (Pipeline.hostedExecutable { cfg } 4096 true =<< source { cfg } capitals).toOption.any (Elf.startable · 4096)
#guard !Elf.startable (ByteArray.mk #[1, 2, 3]) 4096
/- Half of the address space as stack is accepted, and the file can be started
   with it. A stack that does not fit above the program is refused, and a
   file that was written for a small stack has no first state with that one. -/
#guard configs.all fun cfg =>
  (Pipeline.hostedExecutable { cfg } (2 ^ 31) true =<< source { cfg } capitals).toOption.any (Elf.startable · (2 ^ 31))
#guard configs.all fun cfg => !(Pipeline.hostedExecutable { cfg } (2 ^ 32 - 2 ^ 17) true =<< source { cfg } capitals).isOk
#guard configs.all fun cfg =>
  (Pipeline.hostedExecutable { cfg } 4096 true =<< source { cfg } capitals).toOption.any (!Elf.startable · (2 ^ 32 - 2 ^ 17))

/-! ## Volatile accesses -/

/- The objects of a function are memory, whatever their type says: bytes,
   halfwords, words and floats through a volatile type. -/
#guard prints "
int putchar(int);
int main(void) {
  volatile int a = 40; volatile unsigned char b = 250; volatile short c = -3; volatile signed char e = -100;
  volatile unsigned short u = 65535; volatile float f = 1.5f; volatile double d = 2.25;
  a += 2; b += 10; c *= 2; e -= 100; u += 3; f += f; d *= 4;
  putchar('0' + (int)f); putchar('0' + (int)d); putchar('0' + u);
  return a + b + c + e;
}" "" "392" 96
/- A 64-bit integer through a volatile type is two words, also when a result register is the base. -/
#guard prints "
int putchar(int);
static long long twice(volatile long long *p) { *p += *p; return *p; }
int main(void) {
  volatile long long a = 0x100000003LL; volatile unsigned long long b = 0xfffffffffLL;
  a += 5; b <<= 4;
  putchar('0' + (int)(a >> 32)); putchar('0' + (int)(b >> 36));
  int x = (int)a, y = (int)(twice(&a) >> 32);
  return x + y + (int)(b & 0xff);
}" "" "1?" 250
/- A volatile global variable is a device in CompCert C, and a process has none. -/
def device := "
int putchar(int);
volatile int ticks = 7; volatile unsigned char flag = 1;
int main(void) { flag = 2; ticks = ticks + flag; putchar('0' + ticks); return ticks; }"
#guard configs.all fun cfg => !(talk cfg device "").isOk
/- The same text with these variables as memory is another program, which has an executable. -/
def settledTalk (cfg : Config) (text given : String) : Except String (Option (List (BitVec 8) × Int32)) := do
  let o : Pipeline.Options := { cfg }
  let f ← Pipeline.hostedExecutable o 4096 true (← source o text).settled
  return (boot f).bind fun s => converse cfg.target 20000 s (bytes given) []
#guard configs.all fun cfg => (settledTalk cfg device "").toOption == some (some (bytes "9", 9))
#guard configs.all fun cfg => (source { cfg } device).toOption.any fun s => s.unsettled && !s.settled.unsettled
#guard configs.all fun cfg => (source { cfg } capitals).toOption.any fun s => !s.unsettled
/- The same for several files: refused as they are, linked and run as settled units. -/
def devices : List String :=
  ["volatile int ticks = 7; int bump(void) { ticks = ticks + 2; return ticks; }",
   "int putchar(int); int bump(void); extern volatile int ticks; int main(void) { putchar('0' + bump()); return ticks; }"]
def linkSettled (cfg : Config) (texts : List String) : Except String (Option (List (BitVec 8) × Int32)) := do
  let o : Pipeline.Options := { cfg }
  match Pipeline.Units.parseAll o {} (texts.map ("test.i", ·)) with
  | .ok (s :: l, _) =>
    let all := Pipeline.Units.add s l
    if !all.unsettled || all.settled.unsettled then throw "settled"
    return (boot (← Pipeline.Units.hostedExecutable o 4096 all.settled)).bind fun s => converse cfg.target 20000 s [] []
  | _ => throw "front end"
#guard configs.all fun cfg => devices.permutations.all fun l => !(link cfg l "").isOk
#guard configs.all fun cfg => devices.permutations.all fun l => (linkSettled cfg l).toOption == some (some (bytes "9", 9))
/- A volatile variable that the program does not use is no obstacle. -/
#guard prints "static volatile int unused = 1; int main(void) { return 3; }" "" "" 3

/-! ## Builtins -/

/- The builtins that have a meaning in CompCert C are instructions in the
   file, and the process computes with them what C says. -/
def builtins := "
unsigned short s = 0x1234; unsigned u = 0x12345678; unsigned long long q = 0x0123456789abcdefULL;
double d = -12.5; float f = -3.5f; double r = 81.0; int c = 3;
struct block { char bytes[128]; } a, b;
int main(void) {
  int ok = 0;
  if (__builtin_bswap16(s) == 0x3412) ok += 1;
  if (__builtin_bswap32(u) == 0x78563412u) ok += 2;
  if (__builtin_bswap64(q) == 0xefcdab8967452301ULL) ok += 4;
  if (__builtin_fabs(d) == 12.5) ok += 8;
  if (__builtin_fabsf(f) == 3.5f) ok += 16;
  if (__builtin_fsqrt(r) == 9.0) ok += 32;
  if (__builtin_sel(c, 11, 22) == 11 && __builtin_sel(c - 3, -9LL, 13LL) == 13LL) ok += 64;
  b.bytes[100] = 5; b.bytes[119] = 7; b.bytes[120] = 9;
  __builtin_memcpy_aligned(a.bytes, b.bytes, 120, 8);
  if (a.bytes[100] == 5 && a.bytes[119] == 7 && a.bytes[120] == 0) ok += 128;
  return ok;
}"
#guard prints builtins "" "" 255

/- The builtins that CompCert gives no meaning are refused, and for that
   reason: no words are written for an instruction that the theorem says
   nothing about. -/
def wordless (cfg : Config) (text : String) : Bool :=
  match talk cfg text "" with
  | .error e => e == "the program has instructions without machine code, or is too large"
  | .ok _ => false
#guard configs.all fun cfg =>
  ["clz", "ctz", "clzl", "ctzl", "clzll", "ctzll"].all fun name =>
    wordless cfg s!"unsigned long long g = 0x1234; int main(void) \{ return __builtin_{name}(g); }"
#guard configs.all fun cfg => wordless cfg "int g = 3; int main(void) { __builtin_membar(); return g; }"
#guard configs.all fun cfg => !wordless cfg "int g = 3; int main(void) { return g; }"

/-! ## Axioms -/

/-- info: 'LCC.ARM.A32.Elf.started_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Elf.started_exists
/-- info: 'LCC.ARM.A32.Elf.started_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Elf.started_room
/-- info: 'LCC.ARM.Pipeline.hosted_startable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.hosted_startable
/-- info: 'LCC.ARM.Pipeline.Units.hosted_startable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.hosted_startable
/-- info: 'LCC.ARM.Pipeline.hosted_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.hosted_process
/-- info: 'LCC.ARM.Pipeline.Units.hosted_process' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.hosted_process
/-- info: 'LCC.ARM.A32.volatile_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms volatile_step
/-- info: 'LCC.ARM.A32.long_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms long_load
/-- info: 'LCC.ARM.A32.long_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms long_store
/-- info: 'LCC.ARM.A32.calm_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms calm_ok
/-- info: 'LCC.ARM.Pipeline.settle_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.settle_same
/-- info: 'LCC.ARM.Pipeline.settle_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.settle_settled

/-- info: 'LCC.ARM.Events.hosted_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Events.hosted_ok
/-- info: 'LCC.ARM.Upper.hosted_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Upper.hosted_agree
/-- info: 'LCC.ARM.A32.ask_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ask_walk
/-- info: 'LCC.ARM.A32.back_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms back_walk
/-- info: 'LCC.ARM.A32.put_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put_request
/-- info: 'LCC.ARM.A32.get_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_request
/-- info: 'LCC.ARM.A32.hosted_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hosted_faithful
/-- info: 'LCC.ARM.A32.narrow_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_backward
/-- info: 'LCC.ARM.A32.served_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms served_backward
/-- info: 'LCC.ARM.A32.served_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms served_determinate
/-- info: 'LCC.ARM.A32.conversing_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conversing_backward
/-- info: 'LCC.ARM.A32.loadHosted_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loadHosted_launch
/-- info: 'LCC.ARM.A32.loadHosted_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loadHosted_supplied
/-- info: 'LCC.ARM.Pipeline.served_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.served_correct
/-- info: 'LCC.ARM.Pipeline.hosted_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.hosted_correct
/-- info: 'LCC.ARM.Pipeline.hosted_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.hosted_runnable
/-- info: 'LCC.ARM.Pipeline.hosted_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.hosted_safe
/-- info: 'LCC.ARM.Pipeline.Units.hosted_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.hosted_correct
/-- info: 'LCC.ARM.Pipeline.Units.hosted_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.hosted_safe

end LCC.ARM.HostedTests
