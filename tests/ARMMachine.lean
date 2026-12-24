/- Run with lake env lean tests/ARMMachine.lean -/
import LCC.ARM.Machine.Units

namespace LCC.ARM.MachineTests

open Smallstep A32

/-! ## Encodings, as LLVM writes them -/

def word (i : Inst) (c : BitVec 4 := 14) : Word := i.encode c

#guard word (.alu .add false 1 0 (.imm 0 4)) == 0xe2810004          -- add r0, r1, #4
#guard word (.alu .mov false 0 7 (.imm 0 248)) == 0xe3a070f8        -- mov r7, #248
#guard word (.alu .sub true 2 1 (.shift 3 1 5)) 1 == 0x105212a3     -- subsne r1, r2, r3, lsr #5
#guard word (.cmp false 0 (.imm 0 0)) == 0xe3500000                 -- cmp r0, #0
#guard word (.wide false 0xffff 0) == 0xe30f0fff                    -- movw r0, #65535
#guard word (.wide true 0x1234 9) == 0xe3419234                     -- movt r9, #4660
#guard word (.mul .umull 1 0 3 2) == 0xe0810392                     -- umull r0, r1, r2, r3
#guard word (.mem true false true .off 13 0 (.imm 8)) == 0xe59d0008 -- ldr r0, [sp, #8]
#guard word (.mem false false false .pre 13 14 (.imm 4)) == 0xe52de004 -- str lr, [sp, #-4]!
#guard word (.half .ldrsh true .off 1 0 (.reg 2)) == 0xe19100f2     -- ldrsh r0, [r1, r2]
#guard word (.jump false 14) == 0xe12fff1e                          -- bx lr
#guard word (.branch true 0xfffffe) == 0xebfffffe                   -- bl .
#guard word (.fp2 .mul true 1 0 2) == 0xee210b02                    -- vmul.f64 d0, d1, d2
#guard word (.fmem true true true 2 13 8) == 0xed9d8b02             -- vldr d8, [sp, #8]
#guard word .fflags == 0xeef1fa10                                   -- vmrs APSR_nzcv, fpscr
/- Words that the machine does not know: svc, the breakpoint and a space that is
   undefined for ever. -/
#guard [svc, 0xe1200070, 0xe7f000f0].all fun w => decode w == none

/-! ## Programs in memory -/

/- Targets with A32 code, with and without floating-point registers for
   arguments, and with and without movw. -/
def configs : List Config :=
  [⟨.armv7a, false, .hardfloat, false, by decide⟩, ⟨.armv7a, false, .eabi, false, by decide⟩,
   ⟨.armv6, false, .hardfloat, false, by decide⟩, ⟨.armv6, false, .eabi, false, by decide⟩]

def source (o : Pipeline.Options) (text : String) : Except String (Pipeline.Source o.cfg) :=
  match Pipeline.parse o "test.i" text with
  | .error lines => .error ("\n".intercalate lines)
  | .ok (unit,_) => .ok unit

/-- The same registers, but quick to read after many changes. -/
def compact (s : MState) : MState :=
  let x := Array.ofFn fun i : Fin 16 => s.x (BitVec.ofNat 4 i)
  let d := Array.ofFn fun i : Fin 16 => s.d (BitVec.ofNat 4 i)
  { s with x := fun r => x[r.toNat]!, d := fun r => d[r.toNat]! }

/-- Run words until control reaches the address zero. -/
def go (t : Target) : Nat → MState → Option Int32
  | 0, _ => none
  | n + 1, s => if s.pc = 0 then some (s.x 0) else (advance t s).bind fun s => go t n (if n % 32 = 0 then compact s else s)

/-- The result of `main` in an image with `size` bytes of stack. -/
def result (cfg : Config) (text : String) (size : Nat := 4096) (check := true) (steps := 20000) : Except String (Option Int32) := do
  let o : Pipeline.Options := { cfg }
  let (_, r) ← Pipeline.image o size check (← source o text)
  return go cfg.target steps r.start

def everywhere (text : String) (n : Int32) (check := true) (steps := 20000) : Bool :=
  configs.all fun cfg => match result cfg text 4096 check steps with
    | .ok r => r == some n
    | .error _ => false

def refused (text : String) : Bool := configs.all fun cfg => !(result cfg text).isOk

#guard everywhere "int main(void) { return 42; }" 42
/- Calls with stack arguments, 64-bit pairs and constants of both kinds. -/
def mix := "
static long long far(int a, long long b, int c, double d, float e, int f, long long g) {
  return a + b * 3 - c + (long long) (int) (d * 2.5) + (int) (e / 0.25f) - f + (g >> 33);
}
int table[4] = { 3, 1, 2, -7 };
int main(void) {
  int i; long long s = 0;
  for (i = 0; i < 4; i++) s += far(table[i], 0x100000002LL * i, 5, 2.0, 1.5f, i, -1LL << 40);
  return (int) (s >> 32) * 100 + (int) s;
}"
#guard everywhere mix 1241
/- A jump table, function pointers and bytes. -/
#guard everywhere "
static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int (*const ops[])(int, int) = { add, sub };
static const char text[] = \"abcdefg\";
static int f(int c) { switch (c) { case 'a': return 1; case 'b': return 5; case 'c': return 2; case 'd': return 9;
                                   case 'e': return 7; case 'f': return 3; default: return 0; } }
int main(void) { int i, s = 0; for (i = 0; text[i]; i++) s = ops[i & 1](s, f(text[i])) * 2; return s; }" (-228)
/- Division by a variable, with every sign and the largest numbers. -/
#guard everywhere "
static int values[6] = { -2147483647 - 1, -7, -1, 2, 1000, 2147483647 };
static unsigned f(unsigned a, unsigned b) { return a / b * 3 + a % b; }
int main(void) {
  int i, j; unsigned s = 0;
  for (i = 0; i < 6; i++) for (j = 0; j < 6; j++) {
    if (i > 0 || j != 2) s = s * 31 + values[i] / values[j] - values[i] % values[j];
    s = s * 31 + f(values[i], values[j]);
  }
  return s & 0x7fffffff;
}" 625127760
/- Operations on 64-bit integers with machine code of their own. -/
#guard everywhere "
static long long values[3] = { -0x7fffffffffffffffLL - 1, -1000000007LL, 0x100000001LL };
static long long q(long long a, long long b) { return a / b * 3 + a % b; }
static unsigned long long u(unsigned long long a, unsigned long long b) { return a / b * 3 + a % b; }
static unsigned long long s(long long a, int n) { return a << n ^ a >> n ^ (unsigned long long) a >> n; }
int main(void) {
  int i, j; unsigned long long h = 1;
  for (i = 0; i < 3; i++) {
    for (j = 1; j < 3; j++) h = h * 31 + q(values[i], values[j]) + u(values[i], values[j]);
    h = h * 31 + s(values[i], 5) + s(values[i], 32) + s(values[i], 63) + values[i] / 1000 + (unsigned long long) values[i] / 1000;
  }
  return (h ^ h >> 32) & 0x7fffffff;
}" 1081255921 true 100000
/- Conversions to 64-bit integers, in both calling conventions. -/
#guard everywhere "
static long long f(double x) { return x; }
static unsigned long long g(double x) { return x; }
int main(void) { return (f(-4294967298.75) == -4294967298LL) + 2 * (f(2.5) == 2) + 4 * (g(18446744073709549568.0) >> 11 == 0x1fffffffffffffULL) + 8 * (g(-0.5) == 0); }" 15
/- Conversions of 64-bit integers. The one to single precision is wrong if
   it goes through double precision with a rounding there. -/
#guard everywhere "
static double d(long long x) { return x; }
static float f(unsigned long long x) { return x; }
int main(void) { union { float f; int n; } u; u.f = f(0x1000001000000001ULL); return (d(-3) == -3.0) + u.n; }" 1568669698
/- Recursion needs the unchecked form. -/
def fib := "int fib(int n) { return n < 2 ? n : fib(n-1) + fib(n-2); } int main(void) { return fib(6); }"
#guard everywhere fib 8 false
#guard refused fib
/- Processors that divide in the integer unit have only Thumb code. -/
#guard !(result ⟨.armv7m, false, .hardfloat, true, by decide⟩ "int main(void) { return 0; }").isOk
/- Nothing outside of the program is there. -/
#guard refused "extern int puts(const char *); int main(void) { return puts(\"x\"); }"
#guard refused "extern double sin(double); int main(void) { return sin(2.0); }"
/- Volatile accesses are events, for which the machine has no code yet. -/
#guard refused "volatile int x; int main(void) { return x; }"

/-! ## Executables -/

/-- The first state that Linux makes for a file, with garbage in the registers. -/
def boot (f : ByteArray) : Option MState :=
  (Elf.parse f).map fun e =>
    let mem : A32.Table := e.segments.foldl (init := ∅) fun t g => g.size.fold (init := t) fun k _ t =>
      t.insert (BitVec.ofNat 32 (g.address + k)) ((g.byte f (g.address + k)).getD 0)
    { x := upd (fun r => 0xdead0000 + r.setWidth 32) 13 0xbefff000, pc := BitVec.ofNat 32 e.entry, d := fun _ => 0x7ff8dead00000000
      flags := ⟨true, true, true, true⟩, fflags := ⟨true, true, true, true⟩, mem := look mem }

/-- Run a process to its end. -/
def status? (t : Target) : Nat → MState → Option Int32
  | 0, _ => none
  | n + 1, s => if fetch s = svc then (if s.x 7 = 248 then some (lowByte (s.x 0)) else none) else (advance t s).bind (status? t n)

def exit (cfg : Config) (text : String) (size : Nat := 4096) (check := true) : Except String (Option Int32) := do
  let o : Pipeline.Options := { cfg }
  let f ← Pipeline.executable o size check (← source o text)
  return (boot f).bind (status? cfg.target 20000)

#guard configs.all fun cfg => (exit cfg mix).toOption == some (some (1241 % 256))
#guard configs.all fun cfg => (exit cfg fib 4096 false).toOption == some (some 8)
/- Variables without an initial value are not in the file, and are zero. -/
#guard configs.all fun cfg => (exit cfg "int big[50]; int x = 5; int main(void) { big[49] += x; return big[49] - 6; }").toOption == some (some 255)
/- Neither big-endian nor Thumb. -/
#guard !(exit ⟨.armv7a, true, .hardfloat, false, by decide⟩ "int main(void) { return 0; }").isOk
#guard !(exit ⟨.armv7a, false, .hardfloat, true, by decide⟩ "int main(void) { return 0; }").isOk

/- Several files. Each has a private `n`; `g` is private in one file and not in
   the others. -/
def link (cfg : Config) (texts : List String) : Except String (Option Int32) := do
  let o : Pipeline.Options := { cfg }
  match Pipeline.Units.parseAll o {} (texts.map ("test.i", ·)) with
  | .ok (s :: l, _) => return (boot (← Pipeline.Units.executable o 4096 (.add s l))).bind (status? cfg.target 20000)
  | _ => throw "front end"
def units : List String :=
  ["extern int x[2]; int f(int); int g(int); static int n = 1; int main(void) { return f(x[1]) + g(n); }",
   "static int g(int n) { return n * 10; } static const int n = 2; int f(int x) { return g(x) + n; }",
   "static int n(int a) { return a + 4; } int x[2] = { 5, 6 }; int g(int a) { return n(a) + 7; }"]
#guard configs.all fun cfg => units.permutations.all fun l => (link cfg l).toOption == some (some 74)
/- A definition is missing, or there are two, or the types differ. For C that
   is so without the size of an array, too. -/
#guard configs.all fun cfg => !(link cfg (units.take 2)).isOk
#guard configs.all fun cfg => !(link cfg (units ++ ["int f(int x) { return x; }"])).isOk
#guard configs.all fun cfg => !(link cfg ["extern char x; int main(void) { return x; }", "int x = 1;"]).isOk
#guard configs.all fun cfg => !(link cfg ["extern int x[]; int main(void) { return x[1]; }", "int x[2];"]).isOk
#guard refused "extern int x; int main(void) { return x; }"

/- The checks on the finished file notice a change. -/
def written : Except String (Loading × ByteArray) := do
  let o : Pipeline.Options := { cfg := ⟨.armv7a, false, .hardfloat, false, by decide⟩ }
  let p ← Pipeline.code o 4096 true (← source o "int x = 5; int main(void) { return x; }")
  let r ← @Pipeline.place Elf.caller o.cfg Elf.codeStart 4096 p
  match Elf.write r with
  | some f => return (r,f)
  | none => throw "write"
def accepts (change : ByteArray → ByteArray) : Bool := match written with
  | .ok (r,f) => (Elf.startCode r.start.pc).any fun start => Elf.checkFile r start (change f)
  | .error _ => false
#guard accepts id
#guard [0, 4, 18, 24, 52, 60, 76, 148, 152, 156, 160].all fun i => !accepts fun f => f.set! i (f.get! i + 1)
/- A text segment that can be written -/
#guard !accepts fun f => f.set! 76 7

/-! ## Axioms -/

/-- info: 'LCC.ARM.A32.to_int_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms to_int_quotient
/-- info: 'LCC.ARM.A32.to_intu_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms to_intu_quotient
/-- info: 'LCC.ARM.A32.machine_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms machine_forward
/-- info: 'LCC.ARM.A32.machine_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms machine_backward
/-- info: 'LCC.ARM.A32.build_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms build_backward
/-- info: 'LCC.ARM.A32.compile_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compile_backward
/-- info: 'LCC.ARM.A32.buildUnits_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms buildUnits_backward
/-- info: 'LCC.ARM.A32.highSigned_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms highSigned_does
/-- info: 'LCC.ARM.A32.quotientSigned_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quotientSigned_does
/-- info: 'LCC.ARM.A32.remainderSigned_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remainderSigned_does
/-- info: 'LCC.ARM.A32.longToDouble_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longToDouble_does
/-- info: 'LCC.ARM.A32.longToSingle_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms longToSingle_does
/-- info: 'LCC.ARM.A32.doubleToLong_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms doubleToLong_does
/-- info: 'LCC.ARM.A32.stub_does' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stub_does
/-- info: 'LCC.ARM.A32.runtime_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runtime_faithful
/-- info: 'LCC.ARM.A32.alone_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alone_backward
/-- info: 'LCC.ARM.A32.load_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms load_loaded
/-- info: 'LCC.ARM.A32.process_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms process_backward
/-- info: 'LCC.ARM.A32.process_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms process_determinate
/-- info: 'LCC.ARM.A32.Elf.started_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Elf.started_launch
/-- info: 'LCC.ARM.Pipeline.image_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.image_correct
/-- info: 'LCC.ARM.Pipeline.image_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.image_safe
/-- info: 'LCC.ARM.Pipeline.executable_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.executable_correct
/-- info: 'LCC.ARM.Pipeline.Units.executable_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.executable_correct
/-- info: 'LCC.ARM.Pipeline.Units.executable_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.Units.executable_safe
/-- info: 'LCC.ARM.Pipeline.executable_runnable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.executable_runnable
/-- info: 'LCC.ARM.Pipeline.executable_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pipeline.executable_safe

end LCC.ARM.MachineTests
