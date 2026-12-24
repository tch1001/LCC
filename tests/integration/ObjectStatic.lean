import LCC.Driver.Integration.ObjectStatic

/-!
  Units whose expanded assembly is proved without running it. The theorem
  holds for every library of external functions. Here the typed result is
  taken from the library of the console.
-/

namespace LCC.Integration.ObjectStaticTests

open Cparser
open CSemantics.Objects (runLinked)
open CSemantics.Objects.Console (printed)

/-- Whether the static checks accept the unit. -/
private def accepted (text : String) (temps := false) : Bool := Option.isSome do
  let c ← capture {} "static.c" text
  compileStatic {} "static.c" c temps

/-- The unit passes all checks before the expansion, but not the static check. -/
private def refused (text : String) : Bool := Option.isSome do
  let c ← capture {} "static.c" text
  let _ ← compileWide {} "static.c" c
  guard (compileStatic {} "static.c" c).isNone

/-- The result and the text of an accepted unit. -/
private def prints (text : String) (steps := 512) : Option (Int × String) := do
  let c ← capture {} "static.c" text
  let _ ← compileStatic {} "static.c" c
  let (r, t) ← runLinked console.model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

private def body (s : String) : String :=
  "int printf(const char *, ...); int main(void){ " ++ s ++ " }"

#guard prints (include_str "../c/05_switch.c") |>.isSome
#guard prints (include_str "../c/07_args.c") |>.isSome
#guard prints (include_str "../c/14_strings_write.c") == some (0, "hello, world\nsecond line\n")
#guard prints (body "return printf(\"%d %u %c %s\\n\", -1, 2u, 'x', \"abc\");") == some (11, "-1 2 x abc\n")
-- Arguments in vector registers and on the stack.
#guard prints (body "printf(\"%d%d%d%d%d%d%.1f\", 1, 2, 3, 4, 5, 6, 0.5); return 0;") == some (0, "1234560.5")
#guard prints "int f(int a,int b,int c,int d,int e,int g,int h,int i){ return h*10+i; } int main(void){ return f(1,2,3,4,5,6,7,8); }"
  == some (78, "")
-- Results in vector registers.
#guard prints "double half(double x){ return x/2; } int main(void){ return (int)half(9.0); }" == some (4, "")
-- Helper functions of the compiler.
#guard prints "int main(void){ double d = 1e19; unsigned long long n = (unsigned long long)d; return n > 9223372036854775807ull; }"
  == some (1, "")

/-! Calls through pointers count as calls of every function with their type. -/

#guard prints "int f(int x){ return x+1; } int g(int x){ return x*2; } int main(void){ int (*p)(int) = f; int r = p(3); p = g; return r + p(5); }"
  == some (14, "")
/-- A function that calls itself through a pointer. -/
private def loop (result : String) :=
  "int g(int x); int (*q)(int) = g; int g(int x){ return x ? " ++ result ++ " : 7; } int main(void){ return g(3); }"
#guard refused (loop "q(x-1) + 1")
-- This one is a tail call, whose frame is gone.
#guard prints (loop "q(x-1)") == some (7, "")

/-! Recursion has no static bound. A frame must fit in the stack of 8 MiB. -/

#guard refused "int f(int n){ return n < 2 ? n : f(n-1) + f(n-2); } int main(void){ return f(5); }"
#guard refused "int main(void){ int a[2100000]; a[0] = 1; return a[0]; }"
#guard accepted "int main(void){ int a[2000000]; a[0] = 1; return a[0]; }"
#guard refused "int f(void){ int a[1100000]; a[0] = 1; return a[0]; } int main(void){ int a[1100000]; a[1] = 2; return a[1] + f(); }"

/-! Without the bound, the theorem has a second case: out of stack. -/

/-- How the expanded program ends: with a result, or at the start of a
    function without room for its frame. -/
private def follow (H : AsmexpandProof.Raw.Marks) (q : Asm.program) : Nat → Asm.State → Trace → Option (Option Int × String)
  | 0, _, _ => none
  | n+1, s@(.State rs _), t =>
    let ge := Genv.globalenv q
    let full : Bool := match rs .PC, rs (.IR .RSP) with
      | .Vptr b o, .Vptr _ sp => match Genv.find_funct_ptr ge b with
        | some (.Internal f) => match f.fn_code with
          | .Psubq_ri .RSP k :: _ => o = POfs.zero ∧ POfs.unsigned sp < I64.unsigned k + 16
          | _ => false
        | _ => false
      | _, _ => false
    let text (t : Trace) := String.ofList ((printed t).map Char.ofNat)
    if full then some (none, text t) else
    match AsmexpandProof.exitAt ge.genv_next s with
    | some r => some (some (I32.signed r), text t)
    | none =>
      match AsmexpandProof.Raw.tick (AsmexpandProof.Open.meaning console) H ge s with
      | some (s', u) => follow H q n s' (t ++ u)
      | none => none

private def ending (text : String) (steps := 100000) : Option (Option Int × String) := do
  let c ← capture {} "static.c" text
  let (q, _) ← compileCode {} "static.c" c
  follow AsmexpandProof.Raw.nowhere q steps (← AsmexpandProof.start q) []

private def deep (n : Nat) :=
  "int puts(const char *); int f(int n){ int a[50000]; a[n%1000] = n; return n ? f(n-1) + a[n%1000] % 2 : 0; } " ++
  s!"int main(void)\{ puts(\"start\"); int r = f({n}); puts(\"end\"); return r; }"

#guard ending "int f(int n){ return n < 2 ? n : f(n-1) + f(n-2); } int main(void){ return f(9); }" == some (some 34, "")
#guard refused (deep 5)
#guard ending (deep 30) == some (some 15, "start\nend\n")
#guard ending (deep 50) == some (none, "start\n")
#guard ending (loop "q(x-1) + 1") == some (some 10, "")

/-! Structures of up to 32 bytes are copied by loads and stores, which move
    bytes at the marked positions. The program is run with the marks and
    without them. Large structures are copied by `rep movsl`. -/

/-- The static result, and the endings of the code with and without marks. -/
private def copies (text : String) (steps := 100000) : Option (Int × List (Option (Option Int × String))) := do
  let c ← capture {} "static.c" text
  let (p, q, _) ← compileStaticRaw {} "static.c" c
  let (r, _) ← runLinked console.model steps c.typed
  let s ← AsmexpandProof.start q
  return (I32.signed r, [follow (AsmexpandProof.Static.marks p) q steps s [], follow AsmexpandProof.Raw.nowhere q steps s []])

private def both (n : Int) := some (n, [some (some n, ""), some (some n, "")])
private def marked (n : Int) := some (n, [some (some n, ""), none])

-- The compiler knows the fields of `g` without a load, so the lost bytes do not matter.
#guard copies "struct s { int a[3]; }; struct s g; int main(void){ struct s x; x.a[0]=1; x.a[1]=2; x.a[2]=5; g = x; return g.a[0]+10*g.a[1]+100*g.a[2]; }"
  == both 521
-- Padding, bytes that were never written, and two fields in one load.
#guard copies "struct s { long a; int b; }; struct s g; int main(void){ struct s x; x.a = 5; x.b = 3; g = x; return g.a + g.b; }"
  == marked 8
#guard copies "struct s { char a; int b; }; struct s g; int main(void){ struct s x; x.a = 5; x.b = 3; g = x; return g.a + g.b; }"
  == marked 8
#guard copies "struct s { char a[7]; }; struct s g; int main(void){ struct s x; x.a[0] = 5; x.a[6] = 3; g = x; return g.a[0] + g.a[6]; }"
  == marked 8
#guard copies "struct p { int x, y; }; struct s { int k; struct p q, r; } g; int main(void){ g.q.x = 3; g.q.y = 4; g.r = g.q; return g.r.x*10+g.r.y; }"
  == marked 34
-- 36 bytes, and 39 with three more loads and stores.
#guard copies "struct s { int a[9]; }; struct s g; int main(void){ struct s x; x.a[8] = 5; g = x; return g.a[8]; }" == both 5
#guard copies "struct s { char a[39]; }; struct s g; int main(void){ struct s x; x.a[38]=5; x.a[35]=2; x.a[36]=1; g = x; return g.a[38]*100+g.a[35]*10+g.a[36]; }"
  == both 521
-- `compileStatic` is for programs without marks.
#guard refused "struct s { long a; int b; }; struct s g; int main(void){ struct s x; x.a = 5; x.b = 3; g = x; return g.a + g.b; }"
#guard accepted "struct s { int a[9]; }; struct s g; int main(void){ struct s x; x.a[8] = 5; g = x; return g.a[8]; }"

/-! Builtins with more than one instruction. -/

#guard copies "double r(double x){ return __builtin_sqrt(x) + __builtin_fsqrt(x); } double g = 49; int main(void){ return (int)r(g); }" == both 14
#guard copies "unsigned g = 0x01020304; int main(void){ return __builtin_bswap32(g) == 0x04030201 && __builtin_bswap(g + 1) == 0x05030201; }"
  == both 1
#guard copies "unsigned long long g = 0x0102030405060708ull; int main(void){ return __builtin_bswap64(g) == 0x0807060504030201ull; }"
  == both 1

/-! Volatile objects that are not globals. Each access is one load or store. -/

#guard copies "int main(void){ volatile int v = 3; v += 4; return v; }" == both 7
#guard copies "int main(void){ volatile signed char a = -2; volatile unsigned char b = 250; volatile short c = -300; volatile unsigned short d = 65000; return a == -2 && b == 250 && c == -300 && d == 65000; }"
  == both 1
#guard copies "int main(void){ volatile _Bool a = 5; volatile long b = 1L << 40; volatile float f = 0.5f; volatile double d = 2.5; return a + (int)(b >> 38) + (int)(f + d); }"
  == both 8
-- Through a pointer to an object that is not volatile.
#guard copies "int g = 5; int main(void){ int x = 3; volatile int *volatile q = &x; *q = 9; x += *q; q = &g; return x * 10 + *q; }"
  == both 185
-- Accesses to volatile globals are events, which the typed semantics does not have.
#guard !accepted "volatile int g = 5; int main(void){ return g; }"

/-- The theorem for one file, with any library. -/
example {opts : Pipeline.Options} {name text : String} {c : Capture} {t : Trace} {q' q : Asm.program}
    {L : CSemantics.Objects.Library} (hL : Cfrontend.C2CProof.Objects.Honest L)
    (hP : Cfrontend.C2CProof.Objects.Plain L.model) (h : Execution opts name text c)
    (run : CSemantics.Objects.Behaves L.model c.typed t (I32.repr 0))
    (compiled : compileStatic opts name c = some (q', q)) :
    ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning L) q') b ↔
      b = .Terminates t (I32.repr 0) :=
  let ⟨_, _, _, _, hq⟩ := compileStatic_behaviors (temps := false) compiled h hL hP run
  hq

#print axioms AsmexpandProof.Static.step_run
#print axioms AsmexpandProof.Static.boundedStack_fits
#print axioms AsmexpandProof.Static.static_forward
#print axioms ExpandedCompiler.backward
#print axioms expanded_behaviors
#print axioms compileStatic_behaviors
#print axioms compileStaticRaw_behaviors
#print axioms compileCodeRaw_behaviors
#print axioms AsmexpandProof.Static.At.builtin
#print axioms AsmexpandProof.Raw.semantics_nowhere
#print axioms AsmexpandProof.Static.marks_nowhere
#print axioms AsmexpandProof.Static.star_run
#print axioms ExpandedCompiler.backward_or_overflows
#print axioms expanded_or_overflows
#print axioms compileCode_behaviors

end LCC.Integration.ObjectStaticTests
