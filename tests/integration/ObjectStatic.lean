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
private def follow (q : Asm.program) : Nat → Asm.State → Trace → Option (Option Int × String)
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
    match AsmexpandProof.exitResult s with
    | some r => some (some (I32.signed r), text t)
    | none =>
      match AsmexpandProof.Open.tick (AsmexpandProof.Open.meaning console) ge s with
      | some (s', u) => follow q n s' (t ++ u)
      | none => none

private def ending (text : String) (steps := 100000) : Option (Option Int × String) := do
  let c ← capture {} "static.c" text
  let (q, _) ← compileCode {} "static.c" c
  follow q steps (← AsmexpandProof.start q) []

private def deep (n : Nat) :=
  "int puts(const char *); int f(int n){ int a[50000]; a[n%1000] = n; return n ? f(n-1) + a[n%1000] % 2 : 0; } " ++
  s!"int main(void)\{ puts(\"start\"); int r = f({n}); puts(\"end\"); return r; }"

#guard ending "int f(int n){ return n < 2 ? n : f(n-1) + f(n-2); } int main(void){ return f(9); }" == some (some 34, "")
#guard refused (deep 5)
#guard ending (deep 30) == some (some 15, "start\nend\n")
#guard ending (deep 50) == some (none, "start\n")
#guard ending (loop "q(x-1) + 1") == some (some 10, "")

/-! Copies of structures are not in the static proof. -/
#guard refused "struct s { int a[9]; }; struct s g; int main(void){ struct s x; x.a[8] = 5; g = x; return g.a[8]; }"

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
#print axioms AsmexpandProof.Static.star_run
#print axioms ExpandedCompiler.backward_or_overflows
#print axioms expanded_or_overflows
#print axioms compileCode_behaviors

end LCC.Integration.ObjectStaticTests
