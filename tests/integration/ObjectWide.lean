import LCC.Driver.Integration.ObjectWide

/-!
  Units with calls like `printf("%d", x)`. The checks are those of the
  theorems. The expected texts are those of the files in tests/c, which gcc
  and LCC print as well (see check-wide.sh).
-/

namespace LCC.Integration.ObjectWideTests

open Cparser
open CSemantics.Objects (runLinked)
open CSemantics.Objects.Console (printed)

/-- The result and the text that the theorems give to a unit. -/
private def prints (text : String) (steps := 512) : Option (Int × String) := do
  let c ← capture {} "wide.c" text
  let _ ← compileWide {} "wide.c" c
  let (r, t) ← runLinked console.model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

/-- As above, for the program after the expansion. -/
private def expanded (text : String) (steps := 512) (budget := 8192) : Option (Int × String) := do
  let c ← capture {} "wide.c" text
  let _ ← compileWideExpanded console {} "wide.c" c budget
  let (r, t) ← runLinked console.model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

/-- The unit passes every static check, but it has no typed result. -/
private def undefined (text : String) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "wide.c" text
  let _ ← compileWide {} "wide.c" c
  guard (runLinked console.model steps c.typed).isNone

private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "wide.c" text
  guard (compileWide {} "wide.c" c).isNone

private def body (s : String) : String :=
  "int printf(const char *, ...); int main(void){ " ++ s ++ " }"

#guard prints (body "printf(\"%d\\n\", 7); return 0;") == some (0, "7\n")
#guard prints (body "return printf(\"%d %u %c %s\\n\", -1, 2u, 'x', \"abc\");") == some (11, "-1 2 x abc\n")
#guard prints (body "char c = 'a'; short s = 3; float f = 0.5f; printf(\"%c%d%.2f\", c, s, f); return 0;")
  == some (0, "a30.50")
#guard prints (body "printf(\"%lld\\n\", 1LL << 40); printf(\"plain\\n\"); return 0;")
  == some (0, "1099511627776\nplain\n")
#guard prints (body "for(int i=0;i<3;i++) printf(\"%d,\", i*i); return printf(\"%d %d\", 1, 2) + printf;" ) == none
#guard prints (body "int a[3]={1,2,3}; int s=0; for(int i=0;i<3;i++) s += printf(\"%d;\", a[i]); return s;")
  == some (6, "1;2;3;")
-- With seven arguments the last ones are on the stack.
#guard prints (body "printf(\"%d%d%d%d%d%d%d\", 1, 2, 3, 4, 5, 6, 7); return 0;") == some (0, "1234567")
-- The result of a call is an operand, together with work that prints nothing.
#guard prints (body "int x = 3, y = 2; return printf(\"%d\", x) * 10 + y++;") == some (12, "3")

#guard expanded (body "printf(\"%d\\n\", 7); return 0;") == some (0, "7\n")
#guard expanded (body "for(int i=0;i<3;i++) printf(\"%d,%s;\", i*i, \"x\"); return 5;") == some (5, "0,x;1,x;4,x;")
#guard expanded (include_str "../c/14_strings_write.c") == some (0, "hello, world\nsecond line\n")
#guard expanded (include_str "../c/27_strreverse.c") == some (106, "jihgfedcba\n")
#guard expanded (include_str "../c/30_string_ops.c") == some (20, "-12345 0 2147483647\n")

/-! Builtin functions. CompCert's Asm has no semantics for counting zeros, so
    that such units stop before the expansion. -/

#guard prints (body "return __builtin_clz(1u) + __builtin_ctz(0x100u) + (__builtin_bswap32(1u) >> 24);")
  == some (40, "")
#guard prints (body "printf(\"%.3f\\n\", __builtin_fsqrt(2.0)); return (int)__builtin_fabsf(-3.5f);")
  == some (3, "1.414\n")
#guard expanded (body "return (int)__builtin_fsqrt(81.0);") == some (9, "")
#guard undefined (body "return __builtin_clz(0u);")
-- C2C replaces calls of `__builtin_fabs` by an operator.
#guard prints (body "return (int)__builtin_fabs(-12.5) + (int)(2 * __builtin_fabs(1));") == some (14, "")
#guard expanded (body "double x = -2.5; x = __builtin_fabs(x - 1) + __builtin_fabs(x); return (int)x;") == some (6, "")
#guard undefined (body "double x; return (int)__builtin_fabs(x);")
#guard prints ((include_str "../c/67_builtin_ops.c").replace "#include <stdio.h>" "int printf(const char *, ...);") == some (0, "swap 3412 67452301 efcdab8967452301\ncounts 39 63 63\nfloat 12.5 3.5 9.0\n")

/-! The order of two lines is open, also when one call has more arguments. -/

#guard undefined (body "return printf(\"%d\", 1) + printf(\"a\");")
#guard undefined (body "int x = 1; return printf(\"%d\", x++) + x;")
/-! The format asks for another type, or for more arguments. -/
#guard undefined (body "printf(\"%d\", 1.5); return 0;")
#guard undefined (body "printf(\"%d %d\", 1); return 0;")
#guard undefined (body "int x; printf(\"%d\", x); return 0;")

/-! A defined function that takes variable arguments has no meaning. -/
#guard unsupported "int f(int n, ...){ return n; } int main(void){ return f(1, 2); }"

/-! Volatile objects that are not globals. The types of functions and the
    members of structures must be the same with and without `volatile`. -/
#guard expanded (body "volatile int v = 3; v++; printf(\"%d\", v); return v;") == some (4, "4")
#guard undefined "int main(void){ volatile int v; return v; }"
#guard unsupported "volatile int g; int main(void){ return g; }"
#guard unsupported "int f(volatile int x){ return x; } int main(void){ return f(2); }"
#guard unsupported "int f(volatile int *p){ return *p; } int main(void){ int x = 2; return f(&x); }"
#guard unsupported "struct s { volatile int a; }; int main(void){ struct s x; x.a = 5; return x.a; }"

/-- The theorem for one file, as a source proof would use it. -/
example {opts : Pipeline.Options} {name text : String} {c : Capture} {t : Trace} {q' q : Asm.program}
    {fuel : Nat} (h : Execution opts name text c)
    (run : CSemantics.Objects.Behaves console.model c.typed t (I32.repr 0))
    (compiled : compileWideExpanded console opts name c fuel = some (q', q)) :
    ∀ b, ProgramBehaves (AsmexpandProof.Open.semantics (AsmexpandProof.Open.meaning console) q') b ↔
      b = .Terminates t (I32.repr 0) :=
  let ⟨_, _, _, _, hq⟩ := compileWideExpanded_behaviors (temps := false) h (.builtins _) plain_console_builtins run compiled
  hq

#print axioms agrees_console
#print axioms honest_console
#print axioms plain_console_builtins
#print axioms Cfrontend.C2CProof.Objects.widens_run
#print axioms Cfrontend.C2CProof.Objects.wideUnit_behaviors
#print axioms compileWide_behaviors
#print axioms compileWideExpanded_behaviors
#print axioms AsmexpandProof.Open.openCheck_behaviors

end LCC.Integration.ObjectWideTests
