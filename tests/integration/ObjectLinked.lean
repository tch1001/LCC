import LCC.Driver.Integration.ObjectTyped
import LCC.Driver.Integration.ObjectWide

/-!
  Units that call functions of the environment, with the console library as
  their meaning. The checks are those of the theorems: the stages before
  C2C, the output of C2C, and the typed run of the elaborated unit.
-/

namespace LCC.Integration.ObjectLinkedTests

open Cparser
open CSemantics.Objects (runLinked)
open CSemantics.Objects.Console (library model printed)

/-- The result and the text that the theorems give to a unit. -/
private def prints (text : String) (steps := 512) : Option (Int × String) := do
  let c ← capture {} "linked.c" text
  let _ ← compileLinked {} "linked.c" c
  let (r, t) ← runLinked model steps c.typed
  return (I32.signed r, String.ofList ((printed t).map Char.ofNat))

/-- The unit passes every static check, but it has no typed result. -/
private def undefined (text : String) (steps := 256) : Bool := Option.isSome do
  let c ← capture {} "linked.c" text
  let _ ← compileLinked {} "linked.c" c
  guard (runLinked model steps c.typed).isNone

/-- Accepted by the compiler, rejected by a static check. -/
private def unsupported (text : String) : Bool := Option.isSome do
  let c ← capture {} "linked.c" text
  guard (compileLinked {} "linked.c" c).isNone

private def header : String :=
  "long write(int, const void *, unsigned long); unsigned long strlen(const char *); int puts(const char *); " ++
  "int putchar(int); int printf(const char *, ...); "
private def body (s : String) : String := header ++ "int main(void){ " ++ s ++ " }"

/-! The unchanged corpus files that print with `write`. -/

#guard prints (include_str "../c/14_strings_write.c") == some (0, "hello, world\nsecond line\n")
#guard prints (include_str "../c/27_strreverse.c") == some (106, "jihgfedcba\n")
#guard prints (include_str "../c/30_string_ops.c") == some (20, "-12345 0 2147483647\n")

/-! A unit without external functions has no events. -/

#guard prints (include_str "../c/07_args.c") == some (82, "")
#guard prints (include_str "../c/13_globals_init.c") == some (68, "")

/-! Functions of the environment in operands, under pointers and in loops. -/

#guard prints (body "return (int)strlen(\"abc\") * 10 + (int)strlen(\"de\");") == some (32, "")
#guard prints (body "int n = putchar('x') + (int)strlen(\"abcd\"); return n;") == some (124, "x")
#guard prints (header ++ "int say(const char *s){ return (int)write(1, s, strlen(s)); } " ++
  "int main(void){ int r = say(\"ab\"); r = r * 10 + say(\"cde\"); return r; }") == some (23, "abcde")
#guard prints (header ++ "int (*out)(int) = putchar; int main(void){ for(int i=0;i<3;i++) out('a'+i); return 0; }")
  == some (0, "abc")
#guard prints (body "printf(\"no arguments\\n\"); return 0;") == some (0, "no arguments\n")

/-! C does not fix the order of two unsequenced calls, so two texts are
    possible. The typed rules give no value then. -/

#guard undefined (body "return putchar('a') + putchar('b');")
#guard undefined (header ++ "int a(void){ return putchar('a'); } int b(void){ return putchar('b'); } " ++
  "int main(void){ return a() + b(); }")
#guard undefined (header ++ "int f(int x, int y){ return x - y; } int main(void){ return f(putchar('a'), putchar('b')); }")

/-! Calls without a meaning: an unknown function, bytes that are not there,
    a string without an end, and more arguments than parameters. Csem casts
    exactly the declared parameters, as in CompCert, so the last one has no
    behaviour there and the converter's output is refused. -/

#guard undefined "int unknown(int); int main(void){ return unknown(1); }"
#guard undefined (body "write(1, \"abc\", 5); return 0;")
#guard undefined (body "char b[2] = {'a','b'}; return (int)strlen(b);")
#guard unsupported (body "printf(\"%d\\n\", 7); return 0;")

/-- The theorem for one file, as a source proof would use it. -/
example {opts : Pipeline.Options} {name text : String} {c : Capture} {t : Trace} {p : Asm.program}
    (h : Execution opts name text c)
    (run : CSemantics.Objects.Behaves model c.typed t (I32.repr 20))
    (compiled : compileLinked opts name c = some p) :
    letI := library.calls
    ∀ b, ProgramBehaves (Asm.semantics p) b ↔ b = .Terminates t (I32.repr 20) :=
  letI := library.calls
  (compileLinked_behaviors h (.library library honest_console) run compiled).2.2

#print axioms Cfrontend.C2CProof.Objects.Agrees.library
#print axioms Cfrontend.C2CProof.Objects.linkedUnit_behaviors
#print axioms compileLinked_behaviors

end LCC.Integration.ObjectLinkedTests
