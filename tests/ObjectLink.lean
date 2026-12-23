/-
  Units with external functions: the theorems, and unchanged programs of the
  corpus with the output that they print.
-/
import LCC.Cparser.ObjectDriverProof
import LCC.Cparser.ObjectLinkAtoms
import LCC.Cparser.ObjectConsole

namespace LCC.Cparser.CSemantics.Objects.LinkTests
open Driver.FrontendHook

#print axioms transformWithDebug_objects_behaves
#print axioms transformWithDebug_objects_linked_stages
#print axioms runLinked_iff
#print axioms runLinked_unique
#print axioms runLinked_atoms
#print axioms runLinked_defined
#print axioms callWith_local
#print axioms Library.natural
#print axioms Library.properties
#print axioms Library.calls
#print axioms Console.natural

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) : Option Run := do
  let .ok ast := Parse.parse_string "link.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug {} initial es p ds | none
  return ⟨p, q.program, checkObjectTransforms {} initial es p ds⟩

def text (t : Trace) : String := String.ofList ((Console.printed t).map Char.ofNat)

/-- The check accepts, and both units return `r` after printing `s`. -/
def prints (src : String) (r : Int) (s : String) : Bool :=
  match frontend src with
  | some u => u.checked && [u.source, u.out].all fun p =>
      (runLinked Console.model 256 p).map (fun (r, t) => (r, text t)) == some (I32.repr r, s)
  | none => false

def stuck (src : String) (X : Model := Console.model) : Bool :=
  match frontend src with
  | some u => u.checked && (runLinked X 64 u.source).isNone
  | none => false

#guard prints (include_str "c/14_strings_write.c") 0 "hello, world\nsecond line\n"
#guard prints (include_str "c/27_strreverse.c") 106 "jihgfedcba\n"
#guard prints (include_str "c/30_string_ops.c") 20 "-12345 0 2147483647\n"

def printf (s : String) : String := "int printf(const char *, ...); int main(void){" ++ s ++ "}"

#guard prints (printf "char c='x'; float f=1.5; return printf(\"%c %.2f %d%%\\n\", c, f, -7);") 11 "x 1.50 -7%\n"
#guard prints (printf "return printf(\"%-4s|%.2s|%5ld|%lu\\n\", \"ab\", \"xyz\", -3L, 18446744073709551615UL);") 35
  "ab  |xy|   -3|18446744073709551615\n"
#guard prints (printf "int n=0; for(int i=0;i<3;i++) n+=printf(\"%d\",i); return n;") 3 "012"
#guard prints "int puts(const char *); int putchar(int); int main(void){puts(\"a\"); return putchar('b');}" 98 "a\nb"
-- One call per expression may print or two in a defined order.
#guard prints (printf "return printf(\"a\") && printf(\"b\");") 1 "ab"

-- Two calls without an order, a wrong conversion, a string without an end,
-- a write past the object, an unknown function.
#guard stuck (printf "return printf(\"a\")+printf(\"b\");")
#guard stuck (printf "return printf(\"%d\", 1L);")
#guard stuck (printf "char s[2]={'a','b'}; return printf(\"%s\", s);")
#guard stuck "long write(int, const void *, unsigned long); int main(void){write(1, \"ab\", 4); return 0;}"
#guard stuck "int g(int); int main(void){return g(1);}"
#guard stuck (printf "return printf(\"a\");") Model.none

/- A model with another result. The theorems hold for every natural model. -/
def answers : Model := Library.model fun name sg _ =>
  .done (Console.answer sg (if name == "g" then 5 else 0))

#guard match frontend "int g(int); int h(int); int main(void){return g(1)*10+h(2);}" with
  | some u => (runLinked answers 64 u.source).map (·.1) == some (I32.repr 50) &&
      (runLinked answers 64 u.out).map (·.1) == some (I32.repr 50)
  | none => false

end LCC.Cparser.CSemantics.Objects.LinkTests
