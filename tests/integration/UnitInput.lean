import LCC.Driver.Integration.UnitInput

namespace LCC.Integration.UnitSource.InputTests

private def result (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 256) :
    Option Int32 :=
  (UnitSource.read opts fuel {} "file.i" src candidate).map Prod.snd

private def check (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 256) : Bool :=
  (result src candidate opts fuel).isSome

private def marked (src : String) := "# 101 \"other.h\"\n" ++ src
private def simple := include_str "../c/01_return42.c"
private def arithmetic := include_str "../c/02_arith.c"
private def ifWhile := include_str "../c/03_if_while.c"
private def forDo := include_str "../c/04_for_break_continue.c"
private def switch := include_str "../c/05_switch.c"
private def args := include_str "../c/07_args.c"
private def recursion := include_str "../c/08_recursion.c"

#guard result simple (marked simple) == some 42
#guard result arithmetic (marked arithmetic) == some 30
#guard result ifWhile (marked ifWhile) == some 83
#guard result forDo (marked forDo) == some 100
#guard result switch (marked switch) == some 83
#guard result args (marked args) == some 82
#guard result recursion (marked recursion) == some 85
#guard !check recursion args
#guard !check args (marked recursion)
#guard !check recursion (marked recursion) {} 20
#guard !check recursion recursion {flags := {main_function_name := "fib"}}
#guard !check args (args ++ "int x;\n")
#guard !check "int f(int x){if(x)return 1;}\nint main(void){return f(0);}\n"
  "int f(int x){if(x)return 1;}\nint main(void){return f(0);}\n"

#print axioms Returns.unique
#print axioms Returns.compatible
#print axioms observe_iff
#print axioms read_sound
#print axioms Input.sourceReturn
#print axioms Input.typed
#print axioms Input.typed_iff
#print axioms Input.sharedTyping
#print axioms read_unique

end LCC.Integration.UnitSource.InputTests
