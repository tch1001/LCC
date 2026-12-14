import LCC.Driver.Integration.LoopInput

namespace LCC.Integration.LoopSource.InputTests

private def check (src candidate : String) (opts : Pipeline.Options := {}) (fuel := 128) : Bool :=
  (LoopSource.read opts fuel {} "file.i" src candidate).isSome

private def marked (src : String) := "# 101 \"other.h\"\n" ++ src
private def simple := include_str "../c/01_return42.c"
private def arithmetic := include_str "../c/02_arith.c"
private def ifWhile := include_str "../c/03_if_while.c"
private def forDo := include_str "../c/04_for_break_continue.c"

#guard check simple (marked simple)
#guard check arithmetic (marked arithmetic)
#guard check ifWhile (marked ifWhile)
#guard check forDo (marked forDo)
#guard !check ifWhile forDo
#guard !check forDo (marked ifWhile)
#guard !check ifWhile (marked ifWhile) {} 1
#guard !check ifWhile ifWhile {flags := {main_function_name := "other"}}
#guard !check simple (simple ++ "int x;\n")
#guard !check "int main(void){return 1/0;}\n" "int main(void){return 1/0;}\n"

#print axioms read_sound
#print axioms Input.sourceReturn
#print axioms Input.sharedTyping
#print axioms read_unique

end LCC.Integration.LoopSource.InputTests
