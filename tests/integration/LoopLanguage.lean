import LCC.Driver.Integration.LoopLanguage

namespace LCC.Integration.LoopSource.Tests

private def run := observe {} "unit.c"
private def ifWhile := include_str "../c/03_if_while.c"
private def forDo := include_str "../c/04_for_break_continue.c"
#guard (run (include_str "../c/01_return42.c") 128).isSome
#guard (run (include_str "../c/02_arith.c") 128).isSome
#guard (run ifWhile 128).isSome
#guard (run forDo 128).isSome
#guard run ifWhile 128 == run ifWhile 1024
#guard run forDo 128 == run forDo 1024
#guard (run ifWhile 1).isNone
#guard (run forDo 1).isNone
#guard (run "int main(void){for(;;){} return 0;}\n" 128).isNone
#guard (run "int main(void){int i; while(i){i--;} return i;}\n" 128).isNone
#guard (run "int main(void){break; return 0;}\n" 128).isNone
#guard (run "int main(void){while(1){return 7/0;}}\n" 128).isNone
#guard (run "int main(void){return;??}\n" 128).isNone
#guard (run "#include <missing.h>\nint main(void){return 1;}\n" 128).isNone

#print axioms Returns.of_parse
#print axioms returns_iff
#print axioms Returns.unique
#print axioms observe_sound
#print axioms Returns.complete
#print axioms observe_iff

end LCC.Integration.LoopSource.Tests
