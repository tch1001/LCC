import LCC.Driver.Integration.LoopPrefix

namespace LCC.Integration.LoopPrefixTests
open Cfrontend.C2CProof.Direct.Loops

private def accepted (text : String) (opts : Pipeline.Options := {}) : Bool :=
  let name := "prefix.c"
  match observeLoops opts name text 256, capture opts name text with
  | some r, some c =>
    loopProgram c.tr.cAst && Cparser.CSemantics.Loops.runProgram 256 c.tr.cAst == some r
  | _, _ => false

private def syntaxOnly (text : String) : Bool :=
  (checkLoopPrefix {} "prefix.c" text).isSome &&
  (capture {} "prefix.c" text).isSome &&
  (observeLoops {} "prefix.c" text 32).isNone

#guard accepted (include_str "../c/01_return42.c")
#guard accepted (include_str "../c/02_arith.c")
#guard accepted (include_str "../c/03_if_while.c")
#guard accepted (include_str "../c/04_for_break_continue.c")
#guard accepted "# 11 \"input.c\"\nint main(void) {int x=2; while(x) x--;return x;}\n"
#guard accepted "int main(void) {return 7;}"
  {flags := {option_fpacked_structs := true, option_fstruct_passing := true}}
-- Unblock inserts __builtin_debug calls in this mode. An actual successful
-- translation must not be mistaken for membership in the pure syntax.
#guard
  let opts : Pipeline.Options := {flags := {option_g := true}}
  let text := "int main(void) {return 7;}"
  (capture opts "debug.c" text).isSome &&
    (checkLoopPrefix opts "debug.c" text).isNone
#guard !accepted "int main(void) {return 7;}" {flags := {main_function_name := "other"}}
#guard syntaxOnly "int main(void) {while (1) {} return 7;}"
#guard syntaxOnly "int main(void) {int a; return a;}"
#guard syntaxOnly "int main(void) {int i=100; while(i) i--; return i;}"
#guard (checkLoopPrefix {} "bad.c" "int main(void) {return unbound;}").isNone
#guard (checkLoopPrefix {} "bad.c" "int main(void) {return 1").isNone
#guard (checkLoopPrefix {} "bad.c" "int main(void) {int i=0; while(i++){} return i;}").isNone
#guard (checkLoopPrefix {} "bad.c" "int main(void) {return 4\\\n2;}").isNone

#print axioms InstalledProgram.initial
#print axioms InstalledProgram.exits
#print axioms loopProgram_converts
#print axioms convertLoop_correct
#print axioms Execution.checkLoopPrefix
#print axioms checkLoopPrefix_sound
#print axioms checkLoopPrefix_iff
#print axioms checkLoopPrefix_csem
#print axioms observeLoops_iff
#print axioms observeLoops_compile

end LCC.Integration.LoopPrefixTests
