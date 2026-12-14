import LCC.Driver.Integration.LoopTyped

namespace LCC.Integration.LoopTypedTests

/-- Exercise the original input files. Re-run the actual expanded machine
    from its entry state as an independent regression check. -/
private def returns (text : String) (steps := 1024) (budget := 1024)
    (opts : Pipeline.Options := {}) : Option Int32 := do
  let c ← capture opts "loop.c" text
  let (r, q) ← compileLoops opts c steps budget
  let s ← AsmexpandProof.start q
  let actual ← AsmexpandProof.targetRun q budget s
  guard (actual == r)
  return r

private def simple := include_str "../c/01_return42.c"
private def arithmetic := include_str "../c/02_arith.c"
private def branches := include_str "../c/03_if_while.c"
private def loops := include_str "../c/04_for_break_continue.c"

#guard (returns simple).isSome
#guard (returns arithmetic).isSome
#guard (returns branches).isSome
#guard (returns loops).isSome
#guard (returns branches 1).isNone
#guard (returns loops 1024 1).isNone
#guard (returns simple 1024 1024 {flags := {option_g := true}}).isNone
#guard (returns simple 1024 1024 {flags := {main_function_name := "entry"}}).isNone
#guard (returns "int main(void){while(1){} return 1;}" 20).isNone
#guard (returns "int main(void){int x; while(x){x--;} return x;}").isNone

#print axioms Execution.loop_csem
#print axioms Execution.loop_asm
#print axioms Execution.loop_expanded
#print axioms compileLoops_iff
#print axioms compileLoops_sound

end LCC.Integration.LoopTypedTests
