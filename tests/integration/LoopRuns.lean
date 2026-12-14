import LCC.Driver.Integration.LoopRuns

namespace LCC.Integration.LoopRunTests
open Cparser

private def stable (text : String) (n fuel : Nat) : Bool :=
  match capture {} "loops.c" text with
  | none => false
  | some c =>
    match compileLoops {} c n fuel, compileLoops {} c (2*n) (2*fuel) with
    | some (r, q), some (v, _) =>
      match traceResult {} c.tr, AsmexpandProof.start q with
      | .ok p, some t =>
        match AsmexpandProof.sourceStart p with
        | some s =>
          CSemantics.Loops.runProgram 0 c.tr.cAst == none &&
          CSemantics.Loops.runProgram (3*n) c.tr.cAst == some r &&
          v == r && AsmexpandProof.sourceRun p fuel s == some r &&
          AsmexpandProof.targetRun q fuel t == some r
        | none => false
      | _, _ => false
    | _, _ => false

#guard stable (include_str "../c/03_if_while.c") 64 1024
#guard stable (include_str "../c/04_for_break_continue.c") 128 1024
#guard stable "int main(void) {int i = 0; do {i++; if(i < 3) continue;} while (i<5); return i;}" 20 100
#guard stable "int main(void) {int i; for(i=0;i<30;i++){if(i==3) return i;}return 9;}" 20 100
#guard !stable (include_str "../c/04_for_break_continue.c") 16 1024
#guard !stable (include_str "../c/03_if_while.c") 64 5

#print axioms CSemantics.Loops.run_increase
#print axioms CSemantics.Loops.runMain_increase
#print axioms CSemantics.Loops.runProgram_increase
#print axioms CSemantics.Loops.Returns.unique
#print axioms CSemantics.Loops.returns_iff
#print axioms CSemantics.Loops.Returns.of_eval
#print axioms compileLoops_increase
#print axioms compileLoops_unique
#print axioms LoopResult.runs
#print axioms Execution.loop_behavior
#print axioms Execution.loop_runs

end LCC.Integration.LoopRunTests
