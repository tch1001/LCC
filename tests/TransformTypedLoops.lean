import LCC.Cparser.LoopSource
import LCC.Driver.FrontendHook

namespace LCC.Cparser.TypedLoopsTests
open Driver.FrontendHook CSemantics

private def source (src : String) : Option C.program := do
  let .ok ast := Parse.parse_string "loop.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  return p

private def run (fuel : Nat) (body : String) : Option Int32 := do
  let p ← source ("int main(void){" ++ body ++ "}")
  TypedLoops.runProgram fuel p

#guard run 20 "int i=0;while(i<8){i++;}return i;" == some (I32.repr 8)
#guard run 20 "int i=0;do {i++;continue;}while(i<2);return i;" == some (I32.repr 2)
#guard run 20 "int x=0; for(int i=0;i<8;i++){if(i&1)continue;if(i==6)break;x+=i;}return x;" ==
  some (I32.repr 6)
#guard run 20 "int i=1;while(i){return 5;}return 0;" == some (I32.repr 5)
#guard run 1 "int i=0;while(i<8){i++;}return i;" == none
#guard run 20 "int x;while(x){}return 0;" == none
#guard run 20 "while(1){}return 0;" == none

#print axioms TypedLoops.runBlock_cons
#print axioms TypedLoops.run_block
#print axioms LoopProof.term_eval
#print axioms LoopProof.effect_source
#print axioms LoopProof.effect_target
#print axioms LoopProof.declare_source
#print axioms LoopProof.clause_target
#print axioms LoopProof.locals_read
#print axioms LoopProof.From.join
#print axioms LoopProof.source_converges
#print axioms LoopProof.source_bound

end LCC.Cparser.TypedLoopsTests
