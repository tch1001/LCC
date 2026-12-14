import LCC.Driver.Integration.CheckedSource

namespace LCC.Integration.LoopSource.ScopedTests

open Cparser

private def program (body : String) := "int main(void) { " ++ body ++ " }\n"

private def checked (body : String) : Bool := Id.run do
  let src := program body
  let some out := prepare {} 1024 {} "scope.i" src ("# 8 \"test.c\"\n" ++ src) | return false
  let c := out.trees
  return !ElabProof.Loops.validate c.parsed c.typed &&
    ElabProof.Loops.Scoped.validate c.parsed c.typed &&
    CSemantics.ScopedLoops.runProgram 1024 c.typed == some out.result &&
    observe {} "scope.i" src 1024 == some out.result

#guard checked "int i=0,s=0; while(i<4) { int x=i; s+=x; i++; } return s;"
#guard checked "int i=0,s=0; while(i<5) { int x=i; { int i=x+1; s+=i; } i++; } return s;"
#guard checked "int i=0,s=0; do { int x=i; i++; if(x<2) continue; s+=x; } while(i<5); return s;"
#guard checked "int x=0; for(int i=0;i<5;i++) { int y; y=i; if(y==3) break; x+=y; } return x;"
#guard checked "int x=0; for(int i=0;i<5;i++) { for(int j=0;j<i;j++) { x++; } } return x;"

/-- The hoisted evaluator alone admits a stale value from the preceding
    iteration. Neither independent source observation can use it. -/
private def rejectsStale : Bool := Id.run do
  let src := program "int i=0; while(i<2) { int x; if(!i)x=7; else return x; i++; } return 0;"
  let some c := capture {} "stale.c" src | return false
  return ElabProof.Loops.Scoped.validate c.parsed c.typed &&
    (CSemantics.Loops.runProgram 1024 c.tr.cAst).isSome &&
    (CSemantics.ScopedLoops.runProgram 1024 c.typed).isNone &&
    (observe {} "stale.c" src 1024).isNone &&
    (CheckedSource.emit {} 1024 {} "stale.c" src).isNone

#guard rejectsStale

#print axioms shared_iff
#print axioms Input.transport
#print axioms Input.typed
#print axioms Input.stages
#print axioms check_returns
#print axioms Verified.completed

end LCC.Integration.LoopSource.ScopedTests
