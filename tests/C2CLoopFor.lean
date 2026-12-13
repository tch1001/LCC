import LCC.Cfrontend.C2CLoopFor
import LCC.Driver.FrontendHook

namespace LCC.Cfrontend.C2CProof.Direct.Loops.Tests
open Cparser

private def runLoop (body : String) (answer : Option Int32) (n := 64) : Bool :=
  match Driver.FrontendHook.run {} "loop.c" ("int main(void) { " ++ body ++ " }") with
  | .ok (t, _) => CSemantics.Loops.runProgram n t.cAst == answer
  | _ => false

#guard runLoop "int a=4; while(a) a--; return a;" (some 0)
#guard runLoop "int x=0; while(1){x++; if (x<7) continue; break;} return x;" (some 7)
#guard runLoop "int a=2; do a++; while(0); return a;" (some 3)
#guard runLoop "int a=0; do {if(++a) break;} while(1); return a;" none
#guard runLoop "int a=0; do {a++; if (a==3) continue;} while(a<3); return a;" (some 3)
#guard runLoop "int a=0; for(int i=0; i<5; i++) a+=i; return a;" (some 10)
#guard runLoop "int a=0; int i; for(i=5; i; i--) {if(i==2) continue; a+=i;} return a;" (some 13)
#guard runLoop "int a=1; for(;;) {a*=2; if(a==8) return a;}" (some 8)
#guard runLoop "int i=0; for(;i<6;i++) {if (i==4) break;} return i;" (some 4)
#guard runLoop "int a=0; while(a<5) {do a++; while(0);} return a;" (some 5)
#guard runLoop "while(1) {} return 3;" none
#guard runLoop "int x=2; while (x>=0) {x=0/x;} return x;" none
#guard runLoop "int x; while(x) x--; return 1;" none
#guard runLoop "int a=4; while(a) a--; return a;" none 2

#print axioms CSemantics.Loops.runProgram_extends
#print axioms Compiled.ofLocal
#print axioms Compiled.stop
#print axioms Compiled.cont
#print axioms Compiled.seq
#print axioms Compiled.branch
#print axioms Compiled.whileLoop
#print axioms Compiled.doLoop
#print axioms Compiled.forLoop

end LCC.Cfrontend.C2CProof.Direct.Loops.Tests
