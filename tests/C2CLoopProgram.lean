import LCC.Cfrontend.C2CLoopProgram

namespace LCC.Cfrontend.C2CProof.Direct.Loops.Tests
open Cparser

private def check (body : String) (answer : Option Int32) (inGrammar := true) : Bool :=
  match Driver.FrontendHook.run {} "loop.c" ("int main(void) { " ++ body ++ " }") with
  | .ok (t, _) => loopProgram t.cAst == inGrammar && CSemantics.Loops.runProgram 80 t.cAst == answer
  | _ => false

#guard check "int a=4; while(a) a--; return a;" (some 0)
#guard check "int x=0; while(1){x++; if(x<7) continue; break;} return x;" (some 7)
#guard check "int a=2; do a++; while(0); return a;" (some 3)
#guard check "int a=0; do {if(++a) break;} while(1); return a;" none false
#guard check "int a=0; do {a++; if (a==3) continue;} while(a<3); return a;" (some 3)
#guard check "int a=0; for(int i=0;i<5;i++) a+=i; return a;" (some 10)
#guard check "int a=0; int i; for(i=5;i;i--) {if(i==2) continue; a+=i;} return a;" (some 13)
#guard check "int a=1; for(;;) {a*=2; if(a==8) return a;}" (some 8)
#guard check "int i=0; for(;i<6;i++) {if (i==4) break;} return i;" (some 4)
#guard check "int a=0; while(a<5) {do a++; while(0);} return a;" (some 5)
#guard check "while(1) {} return 3;" none
#guard check "int x=2; while (x>=0) {x=0/x;} return x;" none
#guard check "int x; while(x) x--; return 1;" none
#guard check "int x=1; while(x<6){switch(x){case 2:x+=2;break;default:x++;}}return x;" (some 6)
#guard check "int x=0; while(0){x++;} return x;" (some 0)
#guard check "int x=0; for(int i=0;i<4;i++){for(int j=0;j<i;j++){x++;}}return x;" (some 6)

#print axioms Exits.internal
#print axioms ConvertsBody.convert
#print axioms ConvertsBody.convertProgram
#print axioms Installed.eval
#print axioms loopStmt_sound
#print axioms loopProgram_of_local
#print axioms loopBody_sound
#print axioms installed_exits
#print axioms loopProgram_sound
#print axioms convertLoop_correct

end LCC.Cfrontend.C2CProof.Direct.Loops.Tests
