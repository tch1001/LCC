import LCC.Cparser.ElabLoopSemantics
import LCC.Cparser.Parse

namespace LCC.Cparser.ElabProof.Loops.SourceTests

#print axioms runBlock_cons
#print axioms run_for

private def observe (n : Nat) (body : String) : Option Int32 := do
  let .ok src := Parse.parse_string "loop.c" ("int main(void) {" ++ body ++ "}") | none
  evalProgram n src

#guard observe 100 "int i=0; while (i<9) { i++; } return i;" == some 9
#guard observe 100 "int i=0; do { i++; } while (0); return i;" == some 1
#guard observe 100 "int i=0; do { i++; continue; } while (i<8); return i;" == some 8
#guard observe 100 "int i=3; for (;i<8;i++) {continue;} return i;" == some 8
#guard observe 100 "int s=0; for (int i=0; i<10;i++){ if(i==5) break; s+=i;} return s;" == some 10
#guard observe 100 "int i=9,s=0; for (int i=1;i<5;i++){s+=i;} return i+s;" == some 19
#guard observe 100 "for (;;) { while (1) break; return 2; }" == some 2
#guard observe 100 "int i=0; for (;;) {i++; if (i==5) break;} return i;" == some 5
#guard observe 100 "while(1) {}" == none
#guard observe 100 "int x; while(x) return 1;" == none
#guard observe 100 "do {return 1;} while(1/0);" == some 1
#guard observe 3 "int i=0; while(i<5) i++; return i;" == none

private def checkFixture (path : String) (expected : Int32) : IO Unit := do
  let text ← IO.FS.readFile path
  let .ok src := Parse.parse_string path text | throw (IO.userError s!"parser rejected {path}")
  unless evalProgram 128 src == some expected && evalProgram 4 src == none do
    throw (IO.userError s!"wrong source result for {path}")
  IO.println s!"{path} returns {expected}"

#eval checkFixture "tests/c/03_if_while.c" 83
#eval checkFixture "tests/c/04_for_break_continue.c" 100

end LCC.Cparser.ElabProof.Loops.SourceTests
