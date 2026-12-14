import LCC.Cparser.ElabLoopCheck
import LCC.Cparser.TypedLoopSemantics
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Loops.CheckTests

#print axioms validate_typed

private def translate (path text : String) : Option (List definition × C.program) := do
  let .ok src := Parse.parse_string path text | none
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file src) {initial, gensym}) {} | none
  let .ok _ := Diagnostics.Diag.run Diagnostics.check_errors ds | none
  return (src, p)

private def observe (body : String) (value : Int32) : Bool := Id.run do
  let some (src, p) := translate "loop.c" ("int main(void){" ++ body ++ "}") | return false
  return validate src p && evalProgram 128 src == some value &&
    CSemantics.TypedLoops.runProgram 128 p == some value

#guard observe "int x=0; while(x<5) x++; return x;" 5
#guard observe "int x=0; do { ++x; continue; } while(x<6); return x;" 6
#guard observe "int x=5; for(x=1; x!=8; x++) { continue; } return x;" 8
#guard observe "int x=5; for(;;) { if(x==1) break; x--; } return x;" 1
#guard observe "int x=1; for(;x<4;) ++x; return x;" 4
#guard observe "int x=7; for(int x=1; x<3; x++) {} return x;" 7
#guard observe "int s=0; for(int i=1,j=3; i<5; i++) { s+=j; } return s;" 12
#guard observe "int x=0; while(x<2) { do {++x; break;} while(1); } return x;" 2
#guard observe "int i=0; while(i<9) { if (i==5) return 4; ++i; }" 4
#guard observe "int i=0; { int i=2; while(i<8) i++; } return i;" 0

private def reject (a b : String) : Bool := Id.run do
  let mk (x : String) := "int main(void){" ++ x ++ "}"
  let some (src, _) := translate "loop.c" (mk a) | return false
  let some (_, p) := translate "loop.c" (mk b) | return false
  return !validate src p

#guard reject "while (0) break;" "while (0) continue;"
#guard reject "do {;} while (0);" "while (0) {;}"
#guard reject "int i=0;for(;i<3;i++){}" "int i=0;for(;i<3;i--){}"
#guard reject "int i=0;while(i<3)i++;" "int i=0;while(i<4)i++;"
#guard reject "while(0){int x=0;}" "while(0){int x=0;}"
#guard reject "for(;;){break;}" "for(;;){return 0;}"
#guard reject "if(0)return 1u;" "if(0)return 1u;"

private def fixture (path : String) (expected : Int32) : IO Unit := do
  let text ← IO.FS.readFile path
  let some (src, p) := translate path text | throw (IO.userError s!"frontend failed for {path}")
  unless validate src p do throw (IO.userError s!"validator rejected {path}")
  for n in [0, 1, 2, 4, 16, 32, 64, 128] do
    unless evalProgram n src == CSemantics.TypedLoops.runProgram n p do
      throw (IO.userError s!"mismatch for {path} at fuel {n}")
  unless evalProgram 128 src == some expected do throw (IO.userError s!"wrong result for {path}")
  IO.println s!"{path} accepted with result {expected}"

#eval fixture "tests/c/03_if_while.c" 83
#eval fixture "tests/c/04_for_break_continue.c" 100

end LCC.Cparser.ElabProof.Loops.CheckTests
