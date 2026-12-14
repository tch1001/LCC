import LCC.Cparser.ElabScopedProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Loops.Scoped

#print axioms TypedStmt.preserve
#print axioms TypedBlock.preserve
#print axioms TypedProgram.eval_eq
#print axioms validate_sound
#print axioms validate_run
#print axioms validate_transport
#print axioms validate_unique
#print axioms validate_terminates_iff
#print axioms checkedElab_sound

private def checkSource (path text : String) (expected : Int32) : IO Unit := do
  let .ok src := Parse.parse_string path text | throw (IO.userError s!"parse failed for {path}")
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let some (p, v) := checkedElab 128 src {initial, gensym} {} | throw (IO.userError s!"rejected {path}")
  unless v == expected do throw (IO.userError s!"wrong result for {path}")
  for n in [0, 1, 2, 3, 4, 8, 16, 32, 64, 128] do
    unless evalProgram n src == CSemantics.ScopedLoops.runProgram n p do
      throw (IO.userError s!"disagreement for {path} at {n}")
  IO.println s!"{path} passed ten budgets, result {v}"

private def fixture (path : String) (expected : Int32) : IO Unit := do
  checkSource path (← IO.FS.readFile path) expected

#eval fixture "tests/c/01_return42.c" 42
#eval fixture "tests/c/02_arith.c" 30
#eval fixture "tests/c/03_if_while.c" 83
#eval fixture "tests/c/04_for_break_continue.c" 100
#eval checkSource "nested.c" "int main(void) {
  int s=0;
  for (int i=0; i<4; i++) {
    int t=i;
    for (int j=0; j<3; ++j) {
      int i=j;
      if (i==1) continue;
      int v=t+i;
      s+=v;
    }
  }
  return s;
}" 20

end LCC.Cparser.ElabProof.Loops.Scoped
