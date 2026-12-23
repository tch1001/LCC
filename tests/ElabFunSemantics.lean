import LCC.Cparser.ElabFunSemantics
import LCC.Cparser.Parse

namespace LCC.Cparser.ElabProof.Functions

private def observe (path text : String) (n : Nat) : IO (Option Int32) := do
  match Parse.parse_string path text with
  | .ok src => return evalProgram n src
  | .error _ => throw (IO.userError s!"parse failed for {path}")

/-- The value comes from a native run of the same file under ccomp or gcc. -/
private def fixture (path : String) (expected : Int32) : IO Unit := do
  let text ← IO.FS.readFile path
  let some v ← observe path text 256 | throw (IO.userError s!"no value for {path}")
  unless v == expected do throw (IO.userError s!"wrong value for {path}: {v}")
  unless (← observe path text 2) == none do throw (IO.userError s!"value without fuel for {path}")
  IO.println s!"{path}: {v}"

#eval fixture "tests/c/01_return42.c" 42
#eval fixture "tests/c/02_arith.c" 30
#eval fixture "tests/c/03_if_while.c" 83
#eval fixture "tests/c/04_for_break_continue.c" 100
#eval fixture "tests/c/05_switch.c" 83
#eval fixture "tests/c/07_args.c" 82
#eval fixture "tests/c/08_recursion.c" 85

end LCC.Cparser.ElabProof.Functions
