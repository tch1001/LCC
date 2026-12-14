import LCC.Cparser.ElabLoopProof
import LCC.Driver.FrontendHook

namespace LCC.Cparser.ElabProof.Loops.ProofTests

#print axioms TypedProgram.eval_eq
#print axioms validate_sound
#print axioms validate_run
#print axioms validate_transport
#print axioms validate_unique
#print axioms checkedElab_sound

private def initial : Elab.ElabState :=
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  { initial, gensym }

private def translate (n : Nat) (body : String) : Option Int32 := do
  let .ok src := Parse.parse_string "loop.c" ("int main(void){" ++ body ++ "}") | none
  let (_, value) ← checkedElab n src initial {}
  return value

#guard translate 20 "" == some 0
#guard translate 20 "do {return 1;} while(1/0);" == some 1
#guard translate 20 "for(;;1/0){break;} return 2;" == some 2
#guard translate 20 "for(;;1/0){continue;}" == none
#guard translate 20 "while(1)continue;" == none
#guard translate 20 "int x; while(x) break;" == none
#guard translate 20 "while(1/0)break;" == none
#guard translate 0 "return 1;" == none
#guard translate 20 "int x=4; do { --x; continue; ++x; } while(x); return x;" == some 0

private def fixture (path : String) (expected : Int32) : IO Unit := do
  let text ← IO.FS.readFile path
  let .ok src := Parse.parse_string path text | throw (IO.userError s!"parse failed for {path}")
  let .ok alt := Parse.parse_string "other.c" ("\n" ++ text) | throw (IO.userError "alt parse failed")
  let some (p, v) := checkedElab 128 src initial {} | throw (IO.userError s!"rejected {path}")
  unless v == expected && evalProgram 128 src == some v && evalProgram 128 alt == some v &&
      validate alt p do
    throw (IO.userError s!"return or transport mismatch for {path}")
  unless (checkedElab 1 src initial {}).isNone do throw (IO.userError "unexpected low-fuel acceptance")
  IO.println s!"{path} accepted and revalidated after relocation, result {v}"

#eval fixture "tests/c/01_return42.c" 42
#eval fixture "tests/c/02_arith.c" 30
#eval fixture "tests/c/03_if_while.c" 83
#eval fixture "tests/c/04_for_break_continue.c" 100

end LCC.Cparser.ElabProof.Loops.ProofTests
