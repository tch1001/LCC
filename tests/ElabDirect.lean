import LCC.Cparser.ElabDirect

namespace LCC.Cparser.ElabProof.DirectTests

#print axioms Budgeted.checked
#print axioms DirectStmt.checked
#print axioms DirectBody.checked
#print axioms direct_iff
#print axioms direct_elab_file_sound
#print axioms direct_run

private def accepts (text : String) (expected : Option Int32) : Bool := Id.run do
  let .ok src := Parse.parse_string "direct.c" text | return false
  if !direct src then return false
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, _), _) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file src) { initial, gensym }) {} | return false
  return validate src p && evalProgram src == expected && CSemantics.evalProgram p == expected

private def rejected (text : String) : Bool := Id.run do
  let .ok src := Parse.parse_string "direct.c" text | return false
  return !direct src

#guard accepts "int main(void){}" (some 0)
#guard accepts "int main(void){;{;{;}} if (0) return 1;}" (some 0)
#guard accepts "int main(void){if (0) return 2; else {return (int)(3 + 4);}}" (some 7)
#guard accepts "int main(void){if (1) return 2; return 1 / 0;}" (some 2)
#guard accepts "int main(void){0x7fffffff + 1; return (2 << 3) ^ 6;}" (some 22)
#guard accepts "int main(void){return (0 && 1/0) ? -1 : 010;}" (some 8)
#guard accepts "int main(void){return 1 / 0;}" none
#guard accepts "int main(void){1 << 32; return 1;}" none

-- Both exceed the universal 128-step lower bound. The actual recursion
-- budgets computed by the source checker are sufficient.
#guard accepts ("int main(void){" ++ String.ofList (List.replicate 140 ';') ++
  "return 1;}") (some 1)
#guard accepts ("int main(void){return " ++ String.ofList (List.replicate 140 '!') ++
  "1;}") (some 1)

#guard rejected "int main() {return 2;}"
#guard rejected "int f(void) {return 2;}"
#guard rejected "int main(void) {int x = 1; return x;}"
#guard rejected "int main(void) {if (0) return 1u; return 1;}"
#guard rejected "int main(void) {return 1; while (0) {}}"
#guard rejected "int main(void) {return 0x80000000;}"
#guard rejected "int main(void) {return 1 + unknown;}"
#guard rejected "int main(void) {return 1;} int a;"

end LCC.Cparser.ElabProof.DirectTests
