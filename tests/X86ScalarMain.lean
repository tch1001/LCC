import LCC.X86.ScalarMain

namespace LCC.X86.ScalarSource.Tests

#print axioms cminor_backward
#print axioms emit_coverage
#print axioms ia32_main
#print axioms win64_main
#print axioms checkedMain_spec
#print axioms checked_ia32_refinement
#print axioms checked_win64_refinement

def runChecked (t : Target) (src : String) : Option String := do
  let .ok (unit, _) := Driver.FrontendHook.run {} "test.i" src | none
  checkedMain t unit.csyntax unit.c2cState.atoms

def simple := "int twice(int x) {return x+x;} int main(void){return (8*7) - (10+4);}"
#guard runChecked (.x86_32 .linux) simple |>.isSome
#guard runChecked (.x86_32 .bsd) simple |>.isSome
#guard runChecked (.x86_64 .cygwin) simple |>.isSome
#guard runChecked (.x86_64 .linux) simple |>.isNone
#guard runChecked .rv32 simple |>.isNone
#guard runChecked (.x86_32 .linux) "int f(void){return 0;}" |>.isNone
#guard runChecked (.x86_32 .linux) "int main(int x, char **v){return x;}" |>.isNone
#guard runChecked (.x86_32 .linux) "int main(void){return 12/3;}" |>.isNone

end LCC.X86.ScalarSource.Tests
