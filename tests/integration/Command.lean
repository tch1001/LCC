import LCC.Driver.Integration.Command
import LCC.Driver.Integration.Emit

open LCC LCC.Integration

#print axioms SourceReturns.unique
#print axioms SourceReturns.resolution
#print axioms sourceReturns_iff
#print axioms withSourceBytes_iff
#print axioms compile_returns
#print axioms checkLeaf_returns
#print axioms prepareLeaf_sound
#print axioms checkLeaf_iff
#print axioms checked_command
#print axioms main_checked

private def checkProgram (body : String) (n : LCC.Int32) : Bool :=
  let source := "int main(void) {" ++ body ++ "}\n"
  match prepareLeaf {} 1024 {} "unit.c" source with
  | some o => o.result == n && observe {} "unit.c" source == some n
  | none => false

#guard checkProgram "int a = 2, b = a + 3, c = a * b; return c;" 10
#guard checkProgram "int a = 2; if (a == 2) a = 40; return a + 2;" 42
#guard checkProgram "int n = 2; switch(n){case 1:return 3;case 2:n = 12;break;} return n;" 12
#guard checkProgram "return (1 + 2) * (3 + 4) << 1;" 42
#guard checkProgram "return -1;" (I32.repr (-1))
