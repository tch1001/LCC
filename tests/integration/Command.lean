import LCC.Driver.Integration.Command
import LCC.Driver.Integration.Emit
import LCC.Driver.Integration.Closed

open LCC LCC.Integration

#print axioms SourceReturns.unique
#print axioms SourceReturns.resolution
#print axioms parse_failure
#print axioms preparser_failure
#print axioms Execution.closed_conversion
#print axioms closed_compilation
#print axioms sourceReturns_iff
#print axioms withSourceBytes_iff
#print axioms compile_returns
#print axioms checkLeaf_returns
#print axioms prepareLeaf_sound
#print axioms checkLeaf_iff
#print axioms checked_command
#print axioms Output.leaf_executes
#print axioms compileCFile_execution
#print axioms sourceReturns_parse_iff
#print axioms ByteExecution.runs
#print axioms checkCandidate_sound
#print axioms checkCandidate_runs
#print axioms CandidateResult.pre_expansion
#print axioms candidate_emits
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
#guard checkProgram "int x=1; ++x; x++; x+=7; x*=x; return x;" 100
#guard checkProgram "int x=3; {int x=5; x+=1;} return x;" 3
#guard checkProgram "int x=2; {int y=x+2; x*=y;} return x;" 8
