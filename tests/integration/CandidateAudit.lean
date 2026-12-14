import LCC.Driver.Integration.CandidateAudit
open LCC LCC.Integration

#print axioms CandidateAudit.inspect_erase
#print axioms CandidateAudit.rejected_iff
#print axioms CandidateAudit.accepted_iff
#print axioms CandidateAudit.inspect_sound

private def stopped (source : String) (candidate := source) (fuel := 1024) :
    Option CandidateAudit.Stop :=
  match CandidateAudit.inspect {} fuel {} "probe.i" source candidate .empty .empty with
  | .ok _ => none
  | .error reason => some reason

private def mainProgram := "int main(void) {return 42;}\n"

#guard stopped mainProgram == some .binary
#guard stopped mainProgram mainProgram 0 == some .expansion
#guard stopped mainProgram "int main(void) {return 6*7;}\n" == some .spelling
#guard stopped mainProgram "#not_a_marker\n" == some .transcript
#guard stopped "#include <stdio.h>\nint main(void) {return 42;}\n" == some .directives
#guard stopped "int main(void){return ; + ;}\n" == some .parser
#guard stopped "int main(void){return missing;}\n" == some .frontend
#guard stopped "int helper(void){return 42;}\n" == some .main
#guard stopped "int main(void){int i=0; while(i<4) ++i; return i;}\n" == some .statements
