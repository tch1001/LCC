import LCC.Driver.Integration.LoopValidation

namespace LCC.Integration.LoopSource.ValidationTests

private def checked (src : String) (opts : Pipeline.Options := {}) (fuel := 1024) : Bool :=
  let candidate := "# 7 \"build.c\"\n" ++ src
  match LoopSource.prepare opts fuel {} "file.i" src candidate with
  | none => false
  | some out =>
    let source := observe {} "file.i" src fuel
    let start := AsmexpandProof.start out.program
    let target := start.bind (AsmexpandProof.targetRun out.program fuel)
    source == some out.result && target == source

private def ifWhile := include_str "../c/03_if_while.c"
private def forDo := include_str "../c/04_for_break_continue.c"

#guard checked (include_str "../c/01_return42.c")
#guard checked (include_str "../c/02_arith.c")
#guard checked ifWhile
#guard checked forDo
#guard checked "int main(void) { int x=11; do x-=2; while(x>4); return x; }\n"
#guard !checked forDo {} 128
#guard !checked ifWhile {} 128
#guard !checked ifWhile {flags := {option_g := true}}
#guard !checked "int main(void){int i=0; while(1) i++; return i;}\n" {} 20

#print axioms Stages.transformed
#print axioms Input.typed
#print axioms Input.parsed
#print axioms Input.stages
#print axioms prepare_iff
#print axioms prepare_sound
#print axioms Prepared.expanded
#print axioms Prepared.returns

end LCC.Integration.LoopSource.ValidationTests
