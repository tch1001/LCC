import LCC.Cparser.LoopStageProof

namespace TransformLoopDriverTests
open LCC Cparser Driver.FrontendHook

def checked (filename src : String) (flags : Clflags := {}) (fuel : Nat := 512) :
    Option LCC.Int32 := do
  let .ok ast := Parse.parse_string filename src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  guard (checkLoopTransforms flags initial es p ds)
  let v ← CSemantics.TypedLoops.runProgram fuel p
  -- Regression only. Neither the validator nor its proof needs this rerun.
  guard (CSemantics.Loops.runProgram (LoopProof.targetFuel p fuel) q.program == some v)
  return v

private def loopSrc := "int main(void){int a=3;do{a--;if(a==1)break;}while(a);return a;}"
private def labeled := "int main(void){int x=0;L:if(++x<2)goto L;return x;}"
private def infinite := "int main(void){while(1){}return 0;}"

#guard (checked "l.c" loopSrc).isSome
#guard (checked "l.c" loopSrc {option_fpacked_structs := true}).isSome
#guard (checked "l.c" loopSrc {option_fstruct_passing := true}).isSome
#guard (checked "l.c" loopSrc {option_fpacked_structs := true, option_fstruct_passing := true}).isSome
#guard (checked "l.c" loopSrc {} 1).isNone
#guard (checked "l.c" infinite).isNone
#guard (checked "l.c" labeled).isNone
#guard (checked "l.c" "int main(void){int i=0;while(i<4){int b=i;i=b+1;}return i;}").isNone

private def agree (src : String) : Bool := Id.run do
  let .ok ast := Parse.parse_string "trace.c" src | return false
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | return false
  let flags : Clflags := {option_fpacked_structs := true, option_fstruct_passing := true}
  let .ok (t, _) := traceTransforms flags initial es p ds | return false
  return t.checkLoops p && t.stages.all (fun q => (List.range 16).all fun n =>
    CSemantics.Loops.runProgram n q == CSemantics.Loops.runProgram n t.result.program)

#guard agree loopSrc
#guard agree infinite
#guard agree "int main(void){int x;while(x)x--;return x;}"

#print axioms TransformTrace.checkLoops_bound
#print axioms transformWithDebug_loop_bound
#print axioms TransformTrace.checkLoops_sound
#print axioms transformWithDebug_loop_converges
#print axioms transformWithDebug_loop_validated
#print axioms LoopProof.target_run
#print axioms LoopProof.target_eq
#print axioms LoopProof.scoped_typed_agree
#print axioms TransformTrace.stage_eq
#print axioms transformWithDebug_loop_stages

end TransformLoopDriverTests

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readFile path
    let some r := TransformLoopDriverTests.checked path src |
      throw (IO.userError s!"rejected {path}")
    IO.println s!"{path} accepted, result {r.toNat}"
