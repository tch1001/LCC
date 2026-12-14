import LCC.Cparser.TransformLoopProof
import LCC.Cparser.TransformDriverProof

namespace LCC.Cparser.LoopProof.Tests
open CSemantics Driver.FrontendHook

private def stages (body : String) : Option (C.program × C.program) := do
  let src := "int main(void){" ++ body ++ "}"
  let .ok ast := Parse.parse_string "loops.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug {} initial es p ds | none
  return (p, q.program)

private def checked (body : String) : Bool :=
  match stages body with
  | some (p, q) => validate p q && (TypedLoops.runProgram 256 p).isSome &&
    TypedLoops.runProgram 256 p == Loops.runProgram (targetFuel p 256) q
  | none => false

private def refused (a b : String) : Bool :=
  match stages a, stages b with
  | some (p, _), some (_, q) => !validate p q
  | _, _ => false

private def forLoop := "int s=1; for(int i=0;i<9;i++){if(i==2)continue;s+=i;}return s;"
private def whileLoop := "int i=0; while(i<4){++i;if(i==3)break;}return i;"
private def post := "int x=0; do{x++;continue;}while(x<3);return x;"
#guard checked forLoop
#guard checked whileLoop
#guard checked post
#guard checked "int a; a=5; while(a--){} return 0;" == false
#guard checked "int a=1; {int a=5;while(a>1){a--;}}return a;"
#guard checked "int a; int i=0; for(a=2;i<3;i++)a*=2;return a;"
#guard checked "int a=3;while(a){if(a==2)return a;--a;}return 1;"
#guard checked "int a=1; int i=3;while(i){do {a++;}while(a<i);i--;}return a;"
#guard refused forLoop "int s=1; for(int i=0;i<9;i++){if(i==2)break;s+=i;}return s;"
#guard refused whileLoop "int i=0; while(i<4){++i;if(i==3)break;}return 3;"
#guard refused post "int x=0; do{x++;continue;}while(x<4);return x;"
#guard refused "int s=5;return s+1;" "return 6;"
#guard refused "if(0)return 0;return 1;" "if(0)return 5;return 1;"
#guard refused "int s=5; if(0)return *(&s);return s;" "int s=5; if(0)return *(&s);return s;"

-- Flattening a wide block can make the target require more fuel than
-- the source, even without a single dynamic loop iteration.
private def wideBlock :=
  "int a=0;" ++ String.join (List.replicate 48 "a++;") ++ "return a;"

#guard match stages wideBlock with
  | some (p, q) =>
    validate p q && (TypedLoops.runProgram 4 p).isSome &&
    (Loops.runProgram 4 q).isNone &&
    TypedLoops.runProgram 4 p == Loops.runProgram (targetFuel p 4) q
  | none => false

#print axioms validate_bound
#print axioms target_realizes
#print axioms entry_read
#print axioms validate_converges
#print axioms validate_sound

end LCC.Cparser.LoopProof.Tests
