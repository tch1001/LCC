import LCC.Cparser.LoopScopeProof

namespace LCC.Cparser.LoopProof.ScopedTests
open CSemantics Driver.FrontendHook

def fromSource (src : String) : Option (Option Int32 × Option Int32 × Option Int32) := do
  let .ok ast := Parse.parse_string "scope.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug {} initial es p ds | none
  guard (checkLoopTransforms {} initial es p ds)
  return (ScopedLoops.runProgram 256 p, TypedLoops.runProgram 256 p,
    Loops.runProgram (targetFuel p 256) q.program)

private def result (body : String) := fromSource ("int main(void){" ++ body ++ "}")

private def reentered (body : String) : Bool :=
  match result body with
  | some (some x, none, some y) => x == y
  | _ => false

#guard reentered "int i=0;while(i<4){int b=i;i=b+1;}return i;"
#guard (result "int i=0,s=0;do{int t=++i;s+=t;}while(i<4);return s;").isNone
#guard reentered "int i=0,s=0;do{int t=i;i++;if(t<2)continue;s+=t;}while(i<5);return s;"
#guard reentered "int x=0; for(int i=0;i<5;i++){int y; y=i; if(y==3)break; x+=y;} return x;"
#guard reentered "int x=0;for(int i=0;i<5;i++){for(int j=0;j<i;j++){x++;}}return x;"
#guard reentered "int i=3;while(i){int t=i; {int i=t-1; t=i;} i=t;}return i;"

-- A stale value from the preceding iteration must not define a read
-- of an uninitialized block local in the next iteration.
#guard match result "int i=0;while(i<2){int t;if(!i)t=7;else return t;i++;}return 0;" with
  | some (none, none, some _) => true
  | _ => false

#print axioms ScopedLoops.lookup_restrict
#print axioms Includes.term
#print axioms Includes.action
#print axioms Matches.leave
#print axioms scoped_bound
#print axioms validate_scoped
#print axioms TransformTrace.checkLoops_scoped
#print axioms transformWithDebug_loop_scoped

end LCC.Cparser.LoopProof.ScopedTests

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readFile path
    let some (some x, _, some y) := LCC.Cparser.LoopProof.ScopedTests.fromSource src |
      throw (IO.userError s!"no defined checked observation for {path}")
    unless x == y do throw (IO.userError s!"result mismatch for {path}")
    IO.println s!"{path} scoped {x.toNat}"
