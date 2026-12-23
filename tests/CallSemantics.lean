/-
  The shared semantics of units with calls, run on trees produced by the
  real parser, elaborator and transformation driver. These are tests of a
  definition. No theorem follows from them.
-/
import LCC.Cparser.CallSemantics
import LCC.Driver.FrontendHook

namespace LCC.Cparser.CSemantics.Calls.Tests
open Driver.FrontendHook

structure Seen where
  before : Option Int32
  after : Option Int32
  forms : Bool × Bool
  callFree : Option Int32
  deriving DecidableEq

def observe (n : Nat) (src : String) : Option Seen := do
  let .ok ast := Parse.parse_string "calls.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug {} initial es p ds | none
  return ⟨runProgram n p, runProgram n q.program, (shape p, shape q.program),
    ScopedLoops.runProgram n p⟩

/-- Accepted by the grammar at both ends and equal to the given int. -/
def gives (src : String) (v : Int) (n : Nat := 64) : Bool :=
  match observe n src with
  | some ⟨some x, some y, (true, true), _⟩ => x == I32.repr v && y == I32.repr v
  | _ => false

/-- In the grammar, but the source evaluation is undefined or unfinished. -/
def undefined (src : String) (n : Nat := 64) : Bool :=
  match observe n src with
  | some ⟨none, _, (true, _), _⟩ => true
  | _ => false

def rejected (src : String) : Bool :=
  match observe 64 src with
  | some ⟨_, _, (false, _), _⟩ => true
  | _ => false

#guard gives "int f(int x){return x+1;} int main(void){return f(f(1));}" 3
#guard gives "int f(int n){return n<2?n:f(n-1)+f(n-2);} int main(void){return f(10);}" 55
-- Every activation has its own local, also below a pending addition.
#guard gives "int f(int n){int t=n; if(n)t+=f(n-1); return t;} int main(void){return f(4);}" 10
-- Parameters are variables of the callee and copies of the arguments.
#guard gives "int f(int n){while(n>3)n-=2;return n;} int main(void){int n=9;return f(n)*10+n;}" 39
#guard gives "int f(int a,int b){return a-b;} int main(void){int x=2;x*=f(7,f(3,1));return x;}" 10
#guard gives "int f(void){return 6;} int main(void){int s=0;for(int i=f();i;i-=f()-5)s+=i;return s;}" 21
#guard gives "int f(int x){return 1/x;} int main(void){return 0&&f(0);}" 0
#guard gives "int f(int x){return 1/x;} int main(void){return 1?7:f(0);}" 7
#guard gives "int f(int x){switch(x){case 1:return 5;default:x=f(1);}return x+1;} int main(void){return f(0);}" 6
-- Falling off the end of main returns zero through the inserted return.
#guard gives "int f(int x){return x;} int main(void){f(3);}" 0

#guard undefined "int f(int x){if(x)return 1;} int main(void){return f(0);}"
#guard undefined "int f(int x){int y;return y;} int main(void){return f(0);}"
#guard undefined "int f(int x){return 1/x;} int main(void){return f(0)*0;}"
#guard undefined "int f(int x){return f(x);} int main(void){return f(0);}" 200
#guard undefined "int f(int x){return 1/x;} int main(void){f(0);return 3;}"

#guard rejected "int f(int x){return x;} int main(void){int (*p)(int)=f;return p(1);}"
#guard rejected "int g; int f(int x){return x;} int main(void){return f(1);}"
#guard rejected "int f(int x){return x;} int main(void){int y=0;return f(y=1);}"
#guard rejected "int f(int x); int main(void){return f(1);} int f(int x){return x;}"
#guard rejected "unsigned f(int x){return x;} int main(void){return f(1);}"

end LCC.Cparser.CSemantics.Calls.Tests

open LCC.Cparser.CSemantics.Calls.Tests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some r := observe 256 (← IO.FS.readFile path) |
      throw (IO.userError s!"no typed program for {path}")
    unless r.forms == (true, true) do throw (IO.userError s!"unsupported shape in {path}")
    let some x := r.before | throw (IO.userError s!"no result for {path}")
    unless r.after == some x do throw (IO.userError s!"result mismatch for {path}")
    if r.callFree.isSome then
      unless r.callFree == some x do throw (IO.userError s!"disagrees with ScopedLoops on {path}")
    IO.println s!"{path} typed {x.toNat}{if r.callFree.isSome then ", same without calls" else ""}"
