/-
  The checked preservation theorem on the real frontend's trees, with
  mutated outputs that the check must refuse.
-/
import LCC.Cparser.CallDriverProof

namespace LCC.Cparser.CSemantics.Calls.DriverTests
open Driver.FrontendHook

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) (flags : LCC.Clflags := {}) : Option Run := do
  let .ok ast := Parse.parse_string "calls.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkCallTransforms flags initial es p ds⟩

/-- Checked, defined before, and equal afterwards at the proved budget. -/
def preserved (src : String) (n : Nat := 64) (flags : LCC.Clflags := {}) : Bool :=
  match frontend src flags with
  | some r => r.checked && match runProgram n r.source with
    | some x => runProgram (Proof.targetFuel r.source n) r.out == some x
    | none => false
  | none => false

def checkedOnly (src : String) (flags : LCC.Clflags := {}) : Bool :=
  match frontend src flags with
  | some r => r.checked && (runProgram 64 r.source).isNone
  | none => false

def refused (src : String) (flags : LCC.Clflags := {}) : Bool :=
  match frontend src flags with
  | some r => !r.checked
  | none => false

#guard preserved "int f(int n){return n<2?n:f(n-1)+f(n-2);} int main(void){return f(10);}"
#guard preserved "int f(int a,int b){int c=a-b;{int a=c*2;c=a;}return c;} int main(void){int x=2;x*=f(7,f(3,1));return x;}"
#guard preserved "int f(int x){int s=0;while(x){int t=x;x--;if(t==2)continue;s+=t;}return s;} int main(void){return f(4);}"
#guard preserved "int f(int x){switch(x){case 1:return 5;default:x=f(1);}return x+1;} int main(void){return f(0);}"
-- A switch in a loop has the same linear form as elsewhere.
#guard preserved "int f(int n){int s=0;for(int i=0;i<n;i++){switch(i){case 1:s+=1;case 2:s+=10;break;default:s+=100;}}return s;} int main(void){return f(5);}"
-- A local may shadow a function that is not called there.
#guard preserved "int f(int x){return x;} int g(int x){int f=x;return f;} int main(void){int g=1;return f(g);}"
#guard preserved "int f(int x){return x+1;} int main(void){return f(2);}" 64
  { option_fpacked_structs := true, option_fstruct_passing := true }

-- The check does not depend on definedness or termination.
#guard checkedOnly "int f(int x){if(x)return 1;} int main(void){return f(0);}"
#guard checkedOnly "int f(int x){return f(x);} int main(void){return f(0);}"
#guard checkedOnly "int f(int x){int y;return y;} int main(void){return f(0);}"

#guard refused "int f(int x){return x;} int main(void){int y=0;return f(y=1);}"
#guard refused "int f(int x){if(0)goto l;return x;l:return 1;} int main(void){return f(1);}"
-- Under -g Unblock adds calls to __builtin_debug.
#guard refused "int f(int x){return x;} int main(void){return f(1);}" { option_g := true }

/-! Mutants of a correct output -/

private def unit := frontend "int f(int x,int y){int z=x;return z-y;} int g(int x,int y){return x;} int main(void){return f(5,3);}"

private def mutant (h : C.fundef → C.fundef) (name : String) : Bool :=
  match unit with
  | some r => Proof.validate r.source (r.out.map fun
      | ⟨.Gfundef f, l⟩ => ⟨.Gfundef (if f.fd_name.name == name then h f else f), l⟩
      | g => g)
  | none => true

#guard mutant (fun f => f) "f"
#guard !mutant (fun f => { f with fd_params := f.fd_params.reverse }) "f"
#guard !mutant (fun f => { f with fd_locals := [] }) "f"
#guard !mutant (fun f => { f with fd_locals := f.fd_locals ++ f.fd_locals }) "f"
#guard !mutant (fun f => { f with fd_vararg := true }) "f"
#guard !mutant (fun f => { f with fd_ret := .TInt .IUInt [] }) "g"
#guard !mutant (fun f => { f with fd_body := ⟨.Sseq f.fd_body f.fd_body, ("", 0)⟩ }) "g"
#guard !mutant (fun f => { f with fd_name := { f.fd_name with stamp := 0 } }) "g"
#guard match unit with
  | some r => !Proof.validate r.source (r.out.filter fun
      | ⟨.Gfundef f, _⟩ => f.fd_name.name != "g"
      | _ => true)
  | none => false

#print axioms Proof.term_terms_eval
#print axioms Proof.Code.same_eq
#print axioms Proof.source_sim
#print axioms Proof.target_realizes
#print axioms Proof.enter_total
#print axioms Proof.function_sim
#print axioms Proof.call_sim
#print axioms Proof.validate_bound
#print axioms Proof.validate_derives
#print axioms TransformTrace.checkCalls_bound
#print axioms transformWithDebug_calls_bound
#print axioms transformWithDebug_calls
#print axioms transformWithDebug_calls_stages

end LCC.Cparser.CSemantics.Calls.DriverTests

open LCC.Cparser.CSemantics.Calls LCC.Cparser.CSemantics.Calls.DriverTests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some r := frontend (← IO.FS.readFile path) |
      throw (IO.userError s!"frontend failure on {path}")
    unless r.checked do throw (IO.userError s!"check failed on {path}")
    let some x := runProgram 256 r.source | throw (IO.userError s!"no result for {path}")
    let m := Proof.targetFuel r.source 256
    unless runProgram m r.out == some x do throw (IO.userError s!"mismatch on {path}")
    IO.println s!"{path} checked, {x.toNat} at budgets 256 and {m}"
