/-
  The checked preservation theorem for ScalarSemantics on the real
  frontend's trees, with mutated outputs that the check must refuse.
-/
import LCC.Cparser.ScalarDriverProof

namespace LCC.Cparser.CSemantics.Scalars.DriverTests
open Driver.FrontendHook

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) (flags : LCC.Clflags := {}) : Option Run := do
  let .ok ast := Parse.parse_string "scalars.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkScalarTransforms flags initial es p ds⟩

def body (s : String) : String := "int main(void){" ++ s ++ "}"

/-- Checked, defined before, and equal afterwards at the same budget. -/
def preserved (src : String) (flags : LCC.Clflags := {}) : Bool :=
  match frontend src flags with
  | some r => r.checked && match runProgram 64 r.source with
    | some x => runProgram 64 r.out == some x
    | none => false
  | none => false

def checkedOnly (src : String) : Bool :=
  match frontend src with
  | some r => r.checked && (runProgram 64 r.source).isNone
  | none => false

def refused (src : String) (flags : LCC.Clflags := {}) : Bool :=
  match frontend src flags with
  | some r => !r.checked
  | none => false

#guard preserved "long long f(unsigned char a,short b){int a1=a; {long long a=b; a1+=a;} return a1;} int main(void){return f(257,3);}"
#guard preserved "int f(int n){return n<2?n:f(n-1)+f(n-2);} int main(void){return f(10);}"
#guard preserved (body "int i,s; for(i=0,s=0;i<5;s+=i,i++){int t=s; if(t>3) continue; s=t+1;} return s;")
#guard preserved (body "int x,y=(x=5,x*2); {int x=y++; y+=x--;} return x+y;")
#guard preserved (body "int i=0,s=0; l: if(i>=10) goto e; {int q=i*i; s+=q; i++; goto l;} e: return s;")
#guard preserved (body "int i=0; { int x; l: if(i==0) x=7; i++; if(i<2) goto l; return x; }")
#guard preserved (body "int s=0; for(int i=0;i<6;i++) switch(i){case 1: continue; case 2: {int t=i*10; s+=t; break;} case 4: if(s) s++; else s=0; break; case 5: while(s<100) s+=7; default: s++;} return s;")
#guard preserved (body "int i=0; switch(3){case 0: in: i+=1; break; case 3: i=5; goto in; } return i;")
-- Declarations between the cases, and labels on several levels.
#guard preserved (body "int x=2; switch(x){int y; case 1: y=1; x=y; break; case 2: default: y=5; {case 9: x=y+1;}} return x;")
#guard preserved (body "int x=2; switch(x){int y; case 1: y=1; x=y; break; case 2: default: y=5; x=y+1;} return x;")
#guard preserved "int odd(int n); int even(int n){return n==0?1:odd(n-1);} int odd(int n){return n==0?0:even(n-1);} int main(void){return even(10)*10+odd(7);}"
-- Rename separates the names of functions and locals.
#guard preserved "int f(int x){return x+1;} int g(int f){return f;} int main(void){int f=2; {int x=f; f=x*2;} return f;}"
#guard preserved (body "_Bool b=7; unsigned long long u=-1; return (int)(u%1000)+b;")
  { option_fpacked_structs := true, option_fstruct_passing := true }

-- The check does not depend on definedness or termination.
#guard checkedOnly (body "int i=1; return i++ + i++;")
#guard checkedOnly (body "l: goto l;")
#guard checkedOnly (body "goto l; { int x=3; l: return x; }")

/- A stale value may show up after hoisting where the source has none.
   The theorem speaks about defined source results only. -/
#guard match frontend (body "int i=0; l: ; { int x; if(i==0) x=7; i++; if(i<2) goto l; return x; }") with
  | some r => r.checked && runProgram 64 r.source == none &&
      runProgram 64 r.out == some (I32.repr 7)
  | none => false

#guard refused (body "int a[2]; a[0]=1; return a[0];")
#guard refused (body "double d=1.5; return (int)d;")
#guard refused "void f(int x){} int main(void){f(1); return 1;}"
-- Under -g Unblock adds calls to __builtin_debug.
#guard refused "int f(int x){return x;} int main(void){return f(1);}" { option_g := true }
-- Unstructured switches become gotos to generated labels, a different body.
#guard refused (body
  "int n=7,s=0,i=(n+3)/4; switch(n%4){case 0: do{ s++; case 3: s++; case 2: s++; case 1: s++; }while(--i>0);} return s;")
  { option_funstructured_switch := true }

/-! Mutants of a correct output -/

private def unit := frontend "int f(int x,int y){int z=x;return z-y;} unsigned g(int x,short y){l: if(x++<y) goto l; switch(x){case 1: x=2; default: break;} return x;} int main(void){return f(5,3)+(int)g(1,3);}"

private def mutant (h : C.fundef → C.fundef) (name : String) : Bool :=
  match unit with
  | some r =>
      let q := r.out.map fun
        | ⟨.Gfundef f, l⟩ => ⟨.Gfundef (if f.fd_name.name == name then h f else f), l⟩
        | g => g
      validate r.source q && shape q
  | none => true

private def rewrite (h : C.stmt → C.stmt) (f : C.fundef) : C.fundef :=
  let rec go : C.stmt → C.stmt
    | ⟨.Sseq a b, l⟩ => h ⟨.Sseq (go a) (go b), l⟩
    | ⟨.Sif e a b, l⟩ => h ⟨.Sif e (go a) (go b), l⟩
    | ⟨.Slabeled x a, l⟩ => h ⟨.Slabeled x (go a), l⟩
    | ⟨.Sswitch e a, l⟩ => h ⟨.Sswitch e (go a), l⟩
    | s => h s
  { f with fd_body := go f.fd_body }

#guard mutant (fun f => f) "f"
#guard mutant (rewrite fun s => s) "g"
#guard !mutant (fun f => { f with fd_params := f.fd_params.reverse }) "f"
#guard !mutant (fun f => { f with fd_locals := [] }) "f"
#guard !mutant (fun f => { f with fd_locals := f.fd_locals ++ f.fd_locals }) "f"
#guard !mutant (fun f => { f with fd_vararg := true }) "f"
#guard !mutant (fun f => { f with fd_ret := .TInt .IInt [] }) "g"
#guard !mutant (fun f => { f with fd_params := f.fd_params.map fun p => (p.1, .TInt .IInt []) }) "g"
#guard !mutant (fun f => { f with fd_body := ⟨.Sseq f.fd_body f.fd_body, ("", 0)⟩ }) "g"
#guard !mutant (fun f => { f with fd_name := { f.fd_name with stamp := 0 } }) "g"
#guard !mutant (rewrite fun
  | ⟨.Slabeled (.Slabel _) s, l⟩ => ⟨.Slabeled (.Slabel "m") s, l⟩ | s => s) "g"
#guard !mutant (rewrite fun
  | ⟨.Slabeled (.Scase e _) s, l⟩ => ⟨.Slabeled (.Scase e 2) s, l⟩ | s => s) "g"
#guard !mutant (rewrite fun
  | ⟨.Slabeled .Sdefault s, _⟩ => s | s => s) "g"
#guard !mutant (rewrite fun
  | ⟨.Sif e a b, l⟩ => ⟨.Sif e b a, l⟩ | s => s) "g"
#guard !mutant (rewrite fun | ⟨.Sbreak, l⟩ => ⟨.Scontinue, l⟩ | s => s) "g"
-- A wrong type of a node changes the operation.
#guard !mutant (rewrite fun
  | ⟨.Sreturn (some ⟨d, _⟩), l⟩ => ⟨.Sreturn (some ⟨d, .TInt .IUInt []⟩), l⟩ | s => s) "g"

#print axioms expressions_fit
#print axioms statements_fit
#print axioms call_mono
#print axioms runProgram_mono
#print axioms Returns.unique
#print axioms returns_iff
#print axioms flat_run
#print axioms flat_resume
#print axioms run_flat
#print axioms resume_flat
#print axioms sameExp_alike
#print axioms sameList_alike
#print axioms function_sim
#print axioms call_sim
#print axioms validate_run
#print axioms transformWithDebug_scalars_run
#print axioms transformWithDebug_scalars
#print axioms transformWithDebug_scalars_shape
#print axioms transformWithDebug_scalars_stages
#print axioms transformWithDebug_scalars_lowered

end LCC.Cparser.CSemantics.Scalars.DriverTests

open LCC.Cparser.CSemantics.Scalars LCC.Cparser.CSemantics.Scalars.DriverTests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some r := frontend (← IO.FS.readFile path) |
      throw (IO.userError s!"frontend failure on {path}")
    unless r.checked do throw (IO.userError s!"check failed on {path}")
    let some x := runProgram 256 r.source | throw (IO.userError s!"no result for {path}")
    unless runProgram 256 r.out == some x do throw (IO.userError s!"mismatch on {path}")
    IO.println s!"{path} checked, {x.toNat} at budget 256"
