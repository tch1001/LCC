/-
  The checked preservation theorem for ObjectSemantics on the real
  frontend's trees, with mutated outputs that the check must refuse.
-/
import LCC.Cparser.ObjectDriverProof

namespace LCC.Cparser.CSemantics.Objects.DriverTests
open Driver.FrontendHook

structure Run where
  source : C.program
  out : C.program
  checked : Bool

def frontend (src : String) (flags : LCC.Clflags := {}) : Option Run := do
  let .ok ast := Parse.parse_string "objects.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkObjectTransforms flags initial es p ds⟩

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

#guard preserved (body "int a[3]={3,1,2}; int s=0; for(int i=0;i<3;i++){int *p=&a[i]; *p+=i; s=s*10+a[i];} return s;")
#guard preserved (body "int *p; int s=0; for(int i=0;i<3;i++){int x=i; p=&x; *p+=10; s+=x;} return s;")
#guard preserved (body "int i=0; int *p; {int x; l: if(i==0){x=7; p=&x;} i++; if(i<2) goto l; return *p;}")
#guard preserved (body "int k=0; goto in; {int x[2]; in: x[1]=5; k+=x[1];} return k;")
#guard preserved "struct P{int x;char c;int z[2];}; int main(void){struct P p={1,2,{3}}; struct P q=p; q.z[1]=9; p=q; return p.x*1000+p.c*100+p.z[0]*10+p.z[1];}"
#guard preserved "struct N{int v; struct N *next;}; static int sum(struct N *n){int s=0; for(;n;n=n->next) s=s*10+n->v; return s;} int main(void){struct N a={1,0},b={2,&a}; b.next->v=5; return sum(&b);}"
#guard preserved "union U{int i; unsigned char c[4];}; int main(void){union U u; u.i=258; return u.c[0]*10+u.c[1];}"
#guard preserved "int g=3; int *gp=&g; static int t[4]={1,2}; int main(void){*gp+=t[1]; t[3]=g; return t[3]*10+t[2];}"
#guard preserved "int n; static void inc(int by){n+=by; if(n>5) return; n++;} int main(void){inc(2); inc(4); return n;}"
#guard preserved "typedef int (*op)(int,int); int add(int a,int b){return a+b;} int mul(int a,int b){return a*b;} op t[2]={add,mul}; int ap(op f,int a,int b){return f(a,b)+(*f)(1,1);} int main(void){return ap(t[0],3,4)*100+ap(t[1],3,4);}"
#guard preserved "int f(void){static int n=5; return n++;} int main(void){f(); f(); return f();}"
#guard preserved "char *s=\"ab\"; char *names[2]={\"x\",\"yz\"}; int main(void){return s[1]+names[1][0];}"
#guard preserved "enum E{A,B=5,C}; typedef unsigned char u8; u8 f(enum E e){return 250+e;} int main(void){return f(C)+C;}"
#guard preserved "double g=2.5; __attribute__((noinline)) static double half(x) float x; {return x/2;} int main(void){register int k=2; g=half(g)*4*k; return g;}"
#guard preserved "int a[3][2]={{1,2},{3,4},{5,6}}; int f(int (*m)[2],int n){int s=0; while(n--){s=s*10+m[n][n&1]; } return s;} int main(void){return f(a,3)+(int)(&a[2][1]-&a[0][0])/1;}"
#guard preserved "struct S{int a; int t[2];}; int main(void){struct S x={1,{2,3}},y; y=x; struct S *p=&y; p->t[1]+=x.a; switch(p->t[1]){case 4: {struct S z=*p; x=z;} break; default: return 0;} return x.t[1]*10+x.a;}"
  { option_fpacked_structs := true }

-- The check does not depend on definedness or termination.
#guard checkedOnly (body "int *p; {int x=1; p=&x;} return *p;")
#guard checkedOnly (body "int a[2]={0,0}; int i=0; a[i]=i++; return 0;")
#guard checkedOnly (body "int a[2]; return a[2];")
#guard checkedOnly (body "l: goto l;")

/- A pointer to the object of an earlier round is dangling in the source.
   After hoisting it reaches the object of the current round. The theorem
   speaks about defined source results only. -/
#guard match frontend (body "int *p; int s=0; for(int i=0;i<2;i++){int x=i+1; if(i==0) p=&x; else s=*p;} return s;") with
  | some r => r.checked && runProgram 64 r.source == none && runProgram 64 r.out == some (I32.repr 2)
  | none => false

-- Outside of the semantics. The same tree has the same meaning, here none.
-- A tentative definition before or after the other one, and twice.
#guard preserved "int n; static void up(void){n+=1;} int n=30; int main(void){up(); return n;}"
#guard preserved "int n=30; int n; int m; int m; int main(void){m=n; return m;}"
-- An array whose size the unit gives later.
#guard preserved "extern int t[]; static int at(int i){return t[i];} int t[]={3,4,5}; int main(void){return at(2)*10+at(0);}"
-- A pointer to a function without a prototype.
#guard preserved "static int two(void){return 2;} int (*p)()=two; int main(void){return ((int(*)(void))p)()+(p==0);}"
#guard checkedOnly "static int two(void){return 2;} int (*p)()=two; int main(void){return p();}"
-- A structure with an array of no size at its end.
#guard preserved "struct S{int n; char d[];}; struct S v={3}; int main(void){struct S w={4}; w.n+=v.n; return w.n*10+sizeof(struct S);}"
-- Alignments, which change sizes and offsets.
#guard preserved "struct B{_Alignas(16) int x; int y;}; int main(void){struct B b={1,2}; return b.x+b.y+sizeof(struct B);}"
#guard preserved "struct B{int x; char y;} __attribute__((aligned(8))); struct C{char c; struct B b;}; _Alignas(32) char t[3]={1,2}; int main(void){short a[2] __attribute__((aligned(16)))={5,6}; struct C c={7,{8,9}}; return (int)((char *)&c.b.y-&c.c)*10+a[1]+t[1]+_Alignof(struct C);}"
-- Hints for the compiler, and inline functions that are not static.
#guard preserved "int f(int x) __attribute__((__noinline__,noclone)); int f(int x){return x+1;} __attribute__((pure,cold)) static int g(int x){return 2*x;} int main(void){return f(2)+g(3);}"
#guard preserved "inline int f(int x){return x+1;} extern inline int g(int x){return x+2;} int main(void){return f(2)*10+g(3);}"
#guard preserved "typedef int __attribute__((__may_alias__)) t; int main(void){float x=1; return *(t *)&x==0x3f800000;}"
#guard preserved "struct __attribute__((__may_alias__)) S{short x;}; int main(void){int y=7; return ((struct S *)&y)->x;}"
#guard checkedOnly "extern int g(int); int main(void){return g(1);}"
-- A constant that overflows is infinite, as `HUGE_VAL` of glibc.
#guard preserved "int main(void){double x=1e10000; float y=1e39f; return (x>1.7e308)*4+(x==x+1)*2+(y==x);}"
-- A volatile object is ordinary memory, unless it is a global of the unit.
#guard preserved "int f(volatile int *p){*p+=1; return *p;} int main(void){volatile int x=4; typedef volatile unsigned u; u a[2]={1,2}; return f(&x)*10+a[1];}"
#guard refused "volatile int v; int main(void){v=1; return v;}"
#guard refused "typedef volatile int t[2]; static t v; int main(void){return v[0];}"
-- Bit-fields. The first store into one needs a written carrier in CompCert C.
#guard preserved "struct B{int x:3; int y:5;} b={1,2}; int main(void){b.x=-2; return b.x+b.y;}"
#guard checkedOnly "struct B{int x:3; int y:5;}; int main(void){struct B b={1,2}; return b.x+b.y;}"
-- Outside of the check: alignments, compound literals, variable arguments, debug calls.
#guard refused "struct B{char x; int y;} __attribute__((packed)); int main(void){struct B b={1,2}; return b.x+b.y;}"
#guard refused "int f(int *p){return p[1];} int main(void){int x=1; {int y=2; x+=y;} return f((int[]){x,2});}"
#guard refused "int f(int n,...){return n;} int main(void){return f(1,2);}"
#guard refused "int f(int x){return x;} int main(void){return f(1);}" { option_g := true }

/-! Mutants of a correct output -/

private def unit := frontend "struct P{int x; short y;}; int t[3]={1,2,3}; int f(int *a,struct P *p){int z=a[p->x]; return z-p->y;} int g(int n){int s=0; for(int i=0;i<n;i++){int x=t[i]; s+=x;} return s;} int main(void){struct P p={2,1}; return f(t,&p)*10+g(3);}"

private def mutant (h : C.fundef → C.fundef) (name : String) : Bool :=
  match unit with
  | some r =>
      let q := r.out.map fun
        | ⟨.Gfundef f, l⟩ => ⟨.Gfundef (if f.fd_name.name == name then h f else f), l⟩
        | g => g
      validate r.source q
  | none => true

private def rewrite (h : C.stmt → C.stmt) (f : C.fundef) : C.fundef :=
  let rec go : C.stmt → C.stmt
    | ⟨.Sseq a b, l⟩ => h ⟨.Sseq (go a) (go b), l⟩
    | ⟨.Sfor a e b c, l⟩ => h ⟨.Sfor a e b (go c), l⟩
    | s => h s
  { f with fd_body := go f.fd_body }

private def globals (h : C.globdecl → List C.globdecl) : Bool :=
  match unit with
  | some r => validate r.source (r.out.flatMap h)
  | none => true

#guard mutant (fun f => f) "f"
#guard mutant (rewrite fun s => s) "g"
#guard !mutant (fun f => { f with fd_params := f.fd_params.reverse }) "f"
#guard !mutant (fun f => { f with fd_locals := [] }) "f"
#guard !mutant (fun f => { f with fd_locals := f.fd_locals ++ f.fd_locals }) "f"
#guard !mutant (fun f => { f with fd_locals := f.fd_locals.map fun | .mk s i _ x => .mk s i (.TInt .IShort []) x }) "f"
#guard !mutant (fun f => { f with fd_vararg := true }) "f"
#guard !mutant (fun f => { f with fd_ret := .TInt .IUInt [] }) "f"
#guard !mutant (fun f => { f with fd_name := { f.fd_name with stamp := 0 } }) "g"
#guard !mutant (fun f => { f with fd_body := ⟨.Sseq f.fd_body f.fd_body, ("", 0)⟩ }) "g"
#guard !mutant (rewrite fun
  | ⟨.Sfor a e _ c, l⟩ => ⟨.Sfor a e ⟨.Sskip, l⟩ c, l⟩ | s => s) "g"
#guard !mutant (rewrite fun
  | ⟨.Sreturn (some e), l⟩ => ⟨.Sreturn (some ⟨.ECast (.TInt .ISChar []) e, .TInt .ISChar []⟩), l⟩ | s => s) "f"
#guard globals fun g => [g]
#guard !globals fun g => match g.gdesc with | .Gdecl _ => [] | _ => [g]
#guard !globals fun g => match g.gdesc with
  | .Gdecl (.mk s i t _) => [{ g with gdesc := .Gdecl (.mk s i t none) }] | _ => [g]
#guard !globals fun g => match g.gdesc with
  | .Gdecl (.mk s i _ x) => [{ g with gdesc := .Gdecl (.mk s i (.TArray (.TInt .IUInt []) (some 3) []) x) }] | _ => [g]
#guard !globals fun g => match g.gdesc with
  | .Gcompositedef k i a ms => [{ g with gdesc := .Gcompositedef k i a ms.reverse }] | _ => [g]

#print axioms eval_sim
#print axioms run_flat
#print axioms resume_flat
#print axioms runFun_sim
#print axioms call_sim
#print axioms runFun_lower
#print axioms sameExp_alike
#print axioms sameList_alike
#print axioms image_start
#print axioms runMain_lowered
#print axioms runProgram_unique
#print axioms Returns.unique
#print axioms validate_run
#print axioms validate_returns
#print axioms transformWithDebug_objects_run
#print axioms transformWithDebug_objects
#print axioms transformWithDebug_objects_stages

end LCC.Cparser.CSemantics.Objects.DriverTests

open LCC.Cparser.CSemantics.Objects LCC.Cparser.CSemantics.Objects.DriverTests in
def main (args : List String) : IO Unit := do
  for path in args do
    let some r := frontend (← IO.FS.readFile path) |
      throw (IO.userError s!"frontend failure on {path}")
    unless r.checked do throw (IO.userError s!"check failed on {path}")
    let some x := runProgram 256 r.source | throw (IO.userError s!"no result for {path}")
    unless runProgram 256 r.out == some x do throw (IO.userError s!"mismatch on {path}")
    IO.println s!"{path} checked, {x.toNat} at budget 256"
