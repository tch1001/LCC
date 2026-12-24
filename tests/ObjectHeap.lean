/-
  `malloc` and `free`: the steps are those of CompCert, the model fits the
  theorems about the driver, and small programs have the values of gcc.
-/
import LCC.Cparser.ObjectTempDriver
import LCC.Cparser.ObjectTempAtoms
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectHeap

namespace LCC.Cparser.CSemantics.Objects.HeapTests
open Driver.FrontendHook

#print axioms heap_natural
#print axioms heap_malloc
#print axioms heap_free
#print axioms heap_local
#print axioms allocator_natural
#print axioms allocator_local

def model : Model := heap Console.model

/-- What the driver does keeps the behaviour of programs with `malloc` and `free`. -/
theorem results_behaves {flags : Clflags} {initial : Env.Initial} {es : Elab.ElabState} {p : C.program}
    {out : TransformResult} {ds ds' : _} {N : Names}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N) {t : Trace} {r : Int32}
    (h : Temp.Behaves model p t r N) : Behaves model out.program t r N :=
  transformWithDebug_results_behaves hr hc (heap_natural Console.natural) h

#print axioms results_behaves

/-- So does the form with places that the driver finds after the call. The call may allocate and free. -/
theorem results_late_behaves {flags : Clflags} {initial : Env.Initial} {es : Elab.ElabState} {p : C.program}
    {out : TransformResult} {ds ds' : _} {N : Names} {late : Bool}
    (hr : transformWithDebug flags initial es p ds = .ok (out, ds'))
    (hc : checkResultTransforms flags initial es p ds N late) {t : Trace} {r : Int32}
    (h : Temp.Behaves model p t r N) : Behaves model out.program t r N :=
  transformWithDebug_results_local_behaves hr hc (heap_natural Console.natural) (heap_local Console.local) h

#print axioms results_late_behaves

-- `free` has a log with all that it depends on, so a call has the same result in every memory that
-- agrees on that, whatever other calls have freed.
example : (heap Console.model).Local ⟨false, false⟩ := heap_local Console.local
example : (allocator Console.model).Local ⟨true, false⟩ := allocator_local Console.local rfl

structure Run where
  source : C.program
  out : C.program
  checked : Bool
  late : Bool

def frontend (src : String) : Option Run := do
  let .ok ast := Parse.parse_string "heap.c" src | none
  let (initial, gensym) := initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run
    (StateT.run (Elab.elab_file ast) {initial, gensym}) | none
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  let .ok (q, _) := transformWithDebug flags initial es p ds | none
  return ⟨p, q.program, checkResultTransforms flags initial es p ds, checkResultTransforms flags initial es p ds {} true⟩

def text (t : Trace) : String := String.ofList ((Console.printed t).map Char.ofNat)

def head : String := "typedef unsigned long size_t; void *malloc(size_t); void free(void *); int printf(const char *, ...);
struct cell{struct cell *next; int v;}; "

/-- The check accepts, and both units return `r` after printing `s`. -/
def prints (src : String) (r : Int) (s : String := "") : Bool :=
  match frontend (head ++ src) with
  | some u => u.checked &&
      (Temp.runLinked model 256 u.source).map (fun (r, t) => (r, text t)) == some (I32.repr r, s) &&
      (runLinked model 256 u.out).map (fun (r, t) => (r, text t)) == some (I32.repr r, s)
  | none => false

def stuck (src : String) : Bool :=
  match frontend (head ++ src) with
  | some u => u.checked && (Temp.runLinked model 256 u.source).isNone
  | none => false

#guard prints "int main(void){int *p=malloc(sizeof(int)); *p=42; int r=*p; free(p); return r;}" 42
#guard prints "int main(void){int *p=malloc(4*sizeof(int)),i,s=0; for(i=0;i<4;i++) p[i]=i*i; for(i=0;i<4;i++) s+=p[i]; free(p); return s;}" 14
#guard prints "int main(void){free(0); int *p=malloc(4),*q=malloc(4); return (p!=0)*2+(p==q);}" 2
#guard prints "struct cell *cons(int v,struct cell *l){struct cell *c=malloc(sizeof *c); c->v=v; c->next=l; return c;}
int main(void){struct cell *l=0; int i,s=0; for(i=1;i<=5;i++) l=cons(i,l); while(l){struct cell *n=l->next; s=s*10+l->v; free(l); l=n;} printf(\"%d\\n\",s); return s%100;}" 21 "54321\n"
#guard prints "struct cell *up(int n){struct cell *c; if(n==0) return 0; c=malloc(sizeof(struct cell)); c->next=up(n-1); c->v=n; return c;}
void down(struct cell *c){if(c){down(c->next); free(c);}} int main(void){struct cell *l=up(4); int r=l->next->next->v; down(l); return r;}" 2
#guard prints "struct P{int x,y;}; struct P mk(int x){struct P *p=malloc(sizeof *p),r; p->x=x; p->y=x+1; r=*p; free(p); return r;} int main(void){struct P a=mk(1); a=mk(a.y); return a.x*10+a.y;}" 23
#guard prints "void *(*get)(size_t)=malloc; void (*put)(void*)=free; int main(void){char *p=get(3); p[2]=7; int r=p[2]; put(p); return r;}" 7
-- Two new blocks in one list of arguments.
#guard prints "int two(int *p,int *q){*p=1; *q=2; int r=*p*10+*q; free(p); free(q); return r;} int main(void){return two(malloc(4),malloc(4));}" 12
-- The program reads a block without a value, after its end, or after `free`.
#guard stuck "int main(void){int *p=malloc(4); return *p;}"
#guard stuck "int main(void){int *p=malloc(4); return p[1]=0;}"
#guard stuck "int main(void){int *p=malloc(4); *p=1; free(p); return *p;}"
-- `free` twice, of a local object, of a static one, and of a pointer into a block.
#guard stuck "int main(void){int *p=malloc(4); free(p); free(p); return 0;}"
#guard stuck "int main(void){int x=0; free(&x); return x;}"
#guard stuck "int g; int main(void){free(&g); return g;}"
#guard stuck "int main(void){int *p=malloc(8); free(p+1); return 0;}"
-- One operand gives back what the other one reads.
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); *p=1; return *p+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); *p=1; return f(p)+*p;}"
-- One operand gives back what the other one compares or tests. Only one order would have a value.
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return f(p)+(p!=0);}"
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return (p!=0)+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return !p+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return (p?2:3)+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return (_Bool)p+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int g(int *p){if(p) return 1; return 0;} int main(void){int *p=malloc(4); return g(p)+f(p);}"
#guard stuck "int f(int *p){free(p); return 1;} int g(int *p){while(!p); return 0;} int main(void){int *p=malloc(4); return g(p)+f(p);}"
-- A full expression ends before the next one, and other blocks do not matter.
#guard prints "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4),*q=malloc(4); int r=p!=0; return r*10+f(p)+(q!=0);}" 12
#guard prints "int f(int *p){free(p); return 1;} int main(void){int *p=malloc(4); return p && f(p);}" 1

/-! The place on the left is found after the call: `late`. -/

/-- Only the check with `late` accepts, and both units return `r`. -/
def later (src : String) (r : Int) : Bool :=
  match frontend (head ++ src) with
  | some u => !u.checked && u.late &&
      (Temp.runLinked model 256 u.source).map Prod.fst == some (I32.repr r) &&
      (runLinked model 256 u.out).map Prod.fst == some (I32.repr r)
  | none => false

/-- The same for a source without a value. -/
def lost (src : String) : Bool :=
  match frontend (head ++ src) with
  | some u => u.late && (Temp.runLinked model 256 u.source).isNone
  | none => false

def pair : String := "struct P{int x,y;}; struct P mk(int x){struct P *p=malloc(sizeof *p),r; p->x=x; p->y=x+1; r=*p; free(p); return r;} "

#guard later (pair ++ "int main(void){struct P a[2]; int i=1; a[i]=mk(4); return a[1].x*10+a[1].y;}") 45
#guard later (pair ++ "int main(void){struct P *p=malloc(2*sizeof *p); p[1]=mk(4); int r=p[1].x*10+p[1].y; free(p); return r;}") 45
#guard later (pair ++ "struct P keep(struct cell *c){struct P r=mk(c->v); free(c); return r;}
int main(void){struct cell *c=malloc(sizeof *c); struct P *p=malloc(sizeof *p); c->v=7; *p=keep(c); int r=p->x; free(p); return r;}") 7
-- The call frees the block that the left side points to.
#guard lost (pair ++ "struct P drop(struct P *p){struct P r=mk(1); free(p); return r;}
int main(void){struct P *p=malloc(sizeof *p); *p=drop(p); return 0;}")
#guard lost (pair ++ "struct P drop(struct P **p){struct P r=mk(1); free(p); return r;}
int main(void){struct P a; struct P **p=malloc(sizeof *p); *p=&a; **p=drop(p); return 0;}")
end LCC.Cparser.CSemantics.Objects.HeapTests
