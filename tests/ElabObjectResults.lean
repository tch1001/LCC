import LCC.Cparser.ElabObjectComplete
import LCC.Cparser.ObjectConsole
import LCC.Cparser.ObjectBuiltin
import LCC.Cparser.ObjectTempDriver

/-!
  Units with functions that return structures and with compound literals: the
  source semantics and its validator against `Objects.Temp`. The values and texts are those of gcc's
  code for the same units.
-/

namespace LCC.Cparser.ElabProof.Objects.Results
open CSemantics (Objects.Temp.runLinked)
open CSemantics.Objects.Console (library printed)

#print axioms validateTemps_behave
#print axioms validateTemps_iff
#print axioms validateTemps_behaves_iff
#print axioms Behaves.unique

def model : CSemantics.Objects.Model := library.builtins.model

def parse (text : String) : IO (List definition) :=
  match Parse.parse_string "test.c" text with
  | .ok src => return src
  | .error _ => throw (IO.userError s!"syntax: {text}")

structure Output where
  unit : C.program
  /-- The driver's transformations of this unit pass their check. -/
  passes : Bool

def elaborate (src : List definition) : IO Output := do
  let (initial, gensym) := Driver.FrontendHook.initialEnvironment
  let .ok ((p, es), ds) := Diagnostics.Diag.run (StateT.run (Elab.elab_file src) {initial, gensym}) {}
    | throw (IO.userError "not elaborated")
  unless (Diagnostics.Diag.run Diagnostics.check_errors ds).isOk do throw (IO.userError "not elaborated")
  let flags : LCC.Clflags := { option_fstruct_passing := true }
  return ⟨p, Driver.FrontendHook.checkResultTransforms flags initial es p ds (late := true)⟩

def shown (o : LCC.Int32 × Trace) : Int × String :=
  (o.1.toInt, String.ofList ((printed o.2).map Char.ofNat))

/-- The unit is accepted, has this value and text, and both semantics agree
    at every budget tried. `passes` says whether the check of the driver's
    output accepts it too. -/
def accept (text : String) (value : Int) (output : String := "") (passes : Bool := true) :
    IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  unless p.passes == passes do throw (IO.userError s!"the driver's output: {p.passes}: {text}")
  for n in [0, 1, 2, 3, 5, 256] do
    unless behave model n src true == Objects.Temp.runLinked model n p.unit do
      throw (IO.userError s!"disagreement at {n}: {text}")
  let r := (behave model 256 src true).map shown
  unless r == some (value, output) do throw (IO.userError s!"{repr r}: {text}")

/-- The unit is accepted and has no value. -/
def undefined (text : String) : IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  if (behave model 256 src true).isSome || (Objects.Temp.runLinked model 256 p.unit).isSome then
    throw (IO.userError s!"has a value: {text}")

/-- The second text is not accepted for the unit of the first one. -/
def altered (text other : String) : IO Unit := do
  let src ← parse text
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError s!"rejected: {text}")
  if validateTemps (← parse other) p.unit then throw (IO.userError s!"accepted: {other}")

#eval accept (include_str "c/11_struct_value.c") 12
#eval accept (include_str "c/29_nested_struct_union.c") 7

def P : String := "struct P{int x,y;}; struct P mk(int x,int y){struct P p={x,y}; return p;}
struct P add(struct P a,struct P b){a.x+=b.x; a.y+=b.y; return a;} int sum(struct P a){return a.x*10+a.y;}
int printf(const char *, ...); struct P say(int n){printf(\"%d;\",n); return mk(n,n);} "

#eval accept (P ++ "int main(void){struct P p=mk(1,2); p=add(p,p); return sum(p);}") 24
#eval accept (P ++ "int main(void){return sum(add(mk(1,2),add(mk(3,4),mk(5,6))));}") 102
#eval accept (P ++ "int main(void){struct P p,q; p=q=mk(1,2); mk(3,4); p.x=5; return sum(p)*100+sum(q);}") 5212
#eval accept (P ++ "int main(void){struct P p={0,0}; for(int i=0;i<3;i++) p=add(p,mk(i,1)); while(sum(add(p,mk(0,0)))<60) p=add(p,mk(1,0)); return sum(p);}") 63
#eval accept (P ++ "int main(void){struct P p={0,0}; int n=0; l: p=add(p,mk(n,n)); if(++n<3) goto l; return n?sum(n?p:mk(9,9)):0;}") 33
#eval accept (P ++ "struct P rec(int n){if(n==0) return mk(0,1); return add(rec(n-1),mk(1,0));} int main(void){return sum(rec(4));}") 41
#eval accept (P ++ "typedef struct P (*F)(struct P,struct P); struct P sub(struct P a,struct P b){a.x-=b.x; a.y-=b.y; return a;} F t[2]={add,sub}; int main(void){return sum(t[0](mk(3,3),mk(1,2)))+sum((*t[1])(mk(3,3),mk(1,2)));}") 66
#eval accept (P ++ "int main(void){int k=0; switch(sum(mk(0,1))){case 1: k=sum(mk(1,k)); default: k+=sum(mk(0,k)); } return k;}") 20
#eval accept (P ++ "int main(void){struct P a=mk(1,2),b=mk(3,4); return mk(7,7),sum(a),sum(b);}") 34
#eval accept (P ++ "int main(void){struct P p; int n=0; do {p=mk(n,1);} while(sum(add(p,mk(1,1)))<40&&++n); return sum(p);}") 31
#eval accept (P ++ "int main(void){struct P p=say(1); p=say(p.x+1); say(3); return sum(p);}") 22 "1;2;3;"
#eval accept "union U{int i; unsigned char c[4];}; union U f(int i){union U u; u.i=i; return u;} int main(void){union U u; u=f(258); return u.c[0]*10+u.c[1];}" 21
#eval accept "struct S{long v[4];}; struct S up(struct S s){s.v[3]++; return s;} int main(void){struct S s={{1,2,3,4}}; s=up(up(s)); return s.v[3];}" 6
#eval accept "int main(void){return 3;}" 3

-- Two calls without an order that print, and a result without a value.
#eval undefined (P ++ "int main(void){return sum(add(say(1),say(2)));}")
#eval undefined (P ++ "struct P none(void){} int main(void){return sum(none());}")

/-! Compound literals -/

def Q : String := "struct P{int x,y;}; int sum(struct P a){return a.x*10+a.y;}
int at(struct P *p){return p->x*10+p->y;} int printf(const char *, ...); "

#eval accept (include_str "c/21_compound_literal.c") 7
#eval accept (Q ++ "int main(void){return (int){3}+*&(int){4};}") 7
#eval accept (Q ++ "int main(void){int *v=(int[]){1,2,3}; v[1]=7; return v[0]*100+v[1]*10+v[2];}") 173
#eval accept (Q ++ "int main(void){struct P *p=&(struct P){.y=4}; p->x+=p->y; return at(p)+at(&(struct P){1,2});}") 56 (passes := false)
#eval accept (Q ++ "int main(void){return sizeof((int[]){1,2,3})+sizeof((char[]){\"abc\"})+sizeof((struct P){1});}") 24
#eval accept (Q ++ "int main(void){char *s=(char[]){\"abc\"},*t=(char[]){'x',0}; s[1]='-'; printf(\"%s%s;\",s,t); return s[3];}") 0 "a-cx;"
#eval accept (Q ++ "int main(void){int i=5; int *v=(int[4]){i++,i++}; return v[0]*100+v[1]*10+v[2]+v[3]+i;}") 567
#eval accept (Q ++ "int main(void){int n=0; for(int i=0;i<4;i++){struct P *p=&(struct P){i}; p->y+=i; n+=at(p);} return n;}") 66
#eval accept (Q ++ "int main(void){struct L{struct P p; struct L *n;} *l=&(struct L){{1,2},&(struct L){{3,4}}}; return at(&l->p)*100+at(&l->n->p)+(l->n->n==0);}") 1235
#eval accept (Q ++ "int main(void){struct P p={8,9}; struct P *v=(struct P[]){p,{1,2},p}; return sum(v[2])+sum(v[1]);}") 101
#eval accept (Q ++ "int main(void){union U{char c; int i;}; return (union U){.i=300}.i+(union U){5}.c;}") 305
#eval accept (Q ++ "int main(void){(struct P){1,2}.x=5; (int){2}++; return ((struct P){1,2}).y;}") 2
#eval accept (Q ++ "int dbl(int x){return 2*x;} int inc(int x){return x+1;} int main(void){int(**f)(int)=(int(*[])(int)){dbl,inc}; return f[0](f[1](4));}") 10
#eval accept (Q ++ "int main(void){const char **s=(const char*[]){\"one\",\"two\"}; return printf(\"%s-%s;\",s[1],s[0]);}") 8 "two-one;"
#eval accept (Q ++ "int main(void){double d=(double[]){1.5,2}[1]; float f=*(float[3]){0.25f}; return d*8+f*4+((double[2]){1})[1];}") 17
#eval accept (Q ++ "int main(void){return sum(1?(struct P){1,2}:(struct P){3,4})+sum((0,(struct P){5,6}));}") 68
#eval accept (Q ++ "int main(void){struct P p=(struct P){1,2}; p=(struct P){p.y,p.x}; return sum(p);}") 21
#eval accept (Q ++ "struct P f(int n){return (struct P){n,n+1};} int main(void){struct P *p=&(struct P){1,2}; *p=f(p->x); return sum(f(3))+at(p);}") 46 (passes := false)

-- The part 3 of the array and the end of its lifetime with the iteration.
#eval undefined (Q ++ "int main(void){return (int[]){1,2,3}[3];}")
#eval undefined (Q ++ "int main(void){int *p; for(int i=0;i<2;i++) p=&(int){i}; return *p;}")
#eval undefined (Q ++ "int main(void){int i=1; return (int[]){i++,2}[0]+i;}")
-- Alive in C until the end of the block, but not here.
#eval undefined (Q ++ "int main(void){int *p; do; while(p=&(int){0},*p); return *p;}")

#eval altered (Q ++ "int main(void){return at(&(struct P){1,2});}") (Q ++ "int main(void){return at(&(struct P){2,1});}")
#eval altered (Q ++ "int main(void){return at(&(struct P){1});}") (Q ++ "int main(void){return at(&(struct P){.y=1});}")
#eval altered (Q ++ "int main(void){return (int[]){1,0}[1];}") (Q ++ "int main(void){return (int[3]){1}[1];}")
#eval altered (Q ++ "int main(void){return (int[2]){1}[1];}") (Q ++ "int main(void){return (int[2]){1,1}[1];}")
#eval altered (Q ++ "int main(void){return ((char[]){\"ab\"})[0];}") (Q ++ "int main(void){return ((char[]){\"ac\"})[0];}")

#eval altered (P ++ "int main(void){return sum(mk(1,2));}") (P ++ "int main(void){return sum(mk(2,1));}")
#eval altered (P ++ "int main(void){return sum(add(mk(1,2),mk(3,4)));}") (P ++ "int main(void){return sum(add(mk(3,4),mk(1,2)));}")
#eval altered "struct P{int x,y;}; struct P f(void){struct P p={1,2},q={3,4}; return p;} int main(void){struct P p=f(); return p.x;}"
  "struct P{int x,y;}; struct P f(void){struct P p={1,2},q={3,4}; return q;} int main(void){struct P p=f(); return p.x;}"
#eval altered "struct P{int x;}; struct Q{char x;}; struct P f(void){struct P p={1}; return p;} int main(void){f(); return 0;}"
  "struct P{int x;}; struct Q{char x;}; struct Q f(void){struct Q p={1}; return p;} int main(void){f(); return 0;}"

-- Members of structure values.
#eval accept (P ++ "int main(void){return mk(1,2).x*10+mk(3,4).y;}") 14
#eval accept (P ++ "int main(void){struct P a=mk(1,2),b=mk(3,4),c; int r=(c=b).x*100; r+=(a.x?a:b).y*10; r+=(a.x=5,a).x; return r+c.y;}") 329
#eval accept "struct A{int v[3]; char c;}; struct A mk(int n){struct A a={{n,n+1,n+2},7}; return a;} int main(void){int i=1; return mk(4).v[i]*10+mk(2).v[2]+mk(0).c;}" 61
#eval undefined "struct P{int x,y;}; struct P mk(int x){struct P p; p.x=x; return p;} int main(void){return mk(1).y;}"
#eval altered (P ++ "int main(void){return mk(1,2).x;}") (P ++ "int main(void){return mk(1,2).y;}")

-- Without the option such calls have no value, in the source as in the unit.
#eval do
  let src ← parse (P ++ "int main(void){return sum(mk(1,2));}")
  let p ← elaborate src
  unless validate src p.unit do throw (IO.userError "rejected")
  if (behave model 256 src).isSome || (CSemantics.Objects.runLinked model 256 p.unit).isSome then
    throw (IO.userError "has a value")

/-- The driver once gave the objects for results stamps from 1 on, so that one
    of them had the stamp and the name of a variable of the text. Then Rename
    and C2C took the two for one variable, and the compiled program returned
    11, where the source has the value 1; the check of the driver's output
    refused it. The driver now goes on from the counter of the earlier passes,
    as OCaml does (`FrontendHook.transformWithDebug`), and the output is
    accepted. `tests/fresh-identifiers.sh` compares the compiled program with
    ccomp. -/
def clash : String := "struct v { int x, y, z; }; int d0; int d1; struct v _res = { 1, 2, 3 };
struct v f(int i) { struct v r = { i, i, i }; return r; } int main(void) { struct v a; " ++
  String.join ((List.range 32).map fun i => s!"a = f({i + 10}); ") ++ "return _res.x; }"

#eval do
  let src ← parse clash
  let p ← elaborate src
  unless validateTemps src p.unit do throw (IO.userError "rejected")
  unless (behave model 256 src true).map shown == some (1, "") do throw (IO.userError "wrong value")
  unless p.passes do throw (IO.userError "the driver's output is refused")

end LCC.Cparser.ElabProof.Objects.Results
